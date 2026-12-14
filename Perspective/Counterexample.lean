import Perspective.Orbit
import Perspective.Feedback

/-!
The first witness from scripts/explore.py, proved independently of the search.
The five tests agree, but a sixth invariant test distinguishes the two targets.
-/

namespace Perspective

def SameProfile (W : World) (p x y : W.Node) : Prop :=
  (x = p ↔ y = p) ∧
  (W.edge p x ↔ W.edge p y) ∧
  (W.edge x p ↔ W.edge y p) ∧
  (W.edge x x ↔ W.edge y y) ∧
  (feedback.holds W x ↔ feedback.holds W y)

/-- Does the target have an outgoing edge to any vertex other than the point? -/
def exitsAway : Readout Prop where
  value W p x := ∃ z, W.edge x z ∧ z ≠ p
  respects e p x := by
    apply propext
    constructor
    · rintro ⟨z, edge, ne⟩
      refine ⟨e.invFun z, (e.mapEdge x _).mp ?_, ?_⟩
      · rw [e.rightInv]
        exact edge
      · intro eq
        exact ne ((e.rightInv z).symm.trans (congrArg e.toFun eq))
    · rintro ⟨z, edge, ne⟩
      refine ⟨e.toFun z, (e.mapEdge x z).mpr edge, ?_⟩
      intro eq
      have h := congrArg e.invFun eq
      rw [e.leftInv, e.leftInv] at h
      exact ne h

namespace Witness

inductive Vertex where
  | p | x | y
  deriving DecidableEq
open Vertex

/-- Vertices p, x, y are 0, 1, 2 in the finite search. -/
def graph : World where
  Node := Vertex
  edge
    | p, x | p, y | x, p | x, y | y, p => True
    | _, _ => False

theorem equal_profile : SameProfile graph p x y := by
  have hx : Path graph x x := .step (show Path graph x p from .one True.intro) True.intro
  have hy : Path graph y y := .step (show Path graph y p from .one True.intro) True.intro
  refine ⟨?_, Iff.rfl, Iff.rfl, Iff.rfl,
    ⟨fun _ => hy, fun _ => hx⟩⟩
  constructor <;> intro h <;> cases h

theorem different_orbits : ¬ Matches graph p x graph p y := by
  intro h
  have hx : exitsAway.value graph p x := ⟨y, True.intro, by intro eq; cases eq⟩
  obtain ⟨z, edge, ne⟩ := ((matches_iff ..).mp h exitsAway).mp hx
  cases z with
  | p => exact ne rfl
  | x | y => exact False.elim edge

end Witness

theorem profile_incomplete :
    ¬ (∀ (W : World) (p x y : W.Node), SameProfile W p x y → Matches W p x W p y) :=
  fun h => Witness.different_orbits (h _ _ _ _ Witness.equal_profile)

end Perspective
