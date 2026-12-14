import Perspective.Readout

/-!
Completeness for *all* invariant predicates, including predicates that
quantify over isomorphisms. This does not imply computable distinguishability.
-/

namespace Perspective

variable {W V : World}

/-- Two marked configurations match when one relabeling transports both marks. -/
def Matches (W : World) (p x : W.Node) (V : World) (q y : V.Node) : Prop :=
  ∃ e : Iso W V, e.toFun p = q ∧ e.toFun x = y

/-- The parameter here is an entire reference configuration, not a node label
in the world under observation. -/
def orbitTest (W : World) (p x : W.Node) : Readout Prop where
  value := Matches W p x
  respects e q y := by
    apply propext
    constructor
    · rintro ⟨f, hp, hx⟩
      exact ⟨f.trans e.symm, (congrArg e.invFun hp).trans (e.leftInv q),
        (congrArg e.invFun hx).trans (e.leftInv y)⟩
    · rintro ⟨f, hp, hx⟩
      exact ⟨f.trans e, congrArg e.toFun hp, congrArg e.toFun hx⟩

theorem matches_iff (p x : W.Node) (q y : V.Node) :
    Matches W p x V q y ↔ ∀ F : Readout Prop, F.value W p x ↔ F.value V q y := by
  constructor
  · rintro ⟨e, rfl, rfl⟩ F
    exact iff_of_eq (F.respects e p x).symm
  · intro h
    exact (h (orbitTest W p x)).mp ⟨Iso.refl W, rfl, rfl⟩

/-- For a single perspective the exact classes are the orbits of its stabilizer. -/
theorem same_view_iff (p x y : W.Node) :
    (∀ F : Readout Prop, F.value W p x ↔ F.value W p y) ↔
      ∃ e : Iso W W, e.toFun p = p ∧ e.toFun x = y :=
  (matches_iff (W := W) (V := W) p x p y).symm

end Perspective
