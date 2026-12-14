import Perspective.World

/-!
A readout takes two indices in the same world. The first is the point
that will be forgotten. The second remains the target of the question.
The output type is fixed and has no action of its own.
-/

namespace Perspective

structure Readout (A : Type) where
  value : (W : World) → W.Node → W.Node → A
  respects : ∀ {W V : World} (e : Iso W V) (p x : W.Node),
    value V (e.toFun p) (e.toFun x) = value W p x

namespace Readout

variable {A : Type} (F : Readout A)

/-- One neutral answer works for every choice of the forgotten point. -/
def Descends : Prop :=
  ∃ g : (W : World) → W.Node → A, ∀ (X : Pointed) (x : X.world.Node),
    F.value X.world X.here x = g (forget X) x

def Independent : Prop :=
  ∀ (W : World) (p q x : W.Node), F.value W p x = F.value W q x

/-- A canonical candidate obtained without choosing a point in each world. -/
def diagonal (W : World) (x : W.Node) : A := F.value W x x

theorem diagonal_respects {W V : World} (e : Iso W V) (x : W.Node) :
    F.diagonal V (e.toFun x) = F.diagonal W x :=
  F.respects e x x

/-- Exact criterion for recovering an indexed answer after forgetting its index. -/
theorem descends_iff : F.Descends ↔ F.Independent := by
  constructor
  · rintro ⟨g, h⟩ W p q x
    exact (h ⟨W, p⟩ x).trans (h ⟨W, q⟩ x).symm
  · intro h
    exact ⟨F.diagonal, fun X x => h X.world X.here x x⟩

theorem not_descends_of_witness {W : World} {p q x : W.Node}
    (h : F.value W p x ≠ F.value W q x) : ¬ F.Descends :=
  fun d => h ((F.descends_iff.mp d) W p q x)

/-- For a fixed point, targets exchanged by a symmetry fixing it are indistinguishable. -/
theorem stabilizer_bound {W : World} (e : Iso W W) {p : W.Node}
    (hp : e.toFun p = p) (x : W.Node) :
    F.value W p (e.toFun x) = F.value W p x := by
  have h := F.respects e p x
  rw [hp] at h
  exact h

end Readout

def seesEdge : Readout Prop where
  value W p x := W.edge p x
  respects e p x := propext (e.mapEdge p x)

def targetLoops : Readout Prop where
  value W _ x := W.edge x x
  respects e _ x := propext (e.mapEdge x x)

theorem targetLoops_descends : targetLoops.Descends :=
  targetLoops.descends_iff.mpr (fun _ _ _ _ => rfl)

/-- Two sources disagree on the same target in a graph with exactly one arrow. -/
def arrow : World := ⟨Bool, fun p x => p = false ∧ x = true⟩

theorem seesEdge_not_descends : ¬ seesEdge.Descends := by
  apply seesEdge.not_descends_of_witness (W := arrow) (p := false) (q := true) (x := true)
  intro h
  have bad : arrow.edge true true := Eq.mp h ⟨rfl, rfl⟩
  cases bad.1

end Perspective
