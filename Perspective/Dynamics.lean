import Perspective.Feedback

/-!
One controlled extension of the static model. An edge permits dependence.
It need not transmit a difference. The same deterministic update is used
in both runs at every step, with no further external input.
-/

namespace Perspective

abbrev State (W : World) := W.Node → Bool

structure Dynamics (W : World) where
  step : State W → State W
  /-- If two next states differ here, at least one allowed input differed. -/
  trace : ∀ (s t : State W) (x : W.Node), step s x ≠ step t x →
    ∃ y, W.edge y x ∧ s y ≠ t y

namespace Dynamics

variable {W : World}

def run (D : Dynamics W) (s : State W) : Nat → State W
  | 0 => s
  | n + 1 => D.step (D.run s n)

def OnlyAt (p : W.Node) (s t : State W) : Prop :=
  ∀ x, s x ≠ t x → x = p

/-- A single-site difference can affect that same site at a later time. -/
def Returns (D : Dynamics W) (p : W.Node) : Prop :=
  ∃ (s t : State W) (n : Nat), OnlyAt p s t ∧ s p ≠ t p ∧
    D.run s (n + 1) p ≠ D.run t (n + 1) p

/-- Follow a difference backwards one time step at a time. -/
theorem path_of_difference (D : Dynamics W) {s t : State W} {p x : W.Node}
    (h : OnlyAt p s t) (n : Nat)
    (diff : D.run s (n + 1) x ≠ D.run t (n + 1) x) : Path W p x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨y, edge, ne⟩ := D.trace s t x diff
    rw [h y ne] at edge
    exact .one edge
  | succ n ih =>
    obtain ⟨y, edge, ne⟩ := D.trace (D.run s (n + 1)) (D.run t (n + 1)) x diff
    exact .step (ih ne) edge

theorem returns_implies_feedback {D : Dynamics W} {p : W.Node}
    (h : D.Returns p) : feedback.holds W p := by
  obtain ⟨_, _, n, one, _, diff⟩ := h
  exact D.path_of_difference one n diff

variable {V : World} {D : Dynamics W} {B : Dynamics V} {e : Iso W V}

/-- A change of presentation must now preserve the update, too. -/
def Conjugate (e : Iso W V) (D : Dynamics W) (B : Dynamics V) : Prop :=
  ∀ (s : State W) (t : State V), (∀ x, t (e.toFun x) = s x) →
    ∀ x, B.step t (e.toFun x) = D.step s x

theorem Conjugate.symm (h : Conjugate e D B) : Conjugate e.symm B D := by
  intro t s agree y
  have back : ∀ x, t (e.toFun x) = s x := by
    intro x
    have hx : s (e.invFun (e.toFun x)) = t (e.toFun x) := agree (e.toFun x)
    rw [e.leftInv] at hx
    exact hx.symm
  have step := h s t back (e.invFun y)
  rw [e.rightInv] at step
  exact step.symm

theorem Conjugate.map_return (h : Conjugate e D B) {p : W.Node}
    (ret : D.Returns p) : B.Returns (e.toFun p) := by
  obtain ⟨s, t, n, only, start, later⟩ := ret
  let move (a : State W) : State V := fun y => a (e.invFun y)
  have init (a : State W) (x : W.Node) : move a (e.toFun x) = a x :=
    congrArg a (e.leftInv x)
  have runs (a : State W) (k : Nat) :
      ∀ x, B.run (move a) k (e.toFun x) = D.run a k x := by
    induction k with
    | zero => exact init a
    | succ k ih => exact h _ _ ih
  refine ⟨move s, move t, n, ?_, ?_, ?_⟩
  · intro y ne
    exact (e.rightInv y).symm.trans (congrArg e.toFun (only (e.invFun y) ne))
  · rw [init, init]
    exact start
  · rw [runs, runs]
    exact later

theorem returns_invariant (h : Conjugate e D B) (p : W.Node) :
    B.Returns (e.toFun p) ↔ D.Returns p := by
  refine ⟨fun ret => ?_, h.map_return⟩
  have back : D.Returns (e.invFun (e.toFun p)) := h.symm.map_return ret
  rw [e.leftInv] at back
  exact back

def silent (W : World) : Dynamics W where
  step _ _ := false
  trace _ _ _ h := False.elim (h rfl)

theorem silent_never_returns (W : World) (p : W.Node) : ¬ (silent W).Returns p := by
  rintro ⟨_, _, _, _, _, diff⟩
  exact diff rfl

/-- A two-vertex cycle has no self-loops. The signal must leave and come back. -/
def pair : World := ⟨Bool, fun x y => x = !y⟩

def relay : Dynamics pair where
  step s x := s (!x)
  trace _ _ x h := ⟨!x, rfl, h⟩

theorem relay_returns : relay.Returns false := by
  refine ⟨fun _ => false, fun x => !x, 1, ?_, by decide, ?_⟩
  · intro x h
    cases x with
    | false => rfl
    | true => exact False.elim (h rfl)
  · exact Bool.false_ne_true

/-- No predicate of the permitted edges and point alone classifies return
for all compatible updates. This even allows predicates sensitive to labels. -/
theorem no_static_test :
    ¬ ∃ C : (W : World) → W.Node → Prop,
      ∀ (W : World) (D : Dynamics W) (p : W.Node), C W p ↔ D.Returns p := by
  rintro ⟨C, valid⟩
  have atPoint := (valid pair relay false).mpr relay_returns
  exact silent_never_returns pair false ((valid pair (silent pair) false).mp atPoint)

end Dynamics
end Perspective
