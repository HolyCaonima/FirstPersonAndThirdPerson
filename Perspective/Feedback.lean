import Perspective.Copies

/-!
An intentionally weak test case for a structural rule. A positive-length
return path is a graph property. It has no phenomenal interpretation here.
-/

namespace Perspective

variable {W V : World}

inductive Path (W : World) (p : W.Node) : W.Node → Prop where
  | one {q} : W.edge p q → Path W p q
  | step {q r} : Path W p q → W.edge q r → Path W p r

theorem Path.map (f : W.Node → V.Node) (hf : ∀ a b, W.edge a b → V.edge (f a) (f b))
    {p q : W.Node} (h : Path W p q) : Path V (f p) (f q) := by
  induction h with
  | one e => exact .one (hf _ _ e)
  | step _ e ih => exact .step ih (hf _ _ e)

theorem Path.from_left {p : W.Node} {q : (disjoint W V).Node}
    (h : Path (disjoint W V) (.inl p) q) :
    ∃ x : W.Node, q = Sum.inl x ∧ Path W p x := by
  induction h with
  | @one q e =>
    cases q with
    | inl x => exact ⟨x, rfl, .one e⟩
    | inr _ => exact False.elim e
  | @step q r _ e ih =>
    obtain ⟨x, rfl, hx⟩ := ih
    cases r with
    | inl y => exact ⟨y, rfl, .step hx e⟩
    | inr _ => exact False.elim e

def feedback : Rule where
  holds W p := Path W p p
  respects e p := by
    constructor
    · intro h
      have back := h.map e.invFun (fun a b => (e.symm.mapEdge a b).mpr)
      rw [e.leftInv] at back
      exact back
    · exact fun h => h.map e.toFun (fun a b => (e.mapEdge a b).mpr)

theorem feedback_local : feedback.Local := by
  intro W V p
  constructor
  · intro h
    obtain ⟨q, eq, path⟩ := Path.from_left (W := W) (V := V) (p := p) h
    cases eq
    exact path
  · intro h
    exact Path.map (W := W) (V := disjoint W V) Sum.inl (fun _ _ e => e) h

/-- A tempting extra requirement. Uniqueness is invariant, but can be nonlocal. -/
theorem Rule.map_unique (C : Rule) (e : Iso W V) {p : W.Node} (h : C.UniqueAt W p) :
    C.UniqueAt V (e.toFun p) := by
  refine ⟨(C.respects e p).mpr h.1, ?_⟩
  intro q hq
  have back : e.invFun q = p := h.2 _ ((C.respects e.symm q).mpr hq)
  exact (e.rightInv q).symm.trans (congrArg e.toFun back)

def Rule.only (C : Rule) : Rule where
  holds := C.UniqueAt
  respects e p := by
    refine ⟨fun h => ?_, C.map_unique e⟩
    have back := C.map_unique e.symm h
    change C.UniqueAt _ (e.invFun (e.toFun p)) at back
    rw [e.leftInv] at back
    exact back

theorem Rule.only_not_local {C : Rule} {p : W.Node} (h : C.UniqueAt W p) :
    ¬ C.only.Local := by
  intro ext
  exact C.no_unique_double W (.inl p) ((ext W W p).mpr h)

def loop : World := ⟨Unit, fun _ _ => True⟩

theorem loop_unique : feedback.UniqueAt loop () :=
  ⟨Path.one True.intro, fun q _ => by cases q; rfl⟩

theorem only_feedback_not_local : ¬ feedback.only.Local :=
  Rule.only_not_local loop_unique

/-- A single isolated vertex is a symmetry-fixed point without feedback. -/
def isolated : World := ⟨Unit, fun _ _ => False⟩

theorem isolated_fixed_without_feedback : Fixed isolated () ∧ ¬ feedback.holds isolated () := by
  refine ⟨fun e => by cases e.toFun (); rfl, ?_⟩
  have noPath : ∀ q, ¬ Path isolated () q := by
    intro q path
    induction path with
    | one h => exact False.elim h
    | step _ _ ih => exact ih
  exact noPath ()

end Perspective
