import Perspective.World

/-! An observer-independent rule need not pick a unique point. -/

namespace Perspective

/-- Disjoint union. No cross-component links are added. -/
def disjoint (W V : World) : World where
  Node := W.Node ⊕ V.Node
  edge
    | .inl p, .inl q => W.edge p q
    | .inr p, .inr q => V.edge p q
    | _, _ => False

def exchange (W V : World) : Iso (disjoint W V) (disjoint V W) where
  toFun := Sum.swap
  invFun := Sum.swap
  leftInv x := by cases x <;> rfl
  rightInv x := by cases x <;> rfl
  mapEdge x y := by cases x <;> cases y <;> exact Iff.rfl

/-- Every point is displaced by the same symmetry, even if W was rigid. -/
theorem no_fixed_double (W : World) (x : (disjoint W W).Node) :
    ¬ Fixed (disjoint W W) x := by
  intro fixed
  have moved := fixed (exchange W W)
  cases x <;> cases moved

theorem Rule.no_unique_double (C : Rule) (W : World) (x : (disjoint W W).Node) :
    ¬ C.UniqueAt (disjoint W W) x :=
  fun h => no_fixed_double W x (Rule.unique_fixed h)

/-- A section that commutes with every relabeling, restricted to inhabited worlds.
The witness of inhabitation is a proposition and supplies no external label. -/
structure Selector where
  pick : (W : World) → Nonempty W.Node → W.Node
  natural : ∀ {W V : World} (e : Iso W V) (h : Nonempty W.Node) (k : Nonempty V.Node),
    e.toFun (pick W h) = pick V k

theorem no_selector : ¬ Nonempty Selector := by
  rintro ⟨s⟩
  let one : World := ⟨Unit, fun _ _ => False⟩
  have h : Nonempty (disjoint one one).Node := ⟨Sum.inl ()⟩
  exact no_fixed_double one (s.pick _ h) (fun e => s.natural e h h)

/-- A proposed test for locality. Adding an unrelated world must not change
the verdict at a point of the original world. This is an optional hypothesis. -/
def Rule.Local (C : Rule) : Prop :=
  ∀ (W V : World) (p : W.Node), C.holds (disjoint W V) (.inl p) ↔ C.holds W p

theorem Rule.local_right {C : Rule} (locality : C.Local) (W V : World) (q : V.Node) :
    C.holds (disjoint W V) (.inr q) ↔ C.holds V q :=
  (C.respects (exchange V W) (.inl q)).trans (locality V W q)

/-- A nonempty local rule cannot be globally single-valued on all worlds. -/
theorem Rule.two_copies {C : Rule} (locality : C.Local) {W : World} {p : W.Node}
    (hp : C.holds W p) :
    ∃ a b : (disjoint W W).Node, a ≠ b ∧ C.holds (disjoint W W) a ∧
      C.holds (disjoint W W) b := by
  refine ⟨.inl p, .inr p, ?_, (locality W W p).mpr hp,
    (Rule.local_right locality W W p).mpr hp⟩
  intro h
  cases h

end Perspective
