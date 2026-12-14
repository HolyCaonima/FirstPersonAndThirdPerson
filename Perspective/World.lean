/-!
One binary relation is the entire signature for this first model.
No finiteness, connectivity, observer, dynamics or interpretation is assumed.
-/

namespace Perspective

structure World where
  Node : Type
  edge : Node → Node → Prop

structure Pointed where
  world : World
  here : world.Node

def forget (X : Pointed) : World := X.world

/-- Relabelings preserve and reflect the relation. -/
structure Iso (W V : World) where
  toFun : W.Node → V.Node
  invFun : V.Node → W.Node
  leftInv : ∀ x, invFun (toFun x) = x
  rightInv : ∀ y, toFun (invFun y) = y
  mapEdge : ∀ x y, V.edge (toFun x) (toFun y) ↔ W.edge x y

variable {W V Z : World}

def Iso.refl (W : World) : Iso W W where
  toFun := id
  invFun := id
  leftInv _ := rfl
  rightInv _ := rfl
  mapEdge _ _ := Iff.rfl

def Iso.symm (e : Iso W V) : Iso V W where
  toFun := e.invFun
  invFun := e.toFun
  leftInv := e.rightInv
  rightInv := e.leftInv
  mapEdge x y := by
    rw [← e.mapEdge, e.rightInv, e.rightInv]

def Iso.trans (e : Iso W V) (f : Iso V Z) : Iso W Z where
  toFun x := f.toFun (e.toFun x)
  invFun z := e.invFun (f.invFun z)
  leftInv x := by rw [f.leftInv, e.leftInv]
  rightInv z := by rw [e.rightInv, f.rightInv]
  mapEdge x y := (f.mapEdge _ _).trans (e.mapEdge x y)

/-- A necessary condition for selecting one point without a label convention. -/
def Fixed (W : World) (p : W.Node) : Prop :=
  ∀ e : Iso W W, e.toFun p = p

/-- A rule may admit zero, one or many points. Its test must respect every relabeling. -/
structure Rule where
  holds : (W : World) → W.Node → Prop
  respects : ∀ {W V : World} (e : Iso W V) (p : W.Node),
    holds V (e.toFun p) ↔ holds W p

def Rule.UniqueAt (C : Rule) (W : World) (p : W.Node) : Prop :=
  C.holds W p ∧ ∀ q, C.holds W q → q = p

theorem Rule.unique_fixed {C : Rule} {p : W.Node} (h : C.UniqueAt W p) :
    Fixed W p := by
  intro e
  exact h.2 _ ((C.respects e p).mpr h.1)

end Perspective
