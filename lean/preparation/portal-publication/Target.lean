import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Data.Int.Interval

open scoped BigOperators

open Classical in
/-- Vertex weight is the sum of incoming labels minus the sum of outgoing labels. -/
noncomputable def FiveNodeCycleLengths.weight {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) (v : V) : ℤ :=
  (∑ u, if u ∈ {u | G.Adj u v} then g u else 0) -
    (∑ u, if u ∈ {u | G.Adj v u} then g u else 0)

/-- A consecutive bijective labeling with a common vertex weight. -/
def FiveNodeCycleLengths.IsDDMLabeling {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) : Prop :=
  Set.BijOn g Set.univ (Set.Icc (1 : ℤ) (Fintype.card V : ℤ)) ∧
    ∃ k : ℕ, ∀ v : V, FiveNodeCycleLengths.weight G g v = (k : ℤ)

/-- There are p disjoint cycles, with an arc to the cyclic successor in each copy. -/
def FiveNodeCycleLengths.cycles (p L : ℕ) [NeZero L] : Digraph (Fin p × Fin L) :=
  ⟨fun x y => y = (x.1, x.2 + 1)⟩

/-- The weighted sum at shift zero preserves both graphs' internal arcs. -/
noncomputable def FiveNodeCycleLengths.weightedJoin {V W : Type} [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Digraph (V ⊕ W) where
  Adj
    | .inl v, .inl u => G.Adj v u
    | .inr x, .inr y => H.Adj x y
    | .inl v, .inr x => FiveNodeCycleLengths.weight H h x = -g v
    | .inr x, .inl v => FiveNodeCycleLengths.weight H h x = g v

open Classical in
/-- The set of base vertices incident to at least one arc between the two graphs. -/
noncomputable def FiveNodeCycleLengths.attachmentNodes {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Finset V :=
  Finset.univ.filter fun v => ∃ x,
    (FiveNodeCycleLengths.weightedJoin G g H h).Adj (.inl v) (.inr x) ∨
    (FiveNodeCycleLengths.weightedJoin G g H h).Adj (.inr x) (.inl v)

/-- Definitions 1.4 and 1.5 at shift zero with exactly five attachment vertices. -/
def FiveNodeCycleLengths.IsAttachment {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Prop :=
  Set.BijOn h Set.univ
    (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W)) ∧
  (∀ x, FiveNodeCycleLengths.weight H h x = 0 ∨
    ∃ v, |FiveNodeCycleLengths.weight H h x| = g v) ∧
  Std.Asymm (FiveNodeCycleLengths.weightedJoin G g H h).Adj ∧
  FiveNodeCycleLengths.IsDDMLabeling
    (FiveNodeCycleLengths.weightedJoin G g H h) (Sum.elim g h) ∧
  (FiveNodeCycleLengths.attachmentNodes G g H h).card = 5

/-- The feasible common lengths range over all finite oriented DDM bases and labelings. -/
def FiveNodeCycleLengths.feasibleLengths (p : ℕ) : Set ℕ :=
  {L | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ) (h : Fin p × Fin L → ℤ),
      Std.Asymm G.Adj ∧ FiveNodeCycleLengths.IsDDMLabeling G g ∧
        FiveNodeCycleLengths.IsAttachment G g (FiveNodeCycleLengths.cycles p L) h}

/-- Question 1.10 restricted to five attachment vertices and at least six cycles. -/
def wishpool_target_prop : Prop :=
  ∀ p : ℕ, 6 ≤ p →
    IsLeast (FiveNodeCycleLengths.feasibleLengths p) (if p % 4 = 2 then 4 else 3)
