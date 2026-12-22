module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Push

@[expose] public section

/- OrderFacts -/

/-!
Two-sided counting for finite preorders.
This file uses a relation rather than a graph. Its equivalence classes
are the strongly connected components of any graph with this reachability.
-/
open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α : Type*} [Fintype α]

/-- Every nonempty proper subset of the states has an incoming generator edge. -/
def TransOn (P : Set (Equiv.Perm α)) : Prop :=
  ∀ U : α → Prop, (∃ x, U x) → (∃ x, ¬ U x) →
    ∃ a ∈ P, ∃ x, ¬ U x ∧ U (a x)

structure Reach (α : Type*) where
  rel : α → α → Prop
  refl : ∀ x, rel x x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z

namespace Reach

variable (R : Reach α)
def rev : Reach α where
  rel x y := R.rel y x
  refl := R.refl
  trans h k := R.trans k h

def Extends (S : Reach α) := ∀ ⦃x y⦄, R.rel x y → S.rel x y
def Symm := ∀ ⦃x y⦄, R.rel x y → R.rel y x
def Shift (S : Reach α) (P : Set (Equiv.Perm α)) :=
  ∀ a ∈ P, ∀ ⦃x y⦄, R.rel x y → S.rel (a x) (a y)

def block (x : α) : Finset α := univ.filter (fun y => R.rel x y ∧ R.rel y x)
def blocks : Finset (Finset α) := univ.image R.block
def Initial (C : Finset α) := ∀ ⦃x y⦄, y ∈ C → R.rel x y → x ∈ C
def Extreme (C : Finset α) := R.Initial C ∨ R.rev.Initial C
def sources := R.blocks.filter R.Initial
def mass (C : Finset α) : ℕ := 1 + if R.Extreme C then 1 else 0
def potential : ℕ := ∑ C ∈ R.blocks, R.mass C

@[simp] theorem mem_block {x y : α} : y ∈ R.block x ↔ R.rel x y ∧ R.rel y x := by
  simp [block]
@[simp] theorem self_block (x : α) : x ∈ R.block x :=
  (R.mem_block).2 ⟨R.refl x, R.refl x⟩
@[simp] theorem mem_blocks {C : Finset α} : C ∈ R.blocks ↔ ∃ x, R.block x = C := by
  simp [blocks]
@[simp] theorem block_mem (x : α) : R.block x ∈ R.blocks := (R.mem_blocks).2 ⟨x, rfl⟩
omit [Fintype α] in
@[simp] theorem rev_rev : R.rev.rev = R := rfl
@[simp] theorem rev_block (x : α) : R.rev.block x = R.block x := by
  ext y
  simp [rev, and_comm]
@[simp] theorem rev_blocks : R.rev.blocks = R.blocks := by
  ext C
  simp
theorem block_nonempty {C : Finset α} (hc : C ∈ R.blocks) : C.Nonempty := by
  obtain ⟨x, rfl⟩ := R.mem_blocks.mp hc
  exact ⟨x, R.self_block x⟩
theorem block_eq {x : α} {C : Finset α} (hc : C ∈ R.blocks) (hx : x ∈ C) :
    R.block x = C := by
  obtain ⟨z, rfl⟩ := R.mem_blocks.mp hc
  obtain ⟨hzx,hxz⟩ := R.mem_block.mp hx
  ext w
  simp only [mem_block]
  exact ⟨fun h => ⟨R.trans hzx h.1, R.trans h.2 hxz⟩,
    fun h => ⟨R.trans hxz h.1, R.trans h.2 hzx⟩⟩
theorem unique {C D : Finset α} (hc : C ∈ R.blocks) (hd : D ∈ R.blocks)
    {x : α} (hx : x ∈ C) (hy : x ∈ D) : C = D :=
  (R.block_eq hc hx).symm.trans (R.block_eq hd hy)

theorem sum_card : ∑ C ∈ R.blocks, C.card = Fintype.card α := by
  have hp : (↑R.blocks : Set (Finset α)).PairwiseDisjoint id := by
    intro C hc D hd hne
    exact disjoint_left.2 fun {_} hx hy => hne (R.unique hc hd hx hy)
  have he : R.blocks.biUnion id = univ := by
    ext x
    exact ⟨fun _ => mem_univ x, fun _ => mem_biUnion.mpr ⟨_,R.block_mem x,R.self_block x⟩⟩
  have h := Finset.card_biUnion hp
  rw [he,card_univ] at h
  exact h.symm

theorem upper (h : ∀ C ∈ R.blocks, R.Extreme C → 2 ≤ C.card) :
    R.potential ≤ Fintype.card α := by
  rw [← R.sum_card]
  apply sum_le_sum
  intro C hc
  have hpos := card_pos.mpr (R.block_nonempty hc)
  unfold mass
  split
  · exact h C hc ‹_›
  · exact hpos

theorem has_source {U : Finset α} (hne : U.Nonempty) (hi : R.Initial U) :
    ∃ C ∈ R.sources, C ⊆ U := by
  let pred := fun y => univ.filter (fun x => R.rel x y)
  have hp (x y : α) : x ∈ pred y ↔ R.rel x y := by simp [pred]
  obtain ⟨y,hy,hmin⟩ := exists_min_image U (fun x => (pred x).card) hne
  have hs : R.Initial (R.block y) := by
    intro x z hz hxz
    have hxy := R.trans hxz (R.mem_block.mp hz).2
    have hx : x ∈ U := hi hy hxy
    have sub : pred x ⊆ pred y := fun w hw =>
      (hp w y).2 (R.trans ((hp w x).1 hw) hxy)
    have he := eq_of_subset_of_card_le sub (hmin x hx)
    have hx' : y ∈ pred x := by rw [he]; exact (hp y y).2 (R.refl y)
    exact R.mem_block.mpr ⟨(hp y x).1 hx', hxy⟩
  exact ⟨_, mem_filter.mpr ⟨R.block_mem y,hs⟩, fun z hz => hi hy (R.mem_block.mp hz).2⟩

/-- Some old source must cease to be a source as the same set. -/
theorem source_change (S : Reach α) {P : Set (Equiv.Perm α)} (ht : TransOn P)
    (hs : R.Shift S P) (hproper : ¬ R.Symm) :
    ∃ C ∈ R.sources, C ∉ S.sources := by
  unfold Symm at hproper
  push Not at hproper
  obtain ⟨x,y,hxy,hyx⟩ := hproper
  have hne : (univ : Finset α).Nonempty := ⟨x,mem_univ _⟩
  obtain ⟨C,hC,-⟩ := R.has_source hne (by intro a b _ _; exact mem_univ _)
  obtain ⟨D,hD,hmin⟩ := exists_min_image R.sources Finset.card ⟨C,hC⟩
  let U := fun p => ∃ B ∈ R.sources, B.card = D.card ∧ p ∈ B
  have u1 : ∃ p, U p := by
    obtain ⟨p,hp⟩ := R.block_nonempty (mem_filter.mp hD).1
    exact ⟨p,D,hD,rfl,hp⟩
  have u2 : ∃ p, ¬ U p := by
    refine ⟨y, ?_⟩
    rintro ⟨B,hB,-,hy⟩
    obtain ⟨hb,hI⟩ := mem_filter.mp hB
    have hx : x ∈ B := hI hy hxy
    rw [← R.block_eq hb hy] at hx
    exact hyx (R.mem_block.mp hx).1
  obtain ⟨a,ha,p,hp,B,hB,hBD,hap⟩ := ht U u1 u2
  refine ⟨B,hB,?_⟩
  intro hb
  have hi := (mem_filter.mp hb).2
  let V := B.map a.symm.toEmbedding
  have hv (z) : z ∈ V ↔ a z ∈ B := Finset.mem_map_equiv
  have hinit : R.Initial V := fun i j hj hij =>
    (hv i).2 (hi ((hv j).1 hj) (hs a ha hij))
  have hpV := (hv p).2 hap
  obtain ⟨F,hF,hFV⟩ := R.has_source ⟨p,hpV⟩ hinit
  have hvd : V.card = D.card := by rw [show V = _ from rfl, card_map, hBD]
  have he := eq_of_subset_of_card_le hFV (hvd ▸ hmin F hF : V.card ≤ F.card)
  exact hp ⟨F,hF,he ▸ hvd,he.symm ▸ hpV⟩

end Reach
end Orbital
end

/- Counting -/
open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α : Type*} [Fintype α]

namespace Reach

variable (R S : Reach α)
def inside (D : Finset α) := R.blocks.filter (· ⊆ D)
def endpoints (D : Finset α) := (R.inside D).filter R.Extreme
def twoEnded (D : Finset α) := R.Initial D ∧ R.rev.Initial D

theorem mem_inside {C D : Finset α} : C ∈ R.inside D ↔ C ∈ R.blocks ∧ C ⊆ D :=
  mem_filter

theorem inside_block (he : R.Extends S) {D : Finset α} (hd : D ∈ S.blocks)
    {x : α} (hx : x ∈ D) : R.block x ∈ R.inside D := by
  apply R.mem_inside.mpr
  refine ⟨R.block_mem _,?_⟩
  rw [← S.block_eq hd hx]
  intro y hy
  exact S.mem_block.mpr ⟨he (R.mem_block.mp hy).1, he (R.mem_block.mp hy).2⟩

theorem inside_sum {D : Finset α} :
    (∑ C ∈ R.inside D, R.mass C) = (R.inside D).card + (R.endpoints D).card := by
  simp only [mass, sum_add_distrib, endpoints, sum_const, smul_eq_mul, mul_one]
  rw [card_eq_sum_ones (filter _ _), sum_filter]

theorem base_mass (he : R.Extends S) {D : Finset α} (hd : D ∈ S.blocks) :
    S.mass D ≤ ∑ C ∈ R.inside D, R.mass C := by
  rw [inside_sum]
  obtain ⟨x,hx⟩ := S.block_nonempty hd
  have hc := card_pos.mpr (show (R.inside D).Nonempty from ⟨_,R.inside_block S he hd hx⟩)
  unfold mass
  split
  next h =>
    have h' : (R.endpoints D).Nonempty := by
      rcases h with hi|hi
      · obtain ⟨B,hB,hBD⟩ := R.has_source ⟨x,hx⟩ (fun _ _ h r => hi h (he r))
        obtain ⟨hb,hi'⟩ := mem_filter.mp hB
        exact ⟨B,mem_filter.mpr ⟨R.mem_inside.mpr ⟨hb,hBD⟩,Or.inl hi'⟩⟩
      · obtain ⟨B,hB,hBD⟩ := R.rev.has_source ⟨x,hx⟩ (fun _ _ h r => hi h (he r))
        obtain ⟨hb,hi'⟩ := mem_filter.mp hB
        rw [rev_blocks] at hb
        exact ⟨B,mem_filter.mpr ⟨R.mem_inside.mpr ⟨hb,hBD⟩,Or.inr hi'⟩⟩
    have := card_pos.mpr h'
    omega
  · omega

def Lost (C : Finset α) : Prop :=
  C ∈ R.blocks ∧ R.Extreme C ∧ ¬ (C ∈ S.blocks ∧ S.Extreme C)

theorem one_loss (he : R.Extends S) {D A : Finset α} (hd : D ∈ S.blocks)
    (hA : R.Lost S A) (ha : A ⊆ D) :
    S.mass D + 1 ≤ ∑ C ∈ R.inside D, R.mass C := by
  rw [inside_sum]
  have hi := R.mem_inside.mpr ⟨hA.1,ha⟩
  have h1 := card_pos.mpr (show (R.endpoints D).Nonempty from
    ⟨A,mem_filter.mpr ⟨hi,hA.2.1⟩⟩)
  have hc := card_pos.mpr (show (R.inside D).Nonempty from ⟨A,hi⟩)
  unfold mass
  split
  next h =>
    have hn : ¬ D ⊆ A := fun hn => hA.2.2 ((show D = A from Subset.antisymm hn ha) ▸ ⟨hd,h⟩)
    obtain ⟨x,hx,hxa⟩ := not_subset.mp hn
    have h2 := one_lt_card.mpr
      (show ∃ a ∈ R.inside D, ∃ b ∈ R.inside D, a ≠ b from
        ⟨A,hi,_,R.inside_block S he hd hx,fun e => hxa (e.symm ▸ R.self_block x)⟩)
    omega
  · omega

theorem local_mass (he : R.Extends S) {A B D : Finset α} (hd : D ∈ S.blocks)
    (hA : R.Lost S A) (hB : R.Lost S B) (hne : A ≠ B) :
    (S.mass D + (if A ⊆ D then 1 else 0)) + (if B ⊆ D then 1 else 0) ≤
      ∑ C ∈ R.inside D, R.mass C := by
  by_cases ha : A ⊆ D <;> by_cases hb : B ⊆ D
  · have ia := R.mem_inside.mpr ⟨hA.1,ha⟩
    have ib := R.mem_inside.mpr ⟨hB.1,hb⟩
    have f1 : 1 < (R.inside D).card := one_lt_card.mpr ⟨A,ia,B,ib,hne⟩
    have f2 : 1 < (R.endpoints D).card := one_lt_card.mpr
      ⟨A,mem_filter.mpr ⟨ia,hA.2.1⟩,B,mem_filter.mpr ⟨ib,hB.2.1⟩,hne⟩
    rw [inside_sum,ite_eq_left ha,ite_eq_left hb]
    unfold mass
    split <;> omega
  · simpa only [ite_eq_left ha,ite_eq_right hb,add_zero] using R.one_loss S he hd hA ha
  · simpa only [ite_eq_right ha,ite_eq_left hb,add_zero] using R.one_loss S he hd hB hb
  · simpa only [ite_eq_right ha,ite_eq_right hb,add_zero] using R.base_mass S he hd

theorem fibers (he : R.Extends S) (f : Finset α → ℕ) :
    (∑ D ∈ S.blocks, ∑ C ∈ R.inside D, f C) = ∑ C ∈ R.blocks, f C := by
  let g (C : Finset α) := if h : C ∈ R.blocks then S.block (R.block_nonempty h).choose else ∅
  have hg (C) (h : C ∈ R.blocks) : g C ∈ S.blocks := by
    unfold g
    rw [dite_eq_left h]
    exact S.block_mem _
  have hs : ∀ D ∈ S.blocks, R.inside D = R.blocks.filter (fun C => g C = D) := by
    intro D hd
    ext C
    rw [mem_inside,mem_filter]
    refine and_congr_right (fun hc => ?_)
    let x := (R.block_nonempty hc).choose
    have hx : x ∈ C := (R.block_nonempty hc).choose_spec
    have hg' : g C = S.block x := dite_eq_left hc
    rw [hg']
    exact ⟨fun h => S.block_eq hd (h hx), fun h => by
      rw [← R.block_eq hc hx]
      exact (R.mem_inside.mp (R.inside_block S he hd
        (show x ∈ D by rw [← h]; exact S.self_block x))).2⟩
  exact (sum_congr rfl fun D hd => by rw [hs D hd]).trans (sum_fiberwise_of_maps_to hg f)

theorem count_once (he : R.Extends S) {C : Finset α} (hc : C ∈ R.blocks) :
    (∑ D ∈ S.blocks, if C ⊆ D then 1 else 0) = (1:ℕ) := by
  obtain ⟨x,hx⟩ := R.block_nonempty hc
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have heq : S.blocks.filter (fun D => C ⊆ D) = {S.block x} := by
    ext D
    rw [mem_filter,mem_singleton]
    refine ⟨fun h => (S.block_eq h.1 (h.2 hx)).symm,?_⟩
    rintro rfl
    refine ⟨S.block_mem x,?_⟩
    rw [← R.block_eq hc hx]
    exact (R.mem_inside.mp (R.inside_block S he (S.block_mem x) (S.self_block x))).2
  rw [heq,card_singleton]

theorem lose_two (he : R.Extends S) {A B : Finset α}
    (hA : R.Lost S A) (hB : R.Lost S B) (hne : A ≠ B) :
    S.potential + 2 ≤ R.potential := by
  have h := sum_le_sum (s := S.blocks) (fun D hd => R.local_mass S he hd hA hB hne)
  rw [sum_add_distrib, sum_add_distrib, R.count_once S he hA.1, R.count_once S he hB.1,
    R.fibers S he] at h
  exact h

end Reach
end Orbital
end

/- Potential -/
open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α : Type*} [Fintype α]

namespace Reach

variable (R S : Reach α)

/-- Completed weak components cannot be joined to another component. -/
def Fixed := ∀ C ∈ R.blocks, R.twoEnded C → C ∈ S.blocks ∧ S.twoEnded C

theorem bad_source (he : R.Extends S) (hf : R.Fixed S) {A : Finset α}
    (ha : A ∈ R.sources) (ha' : A ∉ S.sources) :
    R.Lost S A ∧ ¬ R.rev.Initial A := by
  obtain ⟨hb,hi⟩ := mem_filter.mp ha
  have hn : ¬ R.rev.Initial A := by
    intro ht
    obtain ⟨h,hI,-⟩ := hf A hb ⟨hi,ht⟩
    exact ha' (mem_filter.mpr ⟨h,hI⟩)
  refine ⟨⟨hb,Or.inl hi,?_⟩,hn⟩
  rintro ⟨hs,hinit|hfinal⟩
  · exact ha' (mem_filter.mpr ⟨hs,hinit⟩)
  · exact hn fun _ _ h r => hfinal h (he r)

theorem drop (he : R.Extends S) (hf : R.Fixed S)
    {P : Set (Equiv.Perm α)} (ht : TransOn P) (hs : R.Shift S P) (hn : ¬ R.Symm) :
    S.potential + 2 ≤ R.potential := by
  obtain ⟨A,hA,hA'⟩ := R.source_change S ht hs hn
  have hr : R.rev.Shift S.rev P := fun a ha _ _ r => hs a ha r
  have hn' : ¬ R.rev.Symm := fun h => hn fun _ _ r => h r
  obtain ⟨B,hB,hB'⟩ := R.rev.source_change S.rev ht hr hn'
  have he' : R.rev.Extends S.rev := fun _ _ r => he r
  have hf' : R.rev.Fixed S.rev := by
    intro C hc hc'
    rw [rev_blocks] at hc
    obtain ⟨hsb,hi,ht'⟩ := hf C hc ⟨hc'.2,hc'.1⟩
    rw [rev_blocks]
    exact ⟨hsb,ht',hi⟩
  obtain ⟨h1,hneq⟩ := R.bad_source S he hf hA hA'
  obtain ⟨⟨hb,hE,hnE⟩,-⟩ := R.rev.bad_source S.rev he' hf' hB hB'
  have h2 : R.Lost S B := by
    rw [rev_blocks] at hb hnE
    exact ⟨hb, Or.symm hE, fun h => hnE ⟨h.1,Or.symm h.2⟩⟩
  exact R.lose_two S he h1 h2 (fun h => hneq (h.symm ▸ (mem_filter.mp hB).2))

theorem initial_of_symm (hs : R.Symm) {C : Finset α} (hc : C ∈ R.blocks) :
    R.Initial C := by
  intro x y hy hxy
  rw [← R.block_eq hc hy]
  exact R.mem_block.mpr ⟨hs hxy,hxy⟩

theorem symmetric_mass (hs : R.Symm) :
    R.potential = R.blocks.card * 2 := by
  apply sum_const_nat
  intro C hc
  have h : R.Extreme C := Or.inl (R.initial_of_symm hs hc)
  rw [mass,ite_eq_left h]

theorem lower (he : R.Extends S) (hs : S.Symm) :
    S.blocks.card * 2 ≤ R.potential := by
  rw [← S.symmetric_mass hs]
  unfold potential
  rw [← R.fibers S he]
  exact sum_le_sum fun D hd => R.base_mass S he hd

theorem card_le (he : R.Extends S) : S.blocks.card ≤ R.blocks.card := by
  rw [card_eq_sum_ones R.blocks,← R.fibers S he,card_eq_sum_ones S.blocks]
  apply sum_le_sum
  intro D hd
  obtain ⟨x,hx⟩ := S.block_nonempty hd
  simpa using
    (card_pos.mpr (show (R.inside D).Nonempty from ⟨_,R.inside_block S he hd hx⟩))

theorem extends_back (he : R.Extends S) (hc : R.blocks.card ≤ S.blocks.card)
    (hs : S.Symm) : S.Extends R := by
  intro x y hxy
  let D := S.block x
  have hd : D ∈ S.blocks := S.block_mem x
  have hx : x ∈ D := S.self_block x
  have hy : y ∈ D := S.mem_block.mpr ⟨hxy,hs hxy⟩
  have heq : R.block x = R.block y := by
    by_contra hn
    have hlt : 1 < (R.inside D).card := one_lt_card.mpr
      ⟨_,R.inside_block S he hd hx,_,R.inside_block S he hd hy,hn⟩
    have h : S.blocks.card < R.blocks.card := by
      rw [card_eq_sum_ones R.blocks,← R.fibers S he,card_eq_sum_ones S.blocks]
      apply sum_lt_sum
      · intro B hb
        obtain ⟨z,hz⟩ := S.block_nonempty hb
        simpa using
          (card_pos.mpr (show (R.inside B).Nonempty from ⟨_,R.inside_block S he hb hz⟩))
      · exact ⟨D,hd,by simpa using hlt⟩
    omega
  exact (R.mem_block.mp (show y ∈ R.block x by rw [heq]; exact R.self_block y)).1

end Reach
end Orbital
end

/- Orbit -/
open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α : Type*}

/-- The transformation f can be produced using at most n letters from A. -/
inductive Short (A : Set (α → α)) : ℕ → (α → α) → Prop
  | empty (n : ℕ) : Short A n id
  | step {n f a} : Short A n f → a ∈ A → Short A (n+1) (a ∘ f)

variable {A : Set (α → α)} {n m : ℕ} {f g : α → α}

theorem Short.weaken (h : Short A n f) : Short A (n+1) f := by
  induction h with
  | empty => exact .empty _
  | step _ ha ih => exact .step ih ha
theorem Short.mono (h : Short A n f) (hn : n ≤ m) : Short A m f := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih.weaken
theorem Short.alphabet {B : Set (α → α)} (h : Short A n f) (ha : A ⊆ B) : Short B n f := by
  induction h with
  | empty => exact .empty _
  | step _ hl ih => exact .step ih (ha hl)
theorem Short.letter (h : f ∈ A) : Short A 1 f := .step (.empty 0) h
theorem Short.concat (h : Short A n f) (h' : Short A m g) : Short A (n+m) (g ∘ f) := by
  induction h' with
  | empty => exact h.mono (by omega)
  | @step i p a hp ha ih => exact Short.step (f := p ∘ f) (a := a) ih ha
theorem Short.front (h : Short A (n+1) f) :
    f = id ∨ ∃ a ∈ A, ∃ g, Short A n g ∧ f = g ∘ a := by
  induction n generalizing f with
  | zero =>
    cases h with
    | empty => exact Or.inl rfl
    | @step _ p a hp ha =>
      cases hp with
      | empty => exact Or.inr ⟨a,ha,id,.empty 0,rfl⟩
  | succ n ih =>
    cases h with
    | empty => exact Or.inl rfl
    | @step _ p a hp ha =>
      right
      rcases ih hp with rfl|⟨b,hb,q,hq,rfl⟩
      · exact ⟨a,ha,id,.empty _,rfl⟩
      · exact ⟨b,hb,a ∘ q,.step hq ha,rfl⟩

/-- Conversion to an explicit word with the convention that letters act left to right. -/
theorem Short.to_list (h : Short A n f) :
    ∃ w : List (α → α), w.length ≤ n ∧ (∀ a ∈ w, a ∈ A) ∧
      ∀ p, w.foldl (fun x a => a x) p = f p := by
  induction h with
  | empty => exact ⟨[],Nat.zero_le _,by simp,fun _ => rfl⟩
  | @step j p a hp ha ih =>
    obtain ⟨w,hw,hA,hp'⟩ := ih
    refine ⟨w ++ [a],by simpa using hw,?_,?_⟩
    · intro b hb
      simp only [List.mem_append,List.mem_singleton] at hb
      rcases hb with h|rfl
      · exact hA b h
      · exact ha
    · intro z
      simp [List.foldl_append,hp']

def permLetters (P : Set (Equiv.Perm α)) : Set (α → α) :=
  {a | ∃ b ∈ P, a = ⇑b}
variable {P : Set (Equiv.Perm α)}

theorem Short.bij (h : Short (permLetters P) n f) : Function.Bijective f := by
  induction h with
  | empty => exact Function.bijective_id
  | step _ ha ih =>
    obtain ⟨a,ha,rfl⟩ := ha
    exact a.bijective.comp ih

theorem reach_all [Fintype α] (ht : TransOn P) (x y : α) :
    ∃ f, Short (permLetters P) (Fintype.card α - 1) f ∧ f x = y := by
  let B (i : ℕ) := Finset.univ.filter (fun z => ∃ f, Short (permLetters P) i f ∧ f x = z)
  have hm (i z) : z ∈ B i ↔ ∃ f, Short (permLetters P) i f ∧ f x = z := by simp [B]
  have hx (i) : x ∈ B i := (hm i x).2 ⟨_, .empty _,rfl⟩
  have grow (i) (hy : y ∉ B i) : B i ⊂ B (i+1) := by
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨f,hf,rfl⟩ := (hm _ _).1 hz
      exact (hm _ _).2 ⟨f,hf.weaken,rfl⟩
    · obtain ⟨a,ha,z,hz,haz⟩ := ht (fun j => j ∉ B i) ⟨y,hy⟩ ⟨x,not_not.mpr (hx _)⟩
      obtain ⟨f,hf,rfl⟩ := (hm _ _).1 (not_not.mp hz)
      exact fun h => haz (h ((hm _ _).2 ⟨a ∘ f,.step hf ⟨a,ha,rfl⟩,rfl⟩))
  by_contra hn
  have hy : ∀ i ≤ Fintype.card α - 1, y ∉ B i := by
    intro i hi h
    obtain ⟨f,hf,hxy⟩ := (hm _ _).1 h
    exact hn ⟨f,hf.mono hi,hxy⟩
  have hcard : ∀ i ≤ Fintype.card α, i+1 ≤ (B i).card := by
    intro i hi
    induction i with
    | zero => exact card_pos.mpr ⟨_,hx _⟩
    | succ i ih =>
      have := card_lt_card (grow i (hy i (by omega)))
      have := ih (by omega)
      omega
  have := hcard _ le_rfl
  have := card_le_univ (B (Fintype.card α))
  omega

variable (P : Set (Equiv.Perm α)) (E : α → α → Prop)
open Relation
def edge (i : ℕ) (x y : α) := ∃ u v f, E u v ∧ Short (permLetters P) i f ∧ f u = x ∧ f v = y
def und (i : ℕ) (x y : α) := edge P E i x y ∨ edge P E i y x
def close (e : α → α → Prop) : Reach α where
  rel := ReflTransGen e
  refl _ := .refl
  trans := ReflTransGen.trans

def strong (i : ℕ) := close (edge P E i)
def weak (i : ℕ) := close (und P E i)
variable {P E}
theorem edge_mono (h : n ≤ m) : edge P E n ≤ edge P E m := by
  rintro x y ⟨u,v,f,h,hf,rfl,rfl⟩
  exact ⟨u,v,f,h,hf.mono ‹n ≤ m›,rfl,rfl⟩
theorem strong_mono (h : n ≤ m) : (strong P E n).Extends (strong P E m) :=
  fun x y he => ReflTransGen.mono (edge_mono h) x y he
theorem weak_mono (h : n ≤ m) : (weak P E n).Extends (weak P E m) := by
  intro x y he
  exact ReflTransGen.mono (r := und P E n) (p := und P E m)
    (fun _ _ h' => Or.imp (edge_mono h _ _) (edge_mono h _ _) h') x y he
theorem strong_weak : (strong P E n).Extends (weak P E n) :=
  fun x y he => ReflTransGen.mono (r := edge P E n) (p := und P E n) (fun _ _ h' => Or.inl h') x y he
theorem weak_symm : (weak P E n).Symm := by
  intro x y h
  change ReflTransGen (und P E n) x y at h
  exact ReflTransGen.mono (p := und P E n) (r := Function.swap (und P E n)) (fun a b e => Or.symm e) y x
    (ReflTransGen.swap y x h)
theorem edge_shift (a : Equiv.Perm α) (ha : a ∈ P) {x y}
    (h : edge P E n x y) : edge P E (n+1) (a x) (a y) := by
  obtain ⟨u,v,f,h,hf,rfl,rfl⟩ := h
  exact ⟨u,v,a ∘ f,h,.step hf ⟨a,ha,rfl⟩,rfl,rfl⟩
theorem strong_shift : (strong P E n).Shift (strong P E (n+1)) P :=
  fun a ha x y h => ReflTransGen.lift a (r := edge P E n) (p := edge P E (n+1))
    (fun _ _ h' => edge_shift a ha h') x y h
theorem weak_shift : (weak P E n).Shift (weak P E (n+1)) P :=
  fun a ha x y h => ReflTransGen.lift a (r := und P E n) (p := und P E (n+1))
    (fun _ _ h' => Or.imp (edge_shift a ha) (edge_shift a ha) h') x y h
end Orbital
end

/- Saturation -/
open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α : Type*} [Fintype α]
open Relation
variable {P : Set (Equiv.Perm α)} {E : α → α → Prop} {i j t : ℕ}

omit [Fintype α] in
theorem close_le {e : α → α → Prop} {R : Reach α} (h : e ≤ R.rel) :
    (close e).Extends R := by
  intro x y he
  change ReflTransGen e x y at he
  induction he with
  | refl => exact R.refl _
  | tail _ hd ih => exact R.trans ih (h _ _ hd)

omit [Fintype α] in
theorem weak_le {R : Reach α} (hs : R.Symm) (h : (strong P E i).Extends R) :
    (weak P E i).Extends R := by
  apply close_le
  intro x y hr
  rcases hr with hr|hr
  · exact h (show (strong P E i).rel x y from ReflTransGen.single hr)
  · exact hs (h (show (strong P E i).rel y x from ReflTransGen.single hr))

omit [Fintype α] in
theorem weak_stop (he : (weak P E (i+1)).Extends (weak P E i)) (t : ℕ) :
    (weak P E t).Extends (weak P E i) := by
  apply weak_le weak_symm
  apply close_le
  rintro x y ⟨p,q,f,hpq,hf,rfl,rfl⟩
  induction hf with
  | empty =>
      exact ReflTransGen.single (r := und P E i) (Or.inl ⟨p,q,id,hpq,.empty _,rfl,rfl⟩)
  | @step n f a hf ha ih =>
      obtain ⟨a,ha,rfl⟩ := ha
      exact he (weak_shift a ha ih)

theorem weak_stable (hi : Fintype.card α - 1 ≤ i) (t : ℕ) :
    (weak P E t).Extends (weak P E i) := by
  by_contra hn
  have fall (j) (hj : j ≤ i) : (weak P E (j+1)).blocks.card < (weak P E j).blocks.card := by
    by_contra! h
    have he := (weak P E j).extends_back _ (weak_mono (Nat.le_succ j)) h weak_symm
    exact hn fun _ _ h' => weak_mono hj (weak_stop he t h')
  have bound (j) (hj : j ≤ i+1) : (weak P E j).blocks.card + j ≤ Fintype.card α := by
    induction j with
    | zero =>
      rw [Nat.add_zero,← card_univ]
      exact card_image_le
    | succ j ih =>
      have := fall j (by omega)
      have := ih (by omega)
      omega
  have hpos : 0 < (weak P E (i+1)).blocks.card := by
    unfold Reach.Extends at hn
    push Not at hn
    obtain ⟨x,_⟩ := hn
    exact card_pos.mpr ⟨_,(weak P E (i+1)).block_mem x⟩
  have := bound _ le_rfl
  omega

omit [Fintype α] in
theorem initial_close {e : α → α → Prop} {C : Finset α}
    (h : ∀ ⦃x y⦄, y ∈ C → e x y → x ∈ C) : (close e).Initial C := by
  intro x y hy he
  change ReflTransGen e x y at he
  induction he with
  | refl => exact hy
  | tail _ h' ih => exact ih (h hy h')

omit [Fintype α] in
theorem twoEnded_weak {C : Finset α} (hc : (strong P E i).twoEnded C) :
    (weak P E i).Initial C := by
  apply initial_close
  intro x y hy he
  rcases he with he | he
  · exact hc.1 hy (ReflTransGen.single he)
  · exact hc.2 hy (ReflTransGen.single he)

theorem strong_fixed (hi : Fintype.card α - 1 ≤ i) :
    (strong P E i).Fixed (strong P E (i+1)) := by
  intro C hc he
  have hw := twoEnded_weak he
  have hh : (weak P E (i+1)).Initial C := fun _ _ h h' => hw h (weak_stable hi _ h')
  have hin : (strong P E (i+1)).Initial C := fun _ _ h h' => hh h (strong_weak h')
  have hout : (strong P E (i+1)).rev.Initial C := fun _ _ h h' => hh h (weak_symm (strong_weak h'))
  refine ⟨?_,hin,hout⟩
  obtain ⟨x,rfl⟩ := (strong P E i).mem_blocks.mp hc
  apply (strong P E (i+1)).mem_blocks.mpr
  refine ⟨x,?_⟩
  ext y
  rw [Reach.mem_block]
  constructor
  · exact fun h => hin ((strong P E i).self_block x) h.2
  · intro h
    have h' := (strong P E i).mem_block.mp h
    exact ⟨strong_mono (Nat.le_succ i) h'.1,strong_mono (Nat.le_succ i) h'.2⟩

theorem extreme_size (ht : TransOn P) (hE : ∃ p q, E p q ∧ p ≠ q)
    (hi : Fintype.card α - 1 ≤ i) :
    ∀ C ∈ (strong P E i).blocks, (strong P E i).Extreme C → 2 ≤ C.card := by
  intro C hc hx
  obtain ⟨p,q,hpq,hne⟩ := hE
  obtain ⟨x,hxC⟩ := (strong P E i).block_nonempty hc
  rcases hx with hin|hout
  · obtain ⟨f,hf,rfl⟩ := reach_all ht q x
    have h : (strong P E i).rel (f p) (f q) :=
      ReflTransGen.single (r := edge P E i) ⟨p,q,f,hpq,hf.mono hi,rfl,rfl⟩
    exact one_lt_card.mpr ⟨_,hin hxC h,_,hxC,fun h => hne (hf.bij.1 h)⟩
  · obtain ⟨f,hf,rfl⟩ := reach_all ht p x
    have h : (strong P E i).rel (f p) (f q) :=
      ReflTransGen.single (r := edge P E i) ⟨p,q,f,hpq,hf.mono hi,rfl,rfl⟩
    exact one_lt_card.mpr ⟨_,hxC,_,hout hxC h,fun h => hne (hf.bij.1 h)⟩

variable (P E) in
def components := (weak P E (Fintype.card α - 1)).blocks.card
variable (P E) in
def radius := (Fintype.card α - 1) + (Fintype.card α / 2 - components P E)

theorem strong_lower : components P E * 2 ≤ (strong P E i).potential :=
  (strong P E i).lower _ (fun _ _ h => weak_stable le_rfl i (strong_weak h)) weak_symm

theorem orbital_radius (ht : TransOn P) (hE : ∃ p q, E p q ∧ p ≠ q) :
    (weak P E (Fintype.card α - 1)).Extends (strong P E (radius P E)) := by
  let d := Fintype.card α - 1
  let r := Fintype.card α / 2 - components P E
  let G := fun j => strong P E (d+j)
  by_contra hn
  have not_symm (j) (hj : j ≤ r) : ¬ (G j).Symm := by
    intro hs
    have hw : (weak P E d).Extends (G j) := weak_le hs (strong_mono (Nat.le_add_right _ _))
    exact hn fun _ _ h => strong_mono (Nat.add_le_add_left hj d) (hw h)
  have bound (j) (hj : j ≤ r+1) :
      (G j).potential + j*2 ≤ Fintype.card α := by
    induction j with
    | zero => exact (G 0).upper (extreme_size ht hE le_rfl)
    | succ j ih =>
      have h := (G j).drop (G (j+1)) (strong_mono (Nat.le_succ _))
        (strong_fixed (Nat.le_add_right d j)) ht strong_shift (not_symm j (by omega))
      have := ih (by omega)
      omega
  have h := bound _ le_rfl
  have hl : components P E * 2 ≤ (G (r+1)).potential := strong_lower
  unfold r at h hl
  omega

end Orbital
end

/- Refine -/
open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α : Type*} [Fintype α]
variable {A : Set (α → α)} {P : Set (Equiv.Perm α)} {E : α → α → Prop}
variable {S : Finset α} {i j : ℕ} {f g : α → α}

def pre (f : α → α) (S : Finset α) : Finset α := univ.filter (fun x => f x ∈ S)
@[simp] theorem mem_pre {p : α} : p ∈ pre f S ↔ f p ∈ S := by simp [pre]
@[simp] theorem pre_id (S : Finset α) : pre id S = S := by ext; simp
@[simp] theorem pre_comp (g f : α → α) (S : Finset α) :
    pre (g ∘ f) S = pre f (pre g S) := by ext; simp

def Sync (A : Set (α → α)) := ∃ i f z, Short A i f ∧ ∀ x, f x = z
def Balanced (A : Set (α → α)) (W : Reach α) :=
  ∀ a ∈ A, ∀ U, W.Initial U → (pre a U).card = U.card

/-- Two states agree if tests ending in S give the same answer up to time i. -/
def agree (A : Set (α → α)) (S : Finset α) (i : ℕ) : Reach α where
  rel x y := ∀ f, Short A i f → (f x ∈ S ↔ f y ∈ S)
  refl _ _ _ := Iff.rfl
  trans h k f hf := (h f hf).trans (k f hf)
omit [Fintype α] in
theorem agree_symm : (agree A S i).Symm := fun _ _ h f hf => (h f hf).symm
omit [Fintype α] in
theorem agree_mono (h : i ≤ j) : (agree A S j).Extends (agree A S i) :=
  fun _ _ he f hf => he f (hf.mono h)

omit [Fintype α] in
theorem agree_stop (he : (agree A S i).Extends (agree A S (i+1))) (j : ℕ) :
    (agree A S i).Extends (agree A S j) := by
  induction j with
  | zero => exact agree_mono (Nat.zero_le _)
  | succ j ih =>
    intro x y h f hf
    rcases hf.front with rfl|⟨a,ha,g,hg,rfl⟩
    · exact h id (.empty _)
    · apply ih (x := a x) (y := a y) _ g hg
      intro q hq
      have hlen : Short A (i+1) (q ∘ a) := by
        rw [Nat.add_comm]
        exact (Short.letter ha).concat hq
      exact he h _ hlen

theorem agree_two (A : Set (α → α)) (hp : 0 < S.card) (hq : S.card < Fintype.card α) :
    2 ≤ (agree A S 0).blocks.card := by
  obtain ⟨x,hx⟩ := card_pos.mp hp
  have hn : ¬ (univ : Finset α) ⊆ S := by
    intro h
    have := card_le_card h
    rw [card_univ] at this
    omega
  obtain ⟨y,-,hy⟩ := not_subset.mp hn
  let R := agree A S 0
  refine one_lt_card.mpr ⟨_,R.block_mem x,_,R.block_mem y,?_⟩
  intro he
  have hxy := (R.mem_block.mp (show y ∈ R.block x by rw [he]; exact R.self_block y)).1
  exact hy ((hxy id (.empty _)).mp hx)

theorem pre_card_of_all {W : Reach α} (hb : Balanced A W) (hf : Short A i f)
    (hu : ∀ g, Short A i g → W.Initial (pre g S)) : (pre f S).card = S.card := by
  induction i generalizing f with
  | zero =>
    cases hf
    exact congrArg Finset.card (pre_id _)
  | succ i ih =>
    rcases hf.front with rfl|⟨a,ha,g,hg,rfl⟩
    · rw [pre_id]
    · rw [pre_comp,hb _ ha _ (hu _ hg.weaken)]
      exact ih hg (fun w hw => hu w hw.weaken)

theorem eventually_split {W : Reach α} (hb : Balanced A W) (hs : Sync A)
    (hp : 0 < S.card) (hq : S.card < Fintype.card α) :
    ∃ i f, Short A i f ∧ ¬ W.Initial (pre f S) := by
  by_contra! h
  obtain ⟨i,f,z,hf,hr⟩ := hs
  have hcard := pre_card_of_all hb hf (h i)
  by_cases hz : z ∈ S
  · have he : pre f S = univ := by ext; simp [hr,hz]
    rw [he,card_univ] at hcard
    omega
  · have he : pre f S = ∅ := by ext; simp [hr,hz]
    rw [he,card_empty] at hcard
    omega

/-- The state-distinguishing partition refines strictly at every step
until some preimage sees two states of the same block differently. -/
theorem short_split {W : Reach α} (hw : W.Symm) (hb : Balanced A W) (hs : Sync A)
    (hp : 0 < S.card) (hq : S.card < Fintype.card α) :
    ∃ f, Short A (W.blocks.card-1) f ∧ ¬ W.Initial (pre f S) := by
  let b := W.blocks.card
  by_contra! hn
  have he : W.Extends (agree A S (b-1)) := by
    intro x y h f hf
    have hh := hn f hf
    exact ⟨fun h' => mem_pre.mp (hh (mem_pre.mpr h') (hw h)),
      fun h' => mem_pre.mp (hh (mem_pre.mpr h') h)⟩
  obtain ⟨t,f,hf,hnf⟩ := eventually_split hb hs hp hq
  have hc (i) (hi : i ≤ b-1) : i + 2 ≤ (agree A S i).blocks.card := by
    induction i with
    | zero => exact agree_two A hp hq
    | succ i ih =>
      have hin : i ≤ b-1 := by omega
      have hfine : (agree A S i).blocks.card < (agree A S (i+1)).blocks.card := by
        by_contra! h
        have hstop := (agree A S (i+1)).extends_back _
          (agree_mono (Nat.le_succ i)) h agree_symm
        apply hnf
        intro x y hy hxy
        have hxy' := agree_mono hin (he hxy)
        exact mem_pre.mpr ((agree_stop hstop t hxy' _ hf).mpr (mem_pre.mp hy))
      have := ih hin
      omega
  have bound : (agree A S (b-1)).blocks.card ≤ b := W.card_le _ he
  have := hc _ le_rfl
  omega

theorem equal_size_split {W : Reach α} (hb : Balanced A W)
    (hs : ∃ f, Short A i f ∧ ¬ W.Initial (pre f S)) :
    ∃ f, Short A i f ∧ ¬ W.Initial (pre f S) ∧ (pre f S).card = S.card := by
  induction i with
  | zero =>
    obtain ⟨f,hf,hh⟩ := hs
    cases hf
    exact ⟨id,.empty _,hh,by rw [pre_id]⟩
  | succ i ih =>
    by_cases h : ∃ f, Short A i f ∧ ¬ W.Initial (pre f S)
    · obtain ⟨f,hf,hh,he⟩ := ih h
      exact ⟨f,hf.weaken,hh,he⟩
    push Not at h
    obtain ⟨f,hf,hh⟩ := hs
    refine ⟨f,hf,hh,?_⟩
    rcases hf.front with rfl|⟨a,ha,g,hg,rfl⟩
    · rw [pre_id]
    · rw [pre_comp,hb _ ha _ (h _ hg)]
      exact pre_card_of_all hb hg h

end Orbital
end

/- Defect -/
open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α : Type*} [Fintype α]
variable {A : Set (α → α)} {P : Set (Equiv.Perm α)} {E : α → α → Prop}
variable {S : Finset α} {i j : ℕ} {f g : α → α}

def rank (a : α → α) := (univ.image a).card

/-- An arc records the missing output h and the double output d. -/
def Signature (a : α → α) (h d : α) := h ≠ d ∧ ∀ S : Finset α,
    (pre a S).card + (if h ∈ S then 1 else 0) = S.card + (if d ∈ S then 1 else 0)

def defects (A : Set (α → α)) (h d : α) := ∃ a ∈ A, Signature a h d

theorem bij_pre_card (hb : Function.Bijective f) (S : Finset α) :
    (pre f S).card = S.card := by
  let e := Equiv.ofBijective _ hb
  have he : pre f S = S.map e.symm.toEmbedding := by
    ext x
    rw [mem_pre,mem_map_equiv]
    rfl
  rw [he,card_map]

theorem rank_full (hf : rank f = Fintype.card α) : Function.Bijective f := by
  have he : (univ.image f).card = (univ : Finset α).card := hf.trans card_univ.symm
  have hi := card_image_iff.mp he
  have hs : univ.image f = univ := eq_univ_of_card _ hf
  refine ⟨fun _ _ h => hi (mem_univ _) (mem_univ _) h, ?_⟩
  intro y
  have hy : y ∈ univ.image f := by rw [hs]; exact mem_univ _
  obtain ⟨x,-,hx⟩ := mem_image.mp hy
  exact ⟨x,hx⟩

theorem rank_one (hf : rank f + 1 = Fintype.card α) :
    ∃ h d, Signature f h d := by
  let Y := univ.image f
  have hy : Y.card + 1 = Fintype.card α := hf
  obtain ⟨h,hh⟩ : ∃ h, h ∉ Y := by
    by_contra! h
    have := eq_univ_iff_forall.mpr h
    rw [this,card_univ] at hy
    omega
  have hnot : ¬ Function.Injective f := by
    intro hi
    have hc : Y.card = Fintype.card α := (card_image_of_injective _ hi).trans card_univ
    omega
  unfold Function.Injective at hnot
  push Not at hnot
  obtain ⟨p,q,hpq,hne⟩ := hnot
  let X := univ.erase p
  have him : X.image f = Y := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,-,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨x,mem_univ x,rfl⟩
    · intro hz
      obtain ⟨x,-,rfl⟩ := mem_image.mp hz
      by_cases h : x = p
      · subst x
        exact mem_image.mpr ⟨q,mem_erase.mpr ⟨hne.symm,mem_univ _⟩,hpq.symm⟩
      · exact mem_image.mpr ⟨x,mem_erase.mpr ⟨h,mem_univ _⟩,rfl⟩
  have hcard : X.card + 1 = Fintype.card α :=
    (card_erase_add_one (mem_univ p)).trans card_univ
  have hinj : Set.InjOn f (↑X : Set α) := card_image_iff.mp (by rw [him]; omega)
  have he : Y = univ.erase h := by
    have hsub : Y ⊆ univ.erase h :=
      fun x hx => mem_erase.mpr ⟨fun h => hh (h ▸ hx),mem_univ x⟩
    apply eq_of_subset_of_card_le hsub
    rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  have hmissing : ∀ x, f x ≠ h := fun x r => hh (mem_image.mpr ⟨x,mem_univ _,r⟩)
  refine ⟨h, f p, (hmissing p).symm, ?_⟩
  intro S
  let U := (pre f S).erase p
  have hus : U ⊆ X := fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩
  have hu : U.image f = S.erase h := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_erase.mpr ⟨hmissing x,mem_pre.mp (mem_erase.mp hx).2⟩
    · intro hz
      obtain ⟨hn,hz'⟩ := mem_erase.mp hz
      have hh' : z ∈ X.image f := by
        rw [him,he]
        exact mem_erase.mpr ⟨hn,mem_univ _⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh'
      exact mem_image.mpr ⟨x,mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_pre.mpr hz'⟩,rfl⟩
  have huC : (S.erase h).card = U.card := by
    rw [← hu]
    exact card_image_iff.mpr (hinj.mono (show (↑U : Set α) ⊆ ↑X from hus))
  have erase_count (V : Finset α) (z : α) :
      (V.erase z).card + (if z ∈ V then 1 else 0) = V.card := by
    by_cases hz : z ∈ V
    · rw [ite_eq_left hz, card_erase_add_one hz]
    · rw [ite_eq_right hz, erase_eq_of_notMem hz,add_zero]
  have hp := erase_count (pre f S) p
  simp only [show (pre f S).erase p = U from rfl, mem_pre] at hp
  have hs := erase_count S h
  omega

theorem rank_cases (h : Fintype.card α ≤ rank f + 1) :
    Function.Bijective f ∨ ∃ h d, Signature f h d := by
  have ub : rank f ≤ Fintype.card α := card_le_univ _
  by_cases he : rank f = Fintype.card α
  · exact Or.inl (rank_full he)
  · exact Or.inr (rank_one (by omega))

theorem defect_exists (hs : Sync A) (hn : 2 ≤ Fintype.card α)
    (hr : ∀ a ∈ A, Fintype.card α ≤ rank a + 1) :
    ∃ h d, defects A h d ∧ h ≠ d := by
  by_contra he
  have hbij : ∀ a ∈ A, Function.Bijective a := by
    intro a ha
    rcases rank_cases (hr a ha) with h|⟨p,q,h⟩
    · exact h
    · exact False.elim (he ⟨p,q,⟨a,ha,h⟩,h.1⟩)
  obtain ⟨i,f,z,hf,hrz⟩ := hs
  have hbi (j) (g) (hg : Short A j g) : Function.Bijective g := by
    induction hg with
    | empty => exact Function.bijective_id
    | step _ ha ih => exact (hbij _ ha).comp ih
  have h : 1 < (univ : Finset α).card := by rw [card_univ]; exact hn
  obtain ⟨x,-,y,-,hxy⟩ := one_lt_card.mp h
  exact hxy ((hbi i f hf).1 ((hrz x).trans (hrz y).symm))

theorem defect_balanced (P : Set (Equiv.Perm α))
    (hr : ∀ a ∈ A, Fintype.card α ≤ rank a + 1) (i : ℕ) :
    Balanced A (weak P (defects A) i) := by
  intro a ha S hS
  rcases rank_cases (hr a ha) with h|⟨p,q,h⟩
  · exact bij_pre_card h S
  · have he : edge P (defects A) i p q := ⟨p,q,id,⟨a,ha,h⟩,.empty _,rfl,rfl⟩
    have heq : p ∈ S ↔ q ∈ S := by
      exact ⟨fun hp => hS hp (Relation.ReflTransGen.single (Or.inr he)),
        fun hq => hS hq (Relation.ReflTransGen.single (Or.inl he))⟩
    have hit := h.2 S
    simp only [heq] at hit
    omega

end Orbital
end

/- Reset -/
open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α : Type*} [Fintype α]
variable {A : Set (α → α)} {P : Set (Equiv.Perm α)} {E : α → α → Prop}
variable {S : Finset α} {i j : ℕ} {f g : α → α}

/-- If an edge points into the target set, one inverse letter gains a state. -/
theorem grow_arc (hp : permLetters P ⊆ A) (he : E ≤ defects A)
    {x y : α} (e : edge P E i x y) (hx : x ∉ S) (hy : y ∈ S) :
    ∃ f, Short A (i+1) f ∧ (pre f S).card = S.card+1 := by
  obtain ⟨p,q,g,h,hg,rfl,rfl⟩ := e
  obtain ⟨a,ha,hs⟩ := he p q h
  refine ⟨g ∘ a,?_,?_⟩
  · rw [Nat.add_comm]
    exact (Short.letter ha).concat (hg.alphabet hp)
  · have h' := hs.2 (pre g S)
    simp only [mem_pre,ite_eq_right hx,ite_eq_left hy,add_zero] at h'
    rw [pre_comp,h',bij_pre_card hg.bij]

theorem grow_split (ht : TransOn P) (hp : permLetters P ⊆ A) (he : E ≤ defects A)
    (hE : ∃ p q, E p q ∧ p ≠ q)
    (hn : ¬ (weak P E (Fintype.card α - 1)).Initial S) :
    ∃ f, Short A (radius P E+1) f ∧ (pre f S).card = S.card+1 := by
  by_contra hn'
  apply hn
  have hg : (strong P E (radius P E)).Initial S := by
    apply initial_close
    intro x y hy hxy
    by_contra hx
    exact hn' (grow_arc hp he hxy hx hy)
  exact fun _ _ h h' => hg h (orbital_radius ht hE h')

def budget (n : ℕ) := n - 1 + n / 2

theorem grow (ht : TransOn P) (hp : permLetters P ⊆ A) (he : E ≤ defects A)
    (hE : ∃ p q, E p q ∧ p ≠ q) (hs : Sync A)
    (hb : Balanced A (weak P E (Fintype.card α - 1)))
    (hS : 0 < S.card) (hS' : S.card < Fintype.card α) :
    ∃ f, Short A (budget (Fintype.card α)) f ∧ (pre f S).card = S.card+1 := by
  obtain ⟨v,hv,hn,hv'⟩ := equal_size_split hb (short_split weak_symm hb hs hS hS')
  obtain ⟨f,hf,hf'⟩ := grow_split ht hp he hE hn
  have hc : 0 < components P E := by
    obtain ⟨p,-⟩ := hE
    exact card_pos.mpr ⟨_,(weak P E _).block_mem p⟩
  have hub := (strong P E (Fintype.card α - 1)).upper (extreme_size ht hE le_rfl)
  have hlo : components P E * 2 ≤ (strong P E (Fintype.card α - 1)).potential := strong_lower
  refine ⟨v ∘ f,(hf.concat hv).mono ?_,?_⟩
  · change radius P E + 1 + (components P E - 1) ≤ budget (Fintype.card α)
    unfold radius budget
    omega
  · rw [pre_comp,hf',hv']

theorem grow_last (ht : TransOn P) (hp : permLetters P ⊆ A)
    {p q : α} (h : defects A p q) (hS : S.card+1 = Fintype.card α) :
    ∃ f, Short A (Fintype.card α) f ∧ (pre f S).card = Fintype.card α := by
  have hnot : ¬ (univ : Finset α) ⊆ S := by
    intro hs
    have := card_le_card hs
    rw [card_univ] at this
    omega
  obtain ⟨x,-,hx⟩ := not_subset.mp hnot
  obtain ⟨g,hg,rfl⟩ := reach_all ht p x
  have eq : insert (g p) S = univ := eq_univ_of_card _ ((card_insert_of_notMem hx).trans hS)
  have hn : g q ≠ g p := by
    obtain ⟨a,-,h⟩ := h
    exact fun e => h.1 (hg.bij.1 e.symm)
  have hq : g q ∈ S :=
    (mem_insert.mp (show g q ∈ insert (g p) S by rw [eq]; exact mem_univ _)).resolve_left hn
  have hed : edge P (defects A) (Fintype.card α - 1) (g p) (g q) :=
    ⟨p,q,g,h,hg,rfl,rfl⟩
  obtain ⟨f,hf,he⟩ := grow_arc hp le_rfl hed hx hq
  exact ⟨f,hf.mono (by omega),he.trans hS⟩

def bound (n : ℕ) := 1 + n + (n-3) * budget n

theorem reset_bound_balanced (ht : TransOn P) (hp : permLetters P ⊆ A) (he : E ≤ defects A)
    (hE : ∃ p q, E p q ∧ p ≠ q) (hs : Sync A)
    (hb : Balanced A (weak P E (Fintype.card α - 1))) (hn : 3 ≤ Fintype.card α) :
    ∃ f z, Short A (bound (Fintype.card α)) f ∧ ∀ x, f x = z := by
  obtain ⟨p,q,hpq,hne⟩ := hE
  have hh : ∃ p q, E p q ∧ p ≠ q := ⟨p,q,hpq,hne⟩
  obtain ⟨a,ha,h⟩ := he p q hpq
  let n := Fintype.card α
  have hn' : 3 ≤ n := hn
  have hbuild : ∀ t ≤ n-3, ∃ f, Short A (1 + t * budget n) f ∧
      (pre f {q}).card = 2+t := by
    intro t ht'
    induction t with
    | zero =>
      have h' := h.2 {q}
      simp [hne] at h'
      exact ⟨a,by simpa using Short.letter ha,h'⟩
    | succ t ih =>
      obtain ⟨f,hf,hcard⟩ := ih (by omega)
      have hcard' : (pre f {q}).card < Fintype.card α := by change _ < n; omega
      obtain ⟨g,hg,hg'⟩ := grow ht hp he hh hs hb (by rw [hcard]; omega) hcard'
      refine ⟨f ∘ g,(hg.concat hf).mono ?_,?_⟩
      · change budget n + (1 + t * budget n) ≤ 1 + (t+1) * budget n
        rw [Nat.add_mul,one_mul]
        omega
      · rw [pre_comp,hg',hcard,add_assoc]
  obtain ⟨f,hf,hcard⟩ := hbuild _ le_rfl
  have hl : (pre f {q}).card + 1 = Fintype.card α := by change _ = n; omega
  obtain ⟨g,hg,hg'⟩ := grow_last ht hp (he p q hpq) hl
  have hfull : pre (f ∘ g) {q} = univ := by rw [pre_comp]; exact eq_univ_of_card _ hg'
  refine ⟨f ∘ g,q,(hg.concat hf).mono ?_,?_⟩
  · change n + (1 + (n-3)*budget n) ≤ 1 + n + (n-3)*budget n
    omega
  · intro x
    have hx : x ∈ pre (f ∘ g) {q} := by rw [hfull]; exact mem_univ _
    exact mem_singleton.mp (mem_pre.mp hx)

/-- A synchronizing n-state automaton whose permutation letters act transitively
and all of whose letters have rank at least n−1 has a reset word of length
at most 1 + n + (n−3)(n−1 + ⌊n/2⌋), for n ≥ 3. -/
theorem reset_bound_transitive_defect_one (ht : TransOn P) (hp : permLetters P ⊆ A)
    (hr : ∀ a ∈ A, Fintype.card α ≤ rank a + 1)
    (hs : Sync A) (hn : 3 ≤ Fintype.card α) :
    ∃ w : List (α → α), w.length ≤ 1 + Fintype.card α +
        (Fintype.card α - 3) * (Fintype.card α - 1 + Fintype.card α / 2) ∧
      (∀ a ∈ w, a ∈ A) ∧ ∃ z, ∀ x, w.foldl (fun p a => a p) x = z := by
  obtain ⟨f,z,hf,hz⟩ := reset_bound_balanced ht hp le_rfl (defect_exists hs (by omega) hr)
    hs (defect_balanced _ hr _) hn
  obtain ⟨w,hw,ha,he⟩ := hf.to_list
  exact ⟨w,hw,ha,z,fun x => (he x).trans (hz x)⟩

end Orbital
end
