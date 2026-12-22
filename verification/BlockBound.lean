module

public import CernyPartial

/-!
The block-sensitive form of the reset bound.  If there are b final weak
components, at most b - 1 of the middle stages can require a preliminary
split.  No hypothesis on the ranks of the other letters is needed beyond
balance on unions of components.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α : Type*} [Fintype α]
variable {P : Set (Equiv.Perm α)} {E : α → α → Prop}
variable {A : Set (α → α)}

def finalWeak (P : Set (Equiv.Perm α)) (E : α → α → Prop) : Reach α :=
  weak P E (Fintype.card α - 1)

/-- Every permutation word carries weak paths to weak paths in the final graph. -/
theorem finalWeak_shift {j : ℕ} {f : α → α} (hf : Short (permLetters P) j f)
    {x y : α} (h : (finalWeak P E).rel x y) :
    (finalWeak P E).rel (f x) (f y) := by
  induction hf with
  | empty => exact h
  | step _ ha ih =>
    obtain ⟨a, ha, rfl⟩ := ha
    exact weak_stable le_rfl _ (weak_shift a ha ih)

/-- All weak components at stabilization have the same size. -/
theorem finalWeak_card (ht : TransOn P) (E : α → α → Prop) (x y : α) :
    ((finalWeak P E).block x).card = ((finalWeak P E).block y).card := by
  let W := finalWeak P E
  have aux (p q : α) : (W.block p).card ≤ (W.block q).card := by
    obtain ⟨f, hf, rfl⟩ := reach_all ht p q
    apply card_le_card_of_injOn f _ hf.bij.1.injOn
    intro v hv
    obtain ⟨h₁, h₂⟩ := W.mem_block.mp hv
    exact W.mem_block.mpr ⟨finalWeak_shift hf h₁, finalWeak_shift hf h₂⟩
  exact le_antisymm (aux x y) (aux y x)

/-- A union of equal-sized blocks has cardinality a multiple of their size. -/
theorem Reach.dvd_initial (W : Reach α) {m : ℕ}
    (hm : ∀ C ∈ W.blocks, C.card = m) {S : Finset α} (hS : W.Initial S) :
    m ∣ S.card := by
  let B := W.blocks.filter (· ⊆ S)
  have heq : B.biUnion id = S := by
    ext x
    constructor
    · intro h
      obtain ⟨C, hC, hx⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hC).2 hx
    · intro hx
      have sub : W.block x ⊆ S := fun y hy => hS hx (W.mem_block.mp hy).2
      exact mem_biUnion.mpr ⟨W.block x, mem_filter.mpr ⟨W.block_mem x, sub⟩, W.self_block x⟩
  have hd : (B : Set (Finset α)).PairwiseDisjoint id := by
    intro C hc D hd hne
    exact disjoint_left.2 fun {_} hx hy =>
      hne (W.unique (mem_filter.mp hc).1 (mem_filter.mp hd).1 hx hy)
  have hcard : S.card = B.card * m := by
    calc
      S.card = (B.biUnion id).card := by rw [heq]
      _ = ∑ C ∈ B, C.card := card_biUnion hd
      _ = ∑ _C ∈ B, m := sum_congr rfl fun C hC => hm C (mem_filter.mp hC).1
      _ = _ := by simp
  exact ⟨B.card, hcard.trans (Nat.mul_comm _ _)⟩

/-- A nonempty family of proper arcs gives b blocks of size m ≥ 2. -/
theorem weak_equipartition (ht : TransOn P) (hE : ∃ p q, E p q ∧ p ≠ q) :
    ∃ m : ℕ, 2 ≤ m ∧ Fintype.card α = components P E * m ∧
      ∀ C ∈ (finalWeak P E).blocks, C.card = m := by
  obtain ⟨p, q, hpq, hne⟩ := hE
  let W := finalWeak P E
  let m := (W.block p).card
  have hm (C) (hC : C ∈ W.blocks) : C.card = m := by
    obtain ⟨x, rfl⟩ := W.mem_blocks.mp hC
    exact finalWeak_card ht E x p
  have harc : edge P E (Fintype.card α - 1) p q :=
    ⟨p, q, id, hpq, .empty _, rfl, rfl⟩
  have hw : W.rel p q := Relation.ReflTransGen.single (Or.inl harc)
  refine ⟨m, one_lt_card.mpr ⟨p, W.self_block p, q, W.mem_block.mpr ⟨hw, weak_symm hw⟩,
    hne⟩, ?_, hm⟩
  calc
    Fintype.card α = ∑ C ∈ W.blocks, C.card := W.sum_card.symm
    _ = ∑ _C ∈ W.blocks, m := sum_congr rfl hm
    _ = W.blocks.card * m := by simp
    _ = _ := rfl

/-- The refined numerical bound, with R the directed growth bound. -/
def componentBound (n b : ℕ) :=
  1 + n + (n - 3) * (n + n / 2 - b) + (b - 1)^2

/-- Grow at cost R + 1 and pay a surcharge only on crossing a multiple of m. -/
theorem grow_counted (ht : TransOn P) (hp : permLetters P ⊆ A)
    (he : E ≤ defects A) (hE : ∃ p q, E p q ∧ p ≠ q)
    (hs : Sync A) (hb : Balanced A (finalWeak P E))
    {m : ℕ} (hm : ∀ C ∈ (finalWeak P E).blocks, C.card = m)
    {S : Finset α} (hS : 0 < S.card) (hS' : S.card < Fintype.card α) :
    ∃ i f, Short A i f ∧ (pre f S).card = S.card + 1 ∧
      (S.card - 1) / m * (components P E - 1) + i ≤
        S.card / m * (components P E - 1) + (radius P E + 1) := by
  by_cases hu : (finalWeak P E).Initial S
  · have hd := (finalWeak P E).dvd_initial hm hu
    have le : (S.card - 1) / m < S.card / m := by
      apply Nat.lt_of_mul_lt_mul_right (a := m)
      rw [Nat.div_mul_cancel hd]
      have := Nat.div_mul_le_self (S.card - 1) m
      omega
    have hc := Nat.mul_le_mul_right (components P E - 1) (Nat.succ_le_of_lt le)
    rw [Nat.succ_mul] at hc
    obtain ⟨v, hv, hnv, hev⟩ := equal_size_split hb
      (short_split (W := finalWeak P E) weak_symm hb hs hS hS')
    obtain ⟨f, hf, hcard⟩ := grow_split ht hp he hE hnv
    refine ⟨radius P E + 1 + (components P E - 1), v ∘ f, hf.concat hv, ?_, by omega⟩
    rw [pre_comp, hcard, hev]
  · obtain ⟨f, hf, hcard⟩ := grow_split ht hp he hE hu
    refine ⟨_, f, hf, hcard, Nat.add_le_add_right ?_ _⟩
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.sub_le _ _))

/-- Block-sensitive estimate for a balanced alphabet. -/
theorem reset_bound_blocks (ht : TransOn P) (hp : permLetters P ⊆ A)
    (he : E ≤ defects A) (hE : ∃ p q, E p q ∧ p ≠ q)
    (hs : Sync A) (hb : Balanced A (finalWeak P E)) (hn : 3 ≤ Fintype.card α) :
    ∃ f z, Short A (componentBound (Fintype.card α) (components P E)) f ∧
      ∀ x, f x = z := by
  let n := Fintype.card α
  let b := components P E
  let R := radius P E
  obtain ⟨m, hm, heq, hmc⟩ := weak_equipartition ht hE
  have hn' : 3 ≤ n := hn
  have hnm : n = b * m := heq
  have hb2 : 2 * b ≤ n := by
    rw [hnm, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left b hm
  have hr : R + 1 = n + n / 2 - b := by
    change (n - 1 + (n / 2 - b)) + 1 = n + n / 2 - b
    omega
  obtain ⟨p, q, hpq, _⟩ := id hE
  obtain ⟨a, ha, hsig⟩ := he p q hpq
  have build (j : ℕ) (hj : j ≤ n - 3) :
      ∃ f, Short A (1 + j * (R+1) + (j+1) / m * (b-1)) f ∧
        (pre f {q}).card = j + 2 := by
    induction j with
    | zero =>
      refine ⟨a, (Short.letter ha).mono (by simp), ?_⟩
      have hh := hsig.2 {q}
      simp [hsig.1] at hh
      exact hh
    | succ j ih =>
      obtain ⟨f, hf, hc⟩ := ih (by omega)
      have hsmall : (pre f {q}).card < Fintype.card α := by
        change (pre f {q}).card < n
        omega
      obtain ⟨i, g, hg, hgc, hcost⟩ := grow_counted ht hp he hE hs hb hmc
        (S := pre f {q}) (by omega) hsmall
      refine ⟨f ∘ g, (hg.concat hf).mono ?_, ?_⟩
      · change ((pre f {q}).card - 1) / m * (b-1) + i ≤
          (pre f {q}).card / m * (b-1) + (R+1) at hcost
        rw [hc, show j + 2 - 1 = j + 1 by omega] at hcost
        rw [Nat.succ_mul, show j.succ + 1 = j + 2 by omega]
        omega
      · rw [pre_comp, hgc, hc]
  obtain ⟨f, hf, hc⟩ := build (n-3) le_rfl
  have hlast : (pre f {q}).card + 1 = Fintype.card α := by
    change (pre f {q}).card + 1 = n
    omega
  obtain ⟨g, hg, hgc⟩ := grow_last ht hp (he p q hpq) hlast
  have le : (n - 3 + 1) / m < b :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by omega)
  have hc' := Nat.mul_le_mul_right (b-1) (show (n - 3 + 1) / m ≤ b - 1 by omega)
  have hall : pre (f ∘ g) {q} = univ := by
    rw [pre_comp]
    exact eq_univ_of_card _ hgc
  refine ⟨f ∘ g, q, (hg.concat hf).mono ?_, ?_⟩
  · change n + (1 + (n - 3) * (R+1) + (n - 3 + 1) / m * (b-1)) ≤ componentBound n b
    rw [hr, componentBound, sq]
    omega
  · intro x
    have hh : x ∈ pre (f ∘ g) {q} := by rw [hall]; exact mem_univ _
    exact mem_singleton.mp (mem_pre.mp hh)

/-- The refined estimate never exceeds the stated uniform one. -/
theorem componentBound_le {n b : ℕ} (hn : 3 ≤ n) (hb : 1 ≤ b) (hbn : 2*b ≤ n) :
    componentBound n b ≤ bound n := by
  have hx : budget n = (n+n/2-b)+(b-1) := by unfold budget; omega
  have hy : (b - 1) * (b - 1) ≤ (n - 3) * (b - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [componentBound, bound, hx, Nat.mul_add, sq]
  omega

end Orbital
end
