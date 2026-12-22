module

public import Kernels

/-!
The uniform formula in terms of the rank of a singular letter. The comparison
with the Černý bound is stated in integers, avoiding a real square root.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α σ : Type*} [Fintype α]
variable {P : Set (Equiv.Perm α)} {E : α → α → Prop}
variable {H : Finset α} {q : α}

theorem InStar.blocks (hh : InStar E H q) (ht : TransOn P) :
    1 ≤ components P E ∧ components P E * (H.card + 1) ≤ Fintype.card α := by
  let W := finalWeak P E
  obtain ⟨m, _, heq, hmc⟩ := weak_equipartition ht hh.arc
  have sub : insert q H ⊆ W.block q := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact W.self_block _
    · have h : W.rel x q :=
        Relation.ReflTransGen.single (Or.inl ⟨x,q,id,hh.2.2 x hx,.empty _,rfl,rfl⟩)
      exact W.mem_block.mpr ⟨weak_symm h,h⟩
  have hc := card_le_card sub
  rw [card_insert_of_notMem hh.2.1,hmc _ (W.block_mem q)] at hc
  exact ⟨card_pos.mpr ⟨_,W.block_mem q⟩, (Nat.mul_le_mul_left _ hc).trans heq.ge⟩

def rankBound (n r : ℕ) := r + 2 + (r-2) * (n + (r-1)/2)

theorem kernelBound_le_rankBound {n b h : ℕ} (hb : 1 ≤ b) (hh : 1 ≤ h)
    (hbn : b * (h + 1) ≤ n) :
    kernelBound n b h ≤ rankBound n (n-h) := by
  have hsum : b * (h+1) = h + 1 + (b-1) * (h+1) := by
    rw [Nat.add_comm (h+1), ← Nat.succ_mul, show (b-1).succ = b by omega]
  have haux := Nat.mul_le_mul_left (b-1) (show 2 ≤ h+1 by omega)
  have he : starRadius n b h + 1 + (b-1) ≤ n + (n-h-1)/2 := by
    unfold starRadius
    omega
  have hsq : (b-1)^2 ≤ (n-h-2) * (b-1) := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hmul := Nat.mul_le_mul_left (n-h-2) he
  rw [Nat.mul_add] at hmul
  unfold kernelBound rankBound
  omega

theorem rankBound_at_defect_one {n : ℕ} (hn : 3 ≤ n) :
    rankBound n (n-1) = bound n := by
  have he : n + (n-1-1)/2 = budget n := by unfold budget; omega
  unfold rankBound bound
  rw [he,show n - 1 - 2 = n - 3 by omega]
  omega

theorem rankBound_mono {n r s : ℕ} (h : r ≤ s) : rankBound n r ≤ rankBound n s := by
  apply Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

theorem rankBound_cerny {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r)
    (h : r * (2*n+r) ≤ 2 * n^2) : rankBound n r ≤ (n-1)^2 := by
  have h0 : (n-1)^2 + (2*n - 1) = n^2 := by
    rw [sq,sq,Nat.sub_mul n 1 (n-1),Nat.one_mul,Nat.mul_sub n n 1,Nat.mul_one]
    have hn' := Nat.mul_le_mul_left n (show 3 ≤ n by omega)
    omega
  by_cases h2 : r = 2
  · rw [h2,rankBound, Nat.sub_self,Nat.zero_mul]
    rw [sq]
    exact Nat.mul_le_mul (show 2 ≤ n-1 by omega) (show 2 ≤ n-1 by omega)
  have h1 : r * (2*n+r) + 4 ≤ 2 * n^2 + r := by
    by_cases h3 : r = 3
    · rw [h3] at h ⊢
      by_cases hn' : 5 ≤ n
      · have hmul := Nat.mul_le_mul_left n hn'
        rw [sq] at h ⊢
        omega
      · have hsmall : n = 3 ∨ n = 4 := by omega
        rcases hsmall with rfl|rfl <;> contradiction
    · omega
  have h2r := Nat.mul_le_mul_left (r-2)
    (show (n+(r-1)/2)*2 + 1 ≤ 2*n + r by omega)
  have hmul := Nat.mul_le_mul_right (2*n+r) hr
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_one,Nat.sub_mul r 2 (2*n+r)] at h2r
  unfold rankBound
  omega

/-- An arbitrary singular symbol a can supply the rank parameter, so one
may in particular take a symbol of minimum rank. -/
theorem labelled_rank_bound (δ : σ → α → α) (ht : groupTransitive (generators δ))
    (hr : ∀ a : σ, Function.Bijective (δ a) ∨ ∃ d, UniqueMultiple (δ a) d)
    (a : σ) (ha : UniqueMultiple (δ a) q)
    (hs : ∃ v : List σ, ∃ z, ∀ x, run δ v x = z) :
    ∃ w : List σ, w.length ≤ rankBound (Fintype.card α) (rank (δ a)) ∧
      ∃ z, ∀ x, run δ w x = z := by
  obtain ⟨w,hw,he⟩ := labelled_kernel_bound δ ht hr a ha hs
  obtain ⟨hb,hbn⟩ := (ha.star (Set.mem_range_self a)).blocks (group_cut ht)
  have h := kernelBound_le_rankBound hb (card_pos.mpr ha.omits) hbn
  have hn : rank (δ a) ≤ Fintype.card α := card_le_univ _
  have eq : (holes (δ a)).card = Fintype.card α - rank (δ a) := card_compl _
  rw [eq, Nat.sub_sub_self hn] at h
  exact ⟨w,hw.trans h,he⟩

theorem labelled_cerny (δ : σ → α → α) (ht : groupTransitive (generators δ))
    (hr : ∀ a : σ, Function.Bijective (δ a) ∨ ∃ d, UniqueMultiple (δ a) d)
    (a : σ) (ha : UniqueMultiple (δ a) q)
    (hs : ∃ v : List σ, ∃ z, ∀ x, run δ v x = z) (hn : 3 ≤ Fintype.card α)
    (hrk : 2 ≤ rank (δ a)) (h : rank (δ a) * (2*Fintype.card α + rank (δ a))
      ≤ 2 * (Fintype.card α)^2) :
    ∃ w : List σ, w.length ≤ (Fintype.card α - 1)^2 ∧
      ∃ z, ∀ x, run δ w x = z := by
  obtain ⟨w,hw,he⟩ := labelled_rank_bound δ ht hr a ha hs
  exact ⟨w,hw.trans (rankBound_cerny hn hrk h),he⟩

end Orbital
end
