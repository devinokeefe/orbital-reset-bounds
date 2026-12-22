module

public import Accounting

/-!
For any positive integer s ≤ (r-1)/2 save s letters per middle step, paying
at most 2^(2s + ((r-1) mod 2) - 2) once. All powers below are natural numbers.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α σ : Type*} [Fintype α]
variable {P : Set (Equiv.Perm α)} {E : α → α → Prop}
variable {A : Set (α → α)} {H : Finset α} {q : α}

theorem residual_potential (ht : TransOn P) (hh : InStar E H q) (j : ℕ)
    (hn : ¬ (finalWeak P E).Extends (strong P E (Fintype.card α - 1 + j))) :
    (strong P E (Fintype.card α - 1 + j)).potential + j*2 + (H.card-1) ≤
      Fintype.card α := by
  let d := Fintype.card α - 1
  let G := fun i => strong P E (d+i)
  have not_symm (i) (hi : i ≤ j) : ¬ (G i).Symm := by
    intro hs
    have hw : (weak P E d).Extends (G i) := weak_le hs (strong_mono (Nat.le_add_right _ _))
    exact hn fun _ _ h => strong_mono (Nat.add_le_add_left hi d) (hw h)
  suffices hh' : ∀ i, i ≤ j → (G i).potential + i*2 + (H.card-1) ≤ Fintype.card α from
    hh' j le_rfl
  intro i hi
  induction i with
  | zero =>
    have hp := card_pos.mpr hh.1
    have hb : (finalWeak P E).blocks.card * (H.card-1) ≥ 1 * (H.card - 1) :=
      Nat.mul_le_mul_right _ (hh.blocks ht).1
    rw [Nat.one_mul] at hb
    have h := (G 0).mass_sources (finalWeak P E) strong_weak weak_symm
        (extreme_size ht hh.arc le_rfl) (H.card - 1) (fun C hc =>
          (show 2 + (H.card - 1) = H.card + 1 by omega) ▸ star_source ht hh hc)
    omega
  | succ i ih =>
    have h := (G i).drop (G (i+1)) (strong_mono (Nat.le_succ _))
      (strong_fixed (Nat.le_add_right d i)) ht strong_shift (not_symm i (by omega))
    have := ih (by omega)
    omega

theorem square_le_bits {s : ℕ} (hs : 1 ≤ s) (e : ℕ) : s^2 ≤ 2^(2*s+e-2) := by
  have sm : s ≤ 2^(s-1) := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ i h ih =>
      rw [show i+1-1 = i-1+1 by omega,pow_succ]
      omega
  rw [sq]
  apply (Nat.mul_le_mul sm sm).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem split_allowance {x M s : ℕ} (hx : 2*x ≤ M+1) (hs : 1 ≤ s) (e : ℕ) :
    x^2 ≤ M * (x-s) + 2^(2*s+e-2) := by
  have h := square_le_bits hs e
  by_cases le : x ≤ s
  · have := Nat.pow_le_pow_left le 2
    omega
  have mul := Nat.mul_le_mul_right (x-s) (show (x-s)+s+s ≤ M by omega)
  rw [Nat.add_mul,Nat.add_mul] at mul
  have eq : x^2 = ((x-s)+s)*((x-s)+s) := by rw [Nat.sub_add_cancel (by omega),sq]
  rw [Nat.mul_add,Nat.add_mul,Nat.add_mul,Nat.mul_comm (x-s) s] at eq
  rw [sq] at h
  omega

def savingBound (n r s : ℕ) :=
  r+2 + (r-2) * (n + ((r-1)/2-s)) + 2^(2*s + (r-1)%2 - 2)

/-- The early-finish estimate including all possible block-splitting costs. -/
theorem finish_bound {n b h R s : ℕ} (hb : 1 ≤ b) (hh : 1 ≤ h)
    (hbn : b * (h + 1) ≤ n) (hs : 1 ≤ s)
    (hj : R ≤ n-1+((n-h-1)/2-s)) (hr : R ≤ starRadius n b h) :
    1 + (n-h+1) + (n-h-2) * (R+1) + (b-1)^2 ≤ savingBound n (n-h) s := by
  have hsum : b * (h+1) = h + 1 + (b-1) * (h+1) := by
    rw [Nat.add_comm (h+1), ← Nat.succ_mul, show (b-1).succ = b by omega]
  have haux := Nat.mul_le_mul_left (b-1) (show 2 ≤ h+1 by omega)
  unfold starRadius at hr
  have he : R + 1 + ((b-1)-s) ≤ n + ((n-h-1)/2-s) := by omega
  have hlen := Nat.mul_le_mul_left (n-h-2) he
  rw [Nat.mul_add] at hlen
  have hc := split_allowance (x := b-1) (M := n-h-2) (by omega) hs ((n-h-1)%2)
  unfold savingBound
  omega

theorem reset_bound_saving (he : Entering A E) (ht : TransOn P) (hp : permLetters P ⊆ A)
    (hh : InStar E H q) (hs : Sync A) (hb : Balanced A (finalWeak P E))
    {a : α → α} (ha : a ∈ A) {z : α} (hz : H.card + 1 ≤ (pre a {z}).card)
    {s : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ (Fintype.card α - H.card - 1) / 2) :
    ∃ f z, Short A (savingBound (Fintype.card α) (Fintype.card α - H.card) s) f ∧
      ∀ x, f x = z := by
  let n := Fintype.card α
  let b := components P E
  let i := (n-H.card-1)/2-s
  let j := n-1+i
  let R := starRadius n b H.card
  obtain ⟨hb1, hbn⟩ := hh.blocks ht
  have hh1 := card_pos.mpr hh.1
  by_cases h : (finalWeak P E).Extends (strong P E j)
  · have hmin : (finalWeak P E).Extends (strong P E (min j R)) := by
      rcases le_total j R with le | le
      · rwa [min_eq_left le]
      · rw [min_eq_right le]
        exact star_radius ht hh
    obtain ⟨f,w,hf,hr⟩ := reset_bound_at he ht hp hh (.inl hs) hb ha hz hmin
    exact ⟨f,w,hf.mono (finish_bound hb1 hh1 hbn hs1
      (min_le_left j R) (min_le_right j R)),hr⟩
  have hn : ¬ (strong P E j).Symm := fun hs' =>
    h (weak_le hs' (strong_mono (Nat.le_add_right (n-1) i)))
  have hp' := residual_potential ht hh i h
  have count : (strong P E j).cuts.card ≤ 2^(2*s+(n-H.card-1)%2-2) := by
    apply ((strong P E j).cuts_bound hn).trans
    apply Nat.pow_le_pow_right (by decide)
    change (strong P E j).potential + i*2 + (H.card-1) ≤ n at hp'
    change s ≤ (n-H.card-1)/2 at hst
    unfold i at hp'
    omega
  obtain ⟨f,w,hf,hr⟩ := reset_bound_cutoff he ht hp hh hs hb ha hz j
  refine ⟨f,w,hf.mono ?_,hr⟩
  have hj : j+1 = n + ((n-H.card-1)/2 - s) := by
    have := card_le_univ H
    unfold j i n
    omega
  rw [hj, savingBound]
  unfold n at *
  omega

theorem labelled_saving (δ : σ → α → α) (ht : groupTransitive (generators δ))
    (hr : ∀ a : σ, Function.Bijective (δ a) ∨ ∃ d, UniqueMultiple (δ a) d)
    (a : σ) (ha : UniqueMultiple (δ a) q)
    (hs : ∃ v : List σ, ∃ z, ∀ x, run δ v x = z)
    {s : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ (rank (δ a) - 1)/2) :
    ∃ w : List σ, w.length ≤ savingBound (Fintype.card α) (rank (δ a)) s ∧
      ∃ z, ∀ x, run δ w x = z := by
  have hr' : ∀ f ∈ Set.range δ, Function.Bijective f ∨ ∃ d, UniqueMultiple f d := by
    rintro _ ⟨u,rfl⟩
    exact hr u
  have he := kernel_entering (Set.range δ) (Set.range δ) (Set.Subset.refl _)
  have hn : rank (δ a) ≤ Fintype.card α := card_le_univ _
  have eq : (holes (δ a)).card = Fintype.card α - rank (δ a) := card_compl _
  obtain ⟨g,z,hg,hz⟩ := reset_bound_saving he (group_cut ht) (generators_subset δ)
    (ha.star (Set.mem_range_self a)) (labelled_sync δ hs) (kernel_balanced _ hr')
    (Set.mem_range_self a) ha.size.ge hs1 (by rwa [eq,Nat.sub_sub_self hn])
  rw [eq,Nat.sub_sub_self hn] at hg
  obtain ⟨w,hw,hw'⟩ := realize δ hg
  exact ⟨w,hw,z,by rw [hw']; exact hz⟩

end Orbital
end
