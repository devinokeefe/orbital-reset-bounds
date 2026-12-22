module

public import Extrema

/-!
The membership-test partition refines in the opposite direction to the
components. A strict refinement produces a small class, then short point
routes propagate this upper bound to every class.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α σ : Type*} [Fintype α]
variable {P : Set (Equiv.Perm α)} {E : α → α → Prop}
variable {A : Set (α → α)} {H S : Finset α} {q : α} {d i j : ℕ}

theorem PointDiameter.agree_card (hd : PointDiameter P d) (hp : permLetters P ⊆ A)
    (S : Finset α) (i : ℕ) (x y : α) :
    ((agree A S (i+d)).block x).card ≤ ((agree A S i).block y).card := by
  obtain ⟨f,hf,rfl⟩ := hd x y
  apply card_le_card_of_injOn f _ hf.bij.1.injOn
  intro z hz
  have he := ((agree A S (i+d)).mem_block.mp hz).1
  have h : (agree A S i).rel (f x) (f z) := by
    intro g hg
    exact he (g ∘ f) (by rw [Nat.add_comm]; exact (hf.alphabet hp).concat hg)
  exact (agree A S i).mem_block.mpr ⟨h,agree_symm h⟩

theorem PointDiameter.small_class (hd : PointDiameter P d) (hp : permLetters P ⊆ A)
    (h : ¬ (agree A S i).Extends (agree A S (i+1))) (x : α) :
    ∃ y, ((agree A S (i+1+d)).block x).card * 2 ≤ ((agree A S i).block y).card := by
  unfold Reach.Extends at h
  push Not at h
  obtain ⟨y,z,h1,h2⟩ := h
  have ho : ¬ (agree A S (i+1)).twoWay.rel y z := fun e => h2 e.1
  have hn : (agree A S i).twoWay.rel y z := ⟨h1,agree_symm h1⟩
  have hs := Reach.two_blocks _ _ (agree_mono (Nat.le_succ i)) ho hn
  rw [Nat.succ_eq_add_one] at hs
  have := hd.agree_card hp S (i+1) x y
  have := hd.agree_card hp S (i+1) x z
  exact ⟨y,by omega⟩

/-- After p steps of strict refinement, allow d letters to propagate the
smallest class, then t rounds. This split bound is useful for large b. -/
theorem PointDiameter.split (hd : PointDiameter P d) (hp : permLetters P ⊆ A)
    {W : Reach α} (hw : W.Symm) (hb : Balanced A W) (hs : Sync A)
    {m : ℕ} (hm : ∀ C ∈ W.blocks, C.card = m)
    (hS : 0 < S.card) (hS' : S.card < Fintype.card α)
    (p t : ℕ) (ht : Fintype.card α < (p+2) * (m * 2^t)) :
    ∃ f, Short A (p+d+t*(d+1)) f ∧ ¬ W.Initial (pre f S) := by
  let L := p+d+t*(d+1)
  let V := fun i => agree A S i
  by_contra! hn
  have he : W.Extends (V L) := by
    intro x y h f hf
    have hh := hn f hf
    exact ⟨fun h' => mem_pre.mp (hh (mem_pre.mpr h') (hw h)),
      fun h' => mem_pre.mp (hh (mem_pre.mpr h') h)⟩
  obtain ⟨k,f,hf,hnf⟩ := eventually_split hb hs hS hS'
  have strict (i) (hi : i ≤ L) : ¬ (V i).Extends (V (i+1)) := by
    intro hstop
    apply hnf
    intro x y hy hxy
    have hxy' := agree_mono hi (he hxy)
    exact mem_pre.mpr ((agree_stop hstop k hxy' _ hf).mpr (mem_pre.mp hy))
  have count (i) (hi : i ≤ L) : i + 2 ≤ (V i).blocks.card := by
    induction i with
    | zero => exact agree_two A hS hS'
    | succ i ih =>
      have lt : (V i).blocks.card < (V (i+1)).blocks.card := by
        by_contra! h
        exact strict i (by omega) ((V (i+1)).extends_back _
          (agree_mono (Nat.le_succ i)) h agree_symm)
      have := ih (by omega)
      omega
  have back (j) (hj : j ≤ t) (x y) :
      ((V (p+d+j*(d+1))).block x).card * 2^j ≤ ((V p).block y).card := by
    induction j generalizing x with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero, pow_zero,Nat.mul_one]
      exact hd.agree_card hp S p x y
    | succ j ih =>
      have hj' : j*(d+1) ≤ t*(d+1) := Nat.mul_le_mul_right _ (by omega)
      have hl : p+d+j*(d+1) ≤ L := by unfold L; omega
      obtain ⟨z,hz⟩ := hd.small_class hp (strict _ hl) x
      have hh := Nat.mul_le_mul_right (2^j) hz
      have h := ih (by omega) z
      have e : p+d+(j+1)*(d+1) = p+d+j*(d+1)+1+d := by rw [Nat.succ_mul]; omega
      rw [e,pow_succ,Nat.mul_comm (2^j) 2, ← Nat.mul_assoc]
      exact hh.trans h
  obtain ⟨x,hx⟩ := card_pos.mp hS
  have lo : m ≤ ((V L).block x).card := by
    rw [← hm _ (W.block_mem x)]
    apply card_le_card
    intro y hy
    obtain ⟨h1,h2⟩ := W.mem_block.mp hy
    exact (V L).mem_block.mpr ⟨he h1,he h2⟩
  have hsize := (V p).size_count (k := m * 2^t)
    (fun y => (Nat.mul_le_mul_right _ lo).trans (back t le_rfl x y))
  have := (Nat.mul_le_mul_right (m * 2^t) (count p (by unfold L; omega))).trans hsize
  omega

/-- Find a dyadic interval containing a block size without introducing real logarithms. -/
theorem dyadic_block {m v : ℕ} (hm : 2 ≤ m) (hv : m < 2^(v+1)) :
    ∃ t, t < v ∧ 2^(t+1) ≤ m ∧ m < 2^(t+2) := by
  induction v with
  | zero => simp at hv; omega
  | succ v ih =>
    by_cases h : m < 2^(v+1)
    · obtain ⟨t,ht,hl,hr⟩ := ih h
      exact ⟨t,by omega,hl,hr⟩
    · exact ⟨v,Nat.lt_succ_self _,by omega,hv⟩

def routeBudget (d v : ℕ) := 4*d + 1 + v*(d+1)

/-- The same bound on a single extension works with many or few weak blocks. -/
theorem PointDiameter.grow (hd : PointDiameter P d)
    (he : Entering A E) (hp : permLetters P ⊆ A)
    (hE : ∃ p q, E p q ∧ p ≠ q) (hs : Sync A) (hb : Balanced A (finalWeak P E))
    (hS : 0 < S.card) (hS' : S.card < Fintype.card α)
    {v : ℕ} (hv : Fintype.card α < d * 2^(v+1)) :
    ∃ f, Short A (routeBudget d v) f ∧ S.card < (pre f S).card := by
  let W := finalWeak P E
  let n := Fintype.card α
  let b := components P E
  obtain ⟨m,hm,hnm,hmc⟩ := weak_equipartition hd.cut hE
  have hn : n = b*m := hnm
  have apply_bound (R L : ℕ) (hR : W.Extends (strong P E R))
      (hsplit : ∃ f, Short A L f ∧ ¬ W.Initial (pre f S))
      (hbudget : R+1+L ≤ routeBudget d v) :
      ∃ f, Short A (routeBudget d v) f ∧ S.card < (pre f S).card := by
    obtain ⟨f,hf,hf',heq⟩ := equal_size_split hb hsplit
    obtain ⟨g,hg,hgr⟩ := he.split hp hR hf'
    refine ⟨f ∘ g,(hg.concat hf).mono hbudget,?_⟩
    rw [pre_comp]
    rwa [heq] at hgr
  change n < d * 2^(v+1) at hv
  by_cases hb' : b ≤ d
  · have hsplit : ∃ f, Short A (b-1) f ∧ ¬ W.Initial (pre f S) :=
      short_split (W := W) weak_symm hb hs hS hS'
    cases v with
    | zero =>
      have hi : (strong P E d).blocks.card ≤ n + b :=
        le_trans (show (strong P E d).blocks.card ≤ n by
          unfold n
          rw [← card_univ]
          exact card_image_le) (Nat.le_add_right _ _)
      refine apply_bound _ _ (hd.finish le_rfl hi) hsplit ?_
      unfold routeBudget
      rw [pow_one] at hv
      omega
    | succ t =>
      refine apply_bound _ _ (hd.radius_rounds hE t) hsplit ?_
      have hk : 0 < 2 ^ (t+1) := Nat.pow_pos (by decide)
      have hq : n / 2^(t+1) < d*2 := by
        apply (Nat.div_lt_iff_lt_mul hk).mpr
        rwa [pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2, ← Nat.mul_assoc] at hv
      change roundTime d t + (n / 2^(t+1) - b) + 1 + (b-1) ≤ routeBudget d (t+1)
      rw [roundTime,routeBudget,Nat.succ_mul t (d+1)]
      have hn' : 1 ≤ b := (card_pos.mpr ⟨_,(finalWeak P E).block_mem (card_pos.mp hS).choose⟩)
      have hq' := Nat.sub_le (n / 2^(t+1)) b
      omega
  · have hlo := Nat.mul_le_mul_right m (show d ≤ b by omega)
    have hmlt : m < 2^(v+1) :=
      Nat.lt_of_mul_lt_mul_left (show d*m < d*2^(v+1) by omega)
    obtain ⟨t,ht,hlo',hhi⟩ := dyadic_block hm hmlt
    have hr := hd.radius_small_blocks hE t (fun C hc => (hmc _ hc).trans_lt hhi)
    have hsplit : n < (d+2)*(m*2^(v-t)) := by
      have hblt : b < d * 2^(v-t) := by
        apply Nat.lt_of_mul_lt_mul_right (a := 2^(t+1))
        rw [Nat.mul_assoc,← pow_add, show v-t+(t+1) = v+1 by omega]
        exact ((Nat.mul_le_mul_left b hlo').trans hn.ge).trans_lt hv
      have hblt' := Nat.lt_of_lt_of_le hblt (Nat.mul_le_mul_right (2^(v-t))
          (Nat.le_add_right d 2))
      rw [hn,Nat.mul_comm m, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hblt' (by omega)
    refine apply_bound _ _ hr
      (hd.split hp (W := W) weak_symm hb hs hmc hS hS' d (v-t) hsplit) ?_
    have e : t*(d+1)+(v-t)*(d+1) = v*(d+1) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    unfold roundTime routeBudget
    omega

/-- Finite form of the point-diameter estimate. Take v=floor(log₂(n/d)). -/
theorem reset_bound_fast (he : Entering A E) (hd : PointDiameter P d)
    (hp : permLetters P ⊆ A) (hh : InStar E H q) (hs : Sync A)
    (hb : Balanced A (finalWeak P E))
    {a : α → α} (ha : a ∈ A) {z : α} (hz : H.card + 1 ≤ (pre a {z}).card)
    {v : ℕ} (hv : Fintype.card α < d * 2^(v+1)) :
    ∃ f z, Short A (1+(Fintype.card α-H.card+1) +
        (Fintype.card α-H.card-2)*routeBudget d v) f ∧ ∀ x, f x = z := by
  apply reset_bound_account he hd.cut hp hh ha hz (routeBudget d v) 0 (fun _ => 0)
     (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
  intro S hS hS'
  obtain ⟨f,hf,hg⟩ := hd.grow he hp hh.arc hs hb hS hS' hv
  exact ⟨_,f,hf,hg,le_rfl⟩

theorem labelled_fast (δ : σ → α → α) (hd : PointRouting δ d)
    (hr : ∀ a : σ, Function.Bijective (δ a) ∨ ∃ u, UniqueMultiple (δ a) u)
    (a : σ) (ha : UniqueMultiple (δ a) q)
    (hs : ∃ w : List σ, ∃ z, ∀ x, run δ w x = z)
    {v : ℕ} (hv : Fintype.card α < d * 2^(v+1)) :
    ∃ w : List σ, w.length ≤ rank (δ a) + 2 + (rank (δ a)-2) * routeBudget d v ∧
       ∃ z, ∀ x, run δ w x = z := by
  have hr' : ∀ f ∈ Set.range δ, Function.Bijective f ∨ ∃ u, UniqueMultiple f u := by
    rintro _ ⟨a,rfl⟩
    exact hr a
  have he := kernel_entering (Set.range δ) (Set.range δ) (Set.Subset.refl _)
  have hn : rank (δ a) ≤ Fintype.card α := card_le_univ _
  have eq : (holes (δ a)).card = Fintype.card α - rank (δ a) := card_compl _
  obtain ⟨g,z,hg,hz⟩ := reset_bound_fast he hd.diameter (generators_subset δ)
    (ha.star (Set.mem_range_self a)) (labelled_sync δ hs) (kernel_balanced _ hr')
    (Set.mem_range_self a) ha.size.ge hv
  rw [eq,Nat.sub_sub_self hn] at hg
  obtain ⟨w,hw,hw'⟩ := realize δ hg
  exact ⟨w,by omega,z,by rw [hw']; exact hz⟩

end Orbital
end
