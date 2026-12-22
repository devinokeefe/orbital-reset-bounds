module

public import Star

/-!
Preimage extension for selected directed arcs. The letter giving a strict
increase can depend on the target subset. Strict increases need not be unit
increases. The counting argument debits only the starting sizes visited.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α : Type*} [Fintype α]
variable {P : Set (Equiv.Perm α)} {E : α → α → Prop}
variable {A : Set (α → α)} {H S : Finset α} {q : α} {f : α → α}

/-- Every set entered by a seed arc can be enlarged by one letter. -/
def Entering (A : Set (α → α)) (E : α → α → Prop) :=
  ∀ p q, E p q → ∀ S : Finset α, p ∉ S → q ∈ S →
    ∃ a ∈ A, S.card < (pre a S).card

theorem Entering.shift (he : Entering A E) (hp : permLetters P ⊆ A)
    {i : ℕ} {x y : α} (e : edge P E i x y) (hx : x ∉ S) (hy : y ∈ S) :
    ∃ f, Short A (i+1) f ∧ S.card < (pre f S).card := by
  obtain ⟨p,q,g,h,hg,rfl,rfl⟩ := e
  obtain ⟨a,ha,hs⟩ := he p q h (pre g S) (fun h => hx (mem_pre.mp h)) (mem_pre.mpr hy)
  refine ⟨g ∘ a,?_,?_⟩
  · rw [Nat.add_comm]
    exact (Short.letter ha).concat (hg.alphabet hp)
  · rw [pre_comp]
    rwa [bij_pre_card hg.bij] at hs

theorem Entering.cut (he : Entering A E) (hp : permLetters P ⊆ A)
    {i : ℕ} (hn : ¬ (strong P E i).Initial S) :
    ∃ f, Short A (i+1) f ∧ S.card < (pre f S).card := by
  by_contra hn'
  apply hn
  apply initial_close
  intro x y hy hxy
  by_contra hx
  exact hn' (he.shift hp hxy hx hy)

theorem Entering.split (he : Entering A E) (hp : permLetters P ⊆ A)
    {R : ℕ} (hR : (finalWeak P E).Extends (strong P E R))
    (hn : ¬ (finalWeak P E).Initial S) :
    ∃ f, Short A (R+1) f ∧ S.card < (pre f S).card :=
  he.cut hp fun hg => hn (fun _ _ h h' => hg h (hR h'))

theorem Entering.last (he : Entering A E) (ht : TransOn P) (hp : permLetters P ⊆ A)
    (hh : InStar E H q) (hS : S.card+1 = Fintype.card α) :
    ∃ f, Short A (Fintype.card α - H.card + 1) f ∧ pre f S = univ := by
  have hnot : ¬ (univ : Finset α) ⊆ S := by
    intro hs
    have := card_le_card hs
    rw [card_univ] at this
    omega
  obtain ⟨x,-,hx⟩ := not_subset.mp hnot
  obtain ⟨p,hs,g,hg,rfl⟩ := reach_set ht hh.1 x
  have eq : insert (g p) S = univ := eq_univ_of_card _ ((card_insert_of_notMem hx).trans hS)
  have hn : g q ≠ g p := fun e => hh.2.1 (hg.bij.1 e ▸ hs)
  have hq : g q ∈ S :=
    (mem_insert.mp (show g q ∈ insert (g p) S by rw [eq]; exact mem_univ _)).resolve_left hn
  have hed : edge P E (Fintype.card α - H.card) (g p) (g q) :=
    ⟨p,q,g,hh.2.2 _ hs,hg,rfl,rfl⟩
  obtain ⟨f,hf,he⟩ := he.shift hp hed hx hq
  have := card_le_univ (pre f S)
  exact ⟨f,hf,eq_univ_of_card _ (by omega)⟩

/-- Checking balance on the blocks themselves suffices. -/
theorem balanced_of_blocks {W : Reach α}
    (h : ∀ a ∈ A, ∀ C ∈ W.blocks, (pre a C).card = C.card) :
    Balanced A W := by
  intro a ha U hU
  let B := W.blocks.filter (· ⊆ U)
  have he (f : α → α) : (pre f U).card = ∑ C ∈ B, (pre f C).card := by
    have hu : B.biUnion (pre f) = pre f U := by
      ext x
      rw [mem_biUnion, mem_pre]
      constructor
      · rintro ⟨C,hC,hx⟩
        exact (mem_filter.mp hC).2 (mem_pre.mp hx)
      · intro hx
        have sub : W.block (f x) ⊆ U := fun _ hy => hU hx (W.mem_block.mp hy).2
        exact ⟨_,mem_filter.mpr ⟨W.block_mem _,sub⟩,mem_pre.mpr (W.self_block _)⟩
    rw [← hu]
    apply card_biUnion
    intro C hc D hd hne
    exact disjoint_left.2 fun _ hx hy => hne
        (W.unique (mem_filter.mp hc).1 (mem_filter.mp hd).1 (mem_pre.mp hx) (mem_pre.mp hy))
  calc
    _ = _ := he a
    _ = ∑ C ∈ B, (pre id C).card := sum_congr rfl fun C hC => by
      rw [pre_id]
      exact h _ ha _ (mem_filter.mp hC).1
    _ = U.card := by rw [← he id,pre_id]

/-- Every starting size incurs at most its own increment in a monotone account. -/
theorem reset_bound_account (he : Entering A E) (ht : TransOn P) (hp : permLetters P ⊆ A)
    (hh : InStar E H q) {a : α → α} (ha : a ∈ A) {z : α}
    (hz : H.card + 1 ≤ (pre a {z}).card)
    (cost limit : ℕ) (u : ℕ → ℕ) (hm : Monotone u)
    (hu : ∀ k, k ≤ Fintype.card α → u k ≤ limit)
    (growth : ∀ S : Finset α, 0 < S.card → S.card < Fintype.card α →
      ∃ i f, Short A i f ∧ S.card < (pre f S).card ∧
        u S.card + i ≤ u (S.card+1) + cost) :
    ∃ f z, Short A (1 + (Fintype.card α - H.card + 1) +
        (Fintype.card α - H.card - 2) * cost + limit) f ∧ ∀ x, f x = z := by
  let n := Fintype.card α
  let L := n - H.card + 1
  have cover (t : ℕ) (S : Finset α) (hS : 0 < S.card) (htime : n - S.card ≤ t) :
      ∃ i f, Short A i f ∧ pre f S = univ ∧
        u S.card + i ≤ L + (n - S.card - 1) * cost + limit := by
    have hmax : S.card ≤ n := card_le_univ S
    have hcap := hu _ hmax
    induction t generalizing S with
    | zero =>
      refine ⟨0,id,.empty _,?_,by omega⟩
      have hfull : S = univ := eq_univ_of_card _ (show S.card = n by omega)
      rw [pre_id, hfull]
    | succ t ih =>
      by_cases hfull : n ≤ S.card
      · exact ih S hS (by omega) hmax hcap
      by_cases hlast : S.card + 1 = n
      · obtain ⟨f,hf,hall⟩ := he.last ht hp hh hlast
        exact ⟨L,f,hf,hall,by omega⟩
      obtain ⟨i,f,hf,hgrowth,hcost⟩ := growth S hS (show S.card < n by omega)
      obtain ⟨j,g,hg,hall,hrest⟩ := ih (pre f S) (by omega) (by omega)
        (card_le_univ _) (hu _ (card_le_univ _))
      refine ⟨j+i,f ∘ g,hg.concat hf,by rw [pre_comp,hall],?_⟩
      have hnext := hm (show S.card+1 ≤ (pre f S).card by omega)
      have hrem := Nat.mul_le_mul_right cost
        (show (n - (pre f S).card - 1) + 1 ≤ n - S.card - 1 by omega)
      rw [Nat.succ_mul] at hrem
      omega
  obtain ⟨j,g,hg,hall,hlen⟩ := cover n (pre a {z}) (by omega) (by omega)
  refine ⟨a ∘ g,z,(hg.concat (Short.letter ha)).mono ?_,?_⟩
  · change j + 1 ≤ 1 + L + (n - H.card - 2) * cost + limit
    have := Nat.mul_le_mul_right cost (show n - (pre a {z}).card - 1 ≤ n - H.card - 2 by omega)
    omega
  · intro x
    have h : x ∈ pre (a ∘ g) {z} := by rw [pre_comp,hall]; exact mem_univ x
    exact mem_singleton.mp (mem_pre.mp h)

/-- The extra cost is charged only at an attained multiple of m. -/
theorem Entering.counted (he : Entering A E) (hp : permLetters P ⊆ A)
    {R : ℕ} (hR : (finalWeak P E).Extends (strong P E R))
    (hs : Sync A ∨ components P E = 1) (hb : Balanced A (finalWeak P E))
    {m : ℕ} (hn : Fintype.card α = components P E * m)
    (hm : ∀ C ∈ (finalWeak P E).blocks, C.card = m)
    (hS : 0 < S.card) (hS' : S.card < Fintype.card α) :
    ∃ i f, Short A i f ∧ S.card < (pre f S).card ∧
      (S.card - 1) / m * (components P E - 1) + i ≤
        S.card / m * (components P E - 1) + (R+1) := by
  by_cases hu : (finalWeak P E).Initial S
  · have hd := (finalWeak P E).dvd_initial hm hu
    have sync : Sync A := hs.resolve_right fun heq => by
      have := Nat.le_of_dvd hS hd
      rw [heq, Nat.one_mul] at hn
      omega
    have le : (S.card - 1) / m < S.card / m := by
      apply Nat.lt_of_mul_lt_mul_right (a := m)
      rw [Nat.div_mul_cancel hd]
      have := Nat.div_mul_le_self (S.card - 1) m
      omega
    have hc := Nat.mul_le_mul_right (components P E - 1) (Nat.succ_le_of_lt le)
    rw [Nat.succ_mul] at hc
    obtain ⟨v, hv, hnv, hev⟩ := equal_size_split hb
      (short_split (W := finalWeak P E) weak_symm hb sync hS hS')
    obtain ⟨f, hf, hcard⟩ := he.split hp hR hnv
    refine ⟨R + 1 + (components P E - 1), v ∘ f, hf.concat hv, ?_, by omega⟩
    rw [pre_comp]
    rwa [hev] at hcard
  · obtain ⟨f, hf, hcard⟩ := he.split hp hR hu
    refine ⟨_, f, hf, hcard, Nat.add_le_add_right ?_ _⟩
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.sub_le _ _))

/-- The block formula at any valid radius, including the least one. -/
theorem reset_bound_at (he : Entering A E) (ht : TransOn P) (hp : permLetters P ⊆ A)
    (hh : InStar E H q) (hs : Sync A ∨ components P E = 1) (hb : Balanced A (finalWeak P E))
    {a : α → α} (ha : a ∈ A) {z : α} (hz : H.card + 1 ≤ (pre a {z}).card)
    {R : ℕ} (hR : (finalWeak P E).Extends (strong P E R)) :
    ∃ f z, Short A (1 + (Fintype.card α - H.card + 1) +
        (Fintype.card α - H.card - 2) * (R+1) + (components P E-1)^2) f ∧
      ∀ x, f x = z := by
  obtain ⟨m, hm, heq, hmc⟩ := weak_equipartition ht hh.arc
  let b := components P E
  let u := fun k : ℕ => (k-1)/m * (b-1)
  apply reset_bound_account he ht hp hh ha hz (R+1) ((b-1)^2) u
  · exact fun _ _ h => Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.sub_le_sub_right h _))
  · intro k hk
    have hd : (k-1)/m < b := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by
      have hh := hh.arc
      obtain ⟨p,q,-,-⟩ := hh
      have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨p⟩
      unfold b
      omega)
    rw [sq]
    exact Nat.mul_le_mul_right _ (show (k-1)/m ≤ b-1 by omega)
  · intro S hS hS'
    have h := he.counted hp hR hs hb heq hmc hS hS'
    simpa only [u, b, Nat.add_sub_cancel] using h

/-- The first, middle and last costs use a common tail set of cardinality h. -/
def kernelBound (n b h : ℕ) :=
  1 + (n - h + 1) + (n - h - 2) * (starRadius n b h + 1) + (b-1)^2

theorem reset_bound_entering (he : Entering A E) (ht : TransOn P) (hp : permLetters P ⊆ A)
    (hh : InStar E H q) (hs : Sync A) (hb : Balanced A (finalWeak P E))
    {a : α → α} (ha : a ∈ A) {z : α} (hz : H.card + 1 ≤ (pre a {z}).card) :
    ∃ f z, Short A (kernelBound (Fintype.card α) (components P E) H.card) f ∧
      ∀ x, f x = z :=
  reset_bound_at he ht hp hh (.inl hs) hb ha hz (star_radius ht hh)

theorem kernelBound_le {n b h : ℕ} (hn : 3 ≤ n) (hb : 2*b ≤ n) (hh : 1 ≤ h) :
    kernelBound n b h ≤ componentBound n b := by
  have hv := Nat.mul_le_mul_left b (by omega : 2 ≤ h + 1)
  have hr : starRadius n b h + 1 ≤ n + n / 2 - b := by
    rw [Nat.mul_comm b 2] at hv
    unfold starRadius
    omega
  have := Nat.mul_le_mul (by omega : n - h - 2 ≤ n - 3) hr
  rw [kernelBound,componentBound]
  omega

end Orbital
end
