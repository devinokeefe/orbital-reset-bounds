module
public import RankBound
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod

/-!
Coding nonempty proper initial sets in a finite preorder.
A minimal and a maximal component can be omitted from the bits, provided
neither is isolated. Each remaining extremal component gets one extra bit.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Orbital.Reach

variable {α : Type*} [Fintype α] (R : Reach α)

/-- Nontrivial sets closed under predecessors. -/
def cuts : Finset (Finset α) :=
  univ.powerset.filter fun S => 0 < S.card ∧ S.card < Fintype.card α ∧ R.Initial S

theorem mem_cuts {S : Finset α} :
    S ∈ R.cuts ↔ 0 < S.card ∧ S.card < Fintype.card α ∧ R.Initial S := by
  simp [cuts]

theorem pure_source (hn : ¬ R.Symm) :
    ∃ C ∈ R.blocks, R.Initial C ∧ ¬ R.rev.Initial C := by
  unfold Symm at hn
  push Not at hn
  obtain ⟨x,y,hxy,hyx⟩ := hn
  let d := univ.filter (fun z => R.rel z x)
  have he : d.Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, R.refl x⟩⟩
  have hi : R.Initial d := fun _ _ h h' =>
    mem_filter.mpr ⟨mem_univ _,R.trans h' (mem_filter.mp h).2⟩
  obtain ⟨C,hC,sub⟩ := R.has_source he hi
  obtain ⟨hc,hs⟩ := mem_filter.mp hC
  refine ⟨C,hc,hs,?_⟩
  intro h
  obtain ⟨z,hz⟩ := R.block_nonempty hc
  have hh : R.rel z y := R.trans (mem_filter.mp (sub hz)).2 hxy
  have hy : y ∈ C := h hz hh
  exact hyx (mem_filter.mp (sub hy)).2

def extrema := R.blocks.filter R.Extreme

theorem potential_eq : R.potential = R.blocks.card + R.extrema.card := by
  have hz : (∑ C ∈ R.blocks, if R.Extreme C then (1:ℕ) else 0) = R.extrema.card := by
    rw [← sum_filter]
    simp [extrema]
  unfold potential mass
  rw [sum_add_distrib, hz]
  simp

/-- At each remaining extremum store an extra bit for A if included, for B otherwise. -/
def cutCode (A B S : Finset α) :=
  ((R.blocks \ {A,B}).filter (· ⊆ S),
   (R.extrema \ {A,B}).filter fun C => if C ⊆ S then A ⊆ S else B ⊆ S)

theorem code_subset {A B S T : Finset α}
    (ha : ¬ R.rev.Initial A) (hb : ¬ R.Initial B)
    (hs : S ∈ R.cuts) (ht : T ∈ R.cuts)
    (he : R.cutCode A B S = R.cutCode A B T) : S ⊆ T := by
  have hfg := Prod.mk.inj he
  have same {C} (hc : C ∈ R.blocks) (h : C ∉ ({A,B} : Finset (Finset α))) :
      C ⊆ S ↔ C ⊆ T := by
    have hu : C ∈ R.blocks \ {A,B} := mem_sdiff.mpr ⟨hc,h⟩
    have hi := congrArg (fun D : Finset (Finset α) => C ∈ D) hfg.1
    simpa only [mem_filter,hu,true_and,eq_iff_iff] using hi
  have bit {C} (hc : C ∈ R.extrema) (h : C ∉ ({A,B} : Finset (Finset α))) :
      (if C ⊆ S then A ⊆ S else B ⊆ S) ↔ (if C ⊆ T then A ⊆ T else B ⊆ T) := by
    have hu : C ∈ R.extrema \ {A,B} := mem_sdiff.mpr ⟨hc,h⟩
    have hi := congrArg (fun D : Finset (Finset α) => C ∈ D) hfg.2
    simpa only [mem_filter,hu,true_and,eq_iff_iff] using hi
  obtain ⟨_,hs',is⟩ := R.mem_cuts.mp hs
  obtain ⟨ht',_,it⟩ := R.mem_cuts.mp ht
  have left (h : A ⊆ S) : A ⊆ T := by
    obtain ⟨C,hC,sub⟩ := R.has_source (card_pos.mp ht') it
    obtain ⟨hc,hi⟩ := mem_filter.mp hC
    by_cases hA : C = A
    · exact hA ▸ sub
    have hB : C ≠ B := fun he => hb (he ▸ hi)
    have hne : C ∉ ({A,B} : Finset (Finset α)) := by simp [hA,hB]
    have hsub := (same hc hne).mpr sub
    have hbit := bit (mem_filter.mpr ⟨hc,Or.inl hi⟩) hne
    rw [ite_eq_left hsub,ite_eq_left sub] at hbit
    exact hbit.mp h
  have right (h : B ⊆ S) : B ⊆ T := by
    have hco : R.rev.Initial Sᶜ := by
      intro x y hy hxy
      exact mem_compl.mpr fun hx => (mem_compl.mp hy) (is hx hxy)
    obtain ⟨C,hC,sub⟩ := R.rev.has_source
        (card_pos.mp (by rw [card_compl]; omega)) hco
    obtain ⟨hc,hi⟩ := mem_filter.mp hC
    rw [rev_blocks] at hc
    obtain ⟨z,hz⟩ := R.block_nonempty hc
    have hsub : ¬ C ⊆ S := fun e => (mem_compl.mp (sub hz)) (e hz)
    have hA : C ≠ A := fun he => ha (he ▸ hi)
    have hB : C ≠ B := fun he => hsub (he.symm ▸ h)
    have hne : C ∉ ({A,B} : Finset (Finset α)) := by simp [hA,hB]
    have hn : ¬ C ⊆ T := mt (same hc hne).mpr hsub
    have hbit := bit (mem_filter.mpr ⟨hc,Or.inr hi⟩) hne
    rw [ite_eq_right hsub,ite_eq_right hn] at hbit
    exact hbit.mp h
  intro x hx
  have sub : R.block x ⊆ S := fun y hy => is hx (R.mem_block.mp hy).2
  suffices hh : R.block x ⊆ T from hh (R.self_block x)
  by_cases h : R.block x ∈ ({A,B} : Finset (Finset α))
  · simp only [mem_insert,mem_singleton] at h
    rcases h with h | h
    · rw [h] at sub ⊢
      exact left sub
    · rw [h] at sub ⊢
      exact right sub
  exact (same (R.block_mem x) h).mp sub

/-- The number of nonempty proper initial sets is at most 2^(potential - 4). -/
theorem cuts_bound (hn : ¬ R.Symm) :
    R.cuts.card ≤ 2 ^ (R.potential - 4) := by
  obtain ⟨A,hA,hAs,hAt⟩ := R.pure_source hn
  have hr : ¬ R.rev.Symm := fun h => hn fun _ _ r => h r
  obtain ⟨B,hB,hBt,hBs⟩ := R.rev.pure_source hr
  rw [rev_blocks] at hB
  have hne : A ≠ B := fun he => hAt (he.symm ▸ hBt)
  have hs : ({A,B} : Finset (Finset α)) ⊆ R.extrema := by
    intro C hc
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact mem_filter.mpr ⟨hA,Or.inl hAs⟩
    · exact mem_filter.mpr ⟨hB,Or.inr hBt⟩
  have hs' : ({A,B} : Finset (Finset α)) ⊆ R.blocks :=
    fun _ h => (mem_filter.mp (hs h)).1
  let p := (R.blocks \ {A,B}).powerset
  let q := (R.extrema \ {A,B}).powerset
  have hb : R.cuts.card ≤ (p ×ˢ q).card := by
    apply card_le_card_of_injOn (R.cutCode A B)
    · intro S _
      exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
        mem_powerset.mpr (filter_subset _ _)⟩
    · intro S hs T ht he
      exact Subset.antisymm (R.code_subset hAt hBs hs ht he)
        (R.code_subset hAt hBs ht hs he.symm)
  have h1 := card_le_card hs
  have h2 := card_le_card hs'
  rw [card_pair hne] at h1 h2
  unfold p q at hb
  rw [card_product,card_powerset,card_powerset,card_sdiff_of_subset hs',
    card_sdiff_of_subset hs,card_pair hne,← pow_add] at hb
  rw [potential_eq]
  exact hb.trans (Nat.pow_le_pow_right (by decide) (by omega))

end Orbital.Reach
end
