module

public import BlockBound

/-!
Directed growth from a star. If h distinct arcs in the initial graph have
a common head, each source at depth n−1 contains at least h+1 points.
This improves the potential allowance simultaneously in all b blocks.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α : Type*} [Fintype α]
variable {P : Set (Equiv.Perm α)} {E : α → α → Prop}
variable {H : Finset α} {q : α}

/-- A set of tails, all distinct from their common head. -/
def InStar (E : α → α → Prop) (H : Finset α) (q : α) : Prop :=
  H.Nonempty ∧ q ∉ H ∧ ∀ x ∈ H, E x q

omit [Fintype α] in
theorem InStar.arc (he : InStar E H q) : ∃ p q, E p q ∧ p ≠ q := by
  obtain ⟨p,hp⟩ := he.1
  exact ⟨p,q,he.2.2 _ hp,fun h => he.2.1 (h ▸ hp)⟩

/-- Count a specified set of initial tails, rather than one point. -/
theorem reach_set (ht : TransOn P) (hH : H.Nonempty) (y : α) :
    ∃ x ∈ H, ∃ f, Short (permLetters P) (Fintype.card α - H.card) f ∧ f x = y := by
  let B (i : ℕ) := univ.filter (fun z =>
    ∃ x ∈ H, ∃ f, Short (permLetters P) i f ∧ f x = z)
  have hm (i z) : z ∈ B i ↔ ∃ x ∈ H, ∃ f, Short (permLetters P) i f ∧ f x = z :=
    by simp [B]
  have sub (i) : H ⊆ B i := fun x hx => (hm i x).2 ⟨x,hx,_,.empty _,rfl⟩
  obtain ⟨x,hx⟩ := hH
  have grow (i) (hy : y ∉ B i) : B i ⊂ B (i+1) := by
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨u,hu,f,hf,rfl⟩ := (hm _ _).1 hz
      exact (hm _ _).2 ⟨u,hu,f,hf.weaken,rfl⟩
    · obtain ⟨a,ha,z,hz,haz⟩ := ht (fun j => j ∉ B i) ⟨y,hy⟩ ⟨x,not_not.mpr (sub i hx)⟩
      obtain ⟨u,hu,f,hf,rfl⟩ := (hm _ _).1 (not_not.mp hz)
      exact fun h => haz (h ((hm _ _).2 ⟨u,hu,a ∘ f,.step hf ⟨a,ha,rfl⟩,rfl⟩))
  by_contra hn
  have hy : ∀ i ≤ Fintype.card α - H.card, y ∉ B i := by
    intro i hi h
    obtain ⟨u,hu,f,hf,hxy⟩ := (hm _ _).1 h
    exact hn ⟨u,hu,f,hf.mono hi,hxy⟩
  have hcard : ∀ i ≤ Fintype.card α - H.card + 1, i + H.card ≤ (B i).card := by
    intro i hi
    induction i with
    | zero => simpa using card_le_card (sub 0)
    | succ i ih =>
      have := card_lt_card (grow i (hy i (by omega)))
      have := ih (by omega)
      omega
  have := hcard _ le_rfl
  have := card_le_univ (B (Fintype.card α - H.card + 1))
  omega

theorem star_source (ht : TransOn P) (he : InStar E H q)
    {C : Finset α} (hc : C ∈ (strong P E (Fintype.card α - 1)).sources) :
    H.card + 1 ≤ C.card := by
  let R := strong P E (Fintype.card α - 1)
  obtain ⟨hb,hi⟩ := mem_filter.mp hc
  obtain ⟨z,hz⟩ := R.block_nonempty hb
  obtain ⟨f,hf,rfl⟩ := reach_all ht q z
  rw [← card_insert_of_notMem he.2.1]
  apply card_le_card_of_injOn f _ hf.bij.1.injOn
  intro u hu
  rcases mem_insert.mp hu with rfl | hu
  · exact hz
  · exact hi hz (Relation.ReflTransGen.single (r := edge P E _)
      ⟨u,q,f,he.2.2 _ hu,hf,rfl,rfl⟩)

/-- One large source in each block suffices. -/
theorem Reach.mass_sources (R W : Reach α) (h : R.Extends W) (hs : W.Symm)
    (hu : ∀ C ∈ R.blocks, R.Extreme C → 2 ≤ C.card)
    (k : ℕ) (hk : ∀ C ∈ R.sources, 2+k ≤ C.card) :
    R.potential + W.blocks.card * k ≤ Fintype.card α := by
  rw [← R.sum_card, ← R.fibers W h, Reach.potential, ← R.fibers W h,
    ← sum_const_nat (s := W.blocks) (f := fun _ => k) (fun _ _ => rfl), ← sum_add_distrib]
  apply sum_le_sum
  intro D hd
  have hi := W.initial_of_symm hs hd
  obtain ⟨A,hA,hAD⟩ := R.has_source (W.block_nonempty hd) (fun _ _ hz hx => hi hz (h hx))
  have hm := R.mem_inside.mpr ⟨(mem_filter.mp hA).1,hAD⟩
  have eq : (∑ C ∈ R.inside D, if C = A then k else 0) = k := by
    rw [sum_eq_single A]
    · simp
    · exact fun C _ h => ite_eq_right h
    · exact fun h => (h hm).elim
  rw [← eq, ← sum_add_distrib]
  apply sum_le_sum
  intro C hc
  have hb := (R.mem_inside.mp hc).1
  by_cases ha : C = A
  · subst C
    have := hk _ hA
    unfold mass
    split <;> simp <;> omega
  · have := card_pos.mpr (R.block_nonempty hb)
    rw [ite_eq_right ha, Nat.add_zero, mass]
    split
    · exact hu C hb ‹_›
    · omega

/-- The non-uniform orbital bound for a common head of indegree h. -/
def starRadius (n b h : ℕ) := n - 1 + (n - b * (h + 1)) / 2

theorem star_radius (ht : TransOn P) (he : InStar E H q) :
    (finalWeak P E).Extends
      (strong P E (starRadius (Fintype.card α) (components P E) H.card)) := by
  let d := Fintype.card α - 1
  let b := components P E
  let r := (Fintype.card α - b * (H.card + 1)) / 2
  let G := fun j => strong P E (d+j)
  have hh : 2 + (H.card - 1) = H.card + 1 := by
    have := card_pos.mpr he.1
    omega
  by_contra hn
  have not_symm (j) (hj : j ≤ r) : ¬ (G j).Symm := by
    intro hs
    have hw : (weak P E d).Extends (G j) := weak_le hs (strong_mono (Nat.le_add_right _ _))
    exact hn fun _ _ h => strong_mono (Nat.add_le_add_left hj d) (hw h)
  have hbound (j) (hj : j ≤ r+1) :
      (G j).potential + j*2 + b*(H.card-1) ≤ Fintype.card α := by
    induction j with
    | zero =>
      apply (G 0).mass_sources (finalWeak P E) strong_weak weak_symm
        (extreme_size ht he.arc le_rfl) (H.card - 1)
      rw [hh]
      exact fun _ h => star_source ht he h
    | succ j ih =>
      have h := (G j).drop (G (j+1)) (strong_mono (Nat.le_succ _))
        (strong_fixed (Nat.le_add_right d j)) ht strong_shift (not_symm j (by omega))
      have := ih (by omega)
      omega
  have h := hbound _ le_rfl
  have hl : b * 2 ≤ (G (r+1)).potential := strong_lower
  have sum : b * (H.card + 1) = b * 2 + b * (H.card - 1) := by
    rw [← Nat.mul_add, hh]
  unfold r at h hl
  omega

end Orbital
end
