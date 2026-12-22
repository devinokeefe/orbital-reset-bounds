module

public import Ideals

/-!
Length above a common cutoff is paid for by distinct initial sets.
Use a breadth-first search in a fixed cardinality layer. Its stationarity
would imply closure under all permutation preimages, and hence under every
letter by balance. Synchronization excludes the latter for a proper set.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α : Type*} [Fintype α]
variable {P : Set (Equiv.Perm α)} {E : α → α → Prop}
variable {A : Set (α → α)} {H S : Finset α} {q : α} {j : ℕ}

theorem cuts_no_closed_family (hp : permLetters P ⊆ A)
    {R : ℕ} (hR : (finalWeak P E).Extends (strong P E R))
    (hs : Sync A) (hb : Balanced A (finalWeak P E)) (X : Finset (Finset α))
    (hne : X.Nonempty) (hu : X ⊆ (strong P E j).cuts)
    (hc : ∀ T ∈ X, ∀ a ∈ A, (pre a T).card = T.card → pre a T ∈ X) :
    False := by
  have stable (Y : Set (α → α))
      (hY : ∀ T ∈ X, ∀ a ∈ Y, pre a T ∈ X)
      (T) (hT : T ∈ X) (i f) (hf : Short Y i f) : pre f T ∈ X := by
    induction hf generalizing T with
    | empty => rwa [pre_id]
    | step _ ha ih =>
      rw [pre_comp]
      exact ih _ (hY _ hT _ ha)
  have hunion (T) (hT : T ∈ X) : (finalWeak P E).Initial T := by
    suffices h : (strong P E R).Initial T from fun _ _ ht he => h ht (hR he)
    apply initial_close
    rintro x y hy ⟨p,q,f,hpq,hf,rfl,rfl⟩
    have hu' := stable (permLetters P)
      (fun U hU a ha => hc U hU a (hp ha) (bij_pre_card (Short.letter ha).bij U))
      T hT R f hf
    have hi := ((strong P E j).mem_cuts.mp (hu hu')).2.2
    have e : (strong P E j).rel p q :=
      Relation.ReflTransGen.single ⟨p,q,id,hpq,.empty _,rfl,rfl⟩
    exact mem_pre.mp (hi (mem_pre.mpr hy) e)
  obtain ⟨T,hT⟩ := hne
  obtain ⟨hpos,hlt,-⟩ := (strong P E j).mem_cuts.mp (hu hT)
  obtain ⟨i,f,hf,hn⟩ := eventually_split hb hs hpos hlt
  exact hn (hunion _ (stable A (fun U hU a ha => hc U hU a ha (hb a ha _ (hunion _ hU)))
    T hT i f hf))

/-- A preimage of the same size outside the initial sets costs at most
the number of nontrivial initial sets of this size. -/
theorem exit_cuts (hp : permLetters P ⊆ A)
    {R : ℕ} (hR : (finalWeak P E).Extends (strong P E R))
    (hs : Sync A) (hb : Balanced A (finalWeak P E)) (j : ℕ)
    (hS : 0 < S.card) (hS' : S.card < Fintype.card α) :
    ∃ f, Short A ((strong P E j).cuts.filter (fun T => T.card = S.card)).card f ∧
        (pre f S).card = S.card ∧ ¬ (strong P E j).Initial (pre f S) := by
  let G := strong P E j
  let D := G.cuts.filter fun T => T.card = S.card
  let V (i : ℕ) := univ.powerset.filter fun T : Finset α =>
    T.card = S.card ∧ ∃ f, Short A i f ∧ T = pre f S
  have vm (i T) : T ∈ V i ↔ T.card = S.card ∧ ∃ f, Short A i f ∧ T = pre f S := by
    simp [V]
  have vn (i) : (V i).Nonempty :=
    ⟨S,(vm _ _).mpr ⟨rfl,id,.empty _,(pre_id S).symm⟩⟩
  by_contra! h
  have sub (i : ℕ) (hi : i ≤ D.card) : V i ⊆ D := by
    intro T ht
    obtain ⟨hc,f,hf,rfl⟩ := (vm _ _).mp ht
    exact mem_filter.mpr ⟨G.mem_cuts.mpr ⟨by omega,by omega,h f (hf.mono hi) hc⟩,hc⟩
  have grow (i) (hi : i ≤ D.card) : V i ⊂ V (i+1) := by
    refine ⟨?_,?_⟩
    · intro T ht
      obtain ⟨hc,f,hf,rfl⟩ := (vm _ _).mp ht
      exact (vm _ _).mpr ⟨hc,f,hf.weaken,rfl⟩
    · intro back
      refine cuts_no_closed_family hp hR hs hb (V i) (vn i)
        (j := j) (fun _ h => (mem_filter.mp (sub i hi h)).1) ?_
      intro T hT a ha hc
      obtain ⟨he,f,hf,rfl⟩ := (vm _ _).mp hT
      apply back
      rw [Nat.add_comm i]
      exact (vm _ _).mpr ⟨hc.trans he,f ∘ a,(Short.letter ha).concat hf,(pre_comp f a S).symm⟩
  have lb (i) (hi : i ≤ D.card) : i < (V i).card := by
    induction i with
    | zero => exact card_pos.mpr (vn _)
    | succ i ih =>
      have := ih (by omega)
      have := card_lt_card (grow i (by omega))
      omega
  exact (not_lt_of_ge (card_le_card (sub _ le_rfl))) (lb _ le_rfl)

def Reach.spent (G : Reach α) (k : ℕ) :=
  (G.cuts.filter fun T => T.card < k).card

theorem Reach.spent_step (G : Reach α) (k : ℕ) :
    G.spent k + (G.cuts.filter fun T => T.card = k).card = G.spent (k+1) := by
  let L := G.cuts.filter fun T => T.card < k
  let D := G.cuts.filter fun T => T.card = k
  have d : Disjoint L D := by
    apply disjoint_left.mpr
    intro T hL hD
    have hl := (mem_filter.mp hL).2
    have hd := (mem_filter.mp hD).2
    omega
  have e : L ∪ D = G.cuts.filter (fun T => T.card < k+1) := by
    ext T
    simp only [L,D,mem_union,mem_filter,← and_or_left]
    exact and_congr_right (fun _ => by omega)
  exact (card_union_of_disjoint d).symm.trans (congrArg Finset.card e)

/-- Account for all additional costs at cutoff j, including block splits. -/
theorem reset_bound_cutoff (he : Entering A E) (ht : TransOn P) (hp : permLetters P ⊆ A)
    (hh : InStar E H q) (hs : Sync A) (hb : Balanced A (finalWeak P E))
    {a : α → α} (ha : a ∈ A) {z : α} (hz : H.card + 1 ≤ (pre a {z}).card)
    (j : ℕ) :
    ∃ f z, Short A (1 + (Fintype.card α - H.card + 1) +
        (Fintype.card α - H.card - 2) * (j+1) + (strong P E j).cuts.card) f ∧
      ∀ x, f x = z := by
  let G := strong P E j
  apply reset_bound_account he ht hp hh ha hz (j+1) G.cuts.card G.spent
  · intro k l h
    apply card_le_card
    intro T hT
    exact mem_filter.mpr ⟨(mem_filter.mp hT).1, ((mem_filter.mp hT).2).trans_le h⟩
  · intro k _
    exact card_filter_le _ _
  · intro T ht1 ht2
    obtain ⟨v,hv,hcard,hn⟩ := exit_cuts hp (star_radius ht hh) hs hb j ht1 ht2
    obtain ⟨f,hf,hgrow⟩ := he.cut hp hn
    refine ⟨_,v ∘ f,hf.concat hv,?_,?_⟩
    · rw [pre_comp]
      rwa [hcard] at hgrow
    · rw [← G.spent_step]
      unfold G
      omega

end Orbital
end
