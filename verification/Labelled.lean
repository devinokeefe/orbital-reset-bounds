module

public import BlockBound
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
Interface to a labelled deterministic automaton.  An arbitrary alphabet σ is
allowed.  The permutation generators are exactly the permutations induced by
letters.  Distinct letters may induce the same transformation.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α σ : Type*} [Fintype α] (δ : σ → α → α)

def run (w : List σ) (x : α) : α := w.foldl (fun p a => δ a p) x

def generators : Set (Equiv.Perm α) :=
  {p | ∃ a : σ, δ a = ⇑p}

def groupTransitive (P : Set (Equiv.Perm α)) : Prop :=
  ∀ x y, ∃ g ∈ Subgroup.closure P, g x = y

/-- Transitivity of the generated subgroup implies the one-letter cut property. -/
theorem group_cut {P : Set (Equiv.Perm α)} (ht : groupTransitive P) : TransOn P := by
  intro U hu hv
  obtain ⟨y, hy⟩ := hu
  obtain ⟨x, hx⟩ := hv
  obtain ⟨g, hg, hxy⟩ := ht x y
  by_contra hn
  let S := univ.filter U
  have invariant (p : Equiv.Perm α) (hp : p ∈ P) (z : α) : U (p z) ↔ U z := by
    have mem (t : α) : t ∈ S ↔ U t := by simp [S]
    have sub : pre p S ⊆ S := by
      intro t ht
      apply (mem _).mpr
      by_contra hnt
      exact hn ⟨p, hp, t, hnt, (mem _).mp (mem_pre.mp ht)⟩
    have he := eq_of_subset_of_card_le sub (bij_pre_card p.bijective S).ge
    rw [← mem, ← mem z, ← mem_pre (f := ⇑p), he]
  have fixed : ∀ t, U (g t) ↔ U t := by
    clear hxy
    induction hg using Subgroup.closure_induction with
    | mem p hp => exact invariant p hp
    | one => exact fun _ => Iff.rfl
    | mul p q _ _ hp hq => exact fun t => (hp (q t)).trans (hq t)
    | inv p _ hp =>
      intro t
      change U (p.symm t) ↔ U t
      simpa using (hp (p.symm t)).symm
  exact hx ((fixed x).mp (hxy ▸ hy))

section
omit [Fintype α]

theorem generators_subset : permLetters (generators δ) ⊆ Set.range δ := by
  rintro _ ⟨p, hp, rfl⟩
  exact hp

theorem short_run (w : List σ) : Short (Set.range δ) w.length (run δ w) := by
  induction w with
  | nil => exact Short.empty 0
  | cons a w ih =>
    rw [List.length_cons, Nat.add_comm]
    exact (Short.letter (Set.mem_range_self a)).concat ih

/-- The transformation-based and labelled length budgets agree, including for
alphabets with repeated transformations. -/
theorem realize {i : ℕ} {f : α → α} (hf : Short (Set.range δ) i f) :
    ∃ w : List σ, w.length ≤ i ∧ run δ w = f := by
  induction hf with
  | empty => exact ⟨[], Nat.zero_le _, rfl⟩
  | step _ ha ih =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := ih
    refine ⟨w ++ [a], by simpa using hw, ?_⟩
    funext x
    simp [run, List.foldl_append]

theorem labelled_sync (hs : ∃ v : List σ, ∃ z, ∀ x, run δ v x = z) :
    Sync (Set.range δ) := by
  obtain ⟨v,z,hv⟩ := hs
  exact ⟨_,_,z,short_run δ v,hv⟩

end

/-- The bound with the exact number of weak components for a labelled DFA. -/
theorem labelled_bound_blocks
    (ht : groupTransitive (generators δ))
    (hr : ∀ a : σ, Fintype.card α ≤ rank (δ a) + 1)
    (hs : ∃ v : List σ, ∃ z, ∀ x, run δ v x = z) (hn : 3 ≤ Fintype.card α) :
    ∃ w : List σ, w.length ≤ componentBound (Fintype.card α)
      (components (generators δ) (defects (Set.range δ))) ∧
        ∃ z, ∀ x, run δ w x = z := by
  have h := labelled_sync δ hs
  have hr' : ∀ a ∈ Set.range δ, Fintype.card α ≤ rank a + 1 := by
    rintro _ ⟨a, rfl⟩
    exact hr a
  obtain ⟨f,z,hf,he⟩ := reset_bound_blocks (group_cut ht) (generators_subset δ)
    le_rfl (defect_exists h (by omega) hr') h (defect_balanced _ hr' _) hn
  obtain ⟨w,hw,hw'⟩ := realize δ hf
  exact ⟨w,hw,z,by rw [hw']; exact he⟩

/-- Uniform reset bound for a transitive permutation group and defect-one letters. -/
theorem labelled_bound
    (ht : groupTransitive (generators δ))
    (hr : ∀ a : σ, Fintype.card α ≤ rank (δ a) + 1)
    (hs : ∃ v : List σ, ∃ z, ∀ x, run δ v x = z) (hn : 3 ≤ Fintype.card α) :
    ∃ w : List σ, w.length ≤ 1 + Fintype.card α +
        (Fintype.card α - 3) * (Fintype.card α - 1 + Fintype.card α / 2) ∧
      ∃ z, ∀ x, run δ w x = z := by
  obtain ⟨w, hw, he⟩ := labelled_bound_blocks δ ht hr hs hn
  have hr' : ∀ a ∈ Set.range δ, Fintype.card α ≤ rank a + 1 := by
    rintro _ ⟨a, rfl⟩
    exact hr a
  obtain ⟨m, hm, heq, _⟩ := weak_equipartition (group_cut ht)
    (defect_exists (labelled_sync δ hs) (by omega) hr')
  refine ⟨w, hw.trans (componentBound_le hn ?_ ?_), he⟩
  · by_contra! h
    rw [Nat.lt_one_iff.mp h, Nat.zero_mul] at heq
    omega
  · rw [heq, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hm

end Orbital
end
