module

public import Extension
public import Labelled

/-!
Preimage extension for letters with a single non-singleton kernel class.
We also treat selected directed arcs for which the letter giving a strict
increase can depend on the target subset. Strict increases need not be unit
increases. The counting argument debits only the starting sizes visited.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α : Type*} [Fintype α]
variable {P : Set (Equiv.Perm α)}
variable {A : Set (α → α)} {S : Finset α} {q : α} {f : α → α}

/-- All collisions occur at q, and at least one collision occurs. -/
def UniqueMultiple (f : α → α) (q : α) : Prop :=
  (∃ x y, x ≠ y ∧ f x = q ∧ f y = q) ∧
  ∀ x y, x ≠ y → f x = f y → f x = q

def holes (f : α → α) : Finset α := (univ.image f)ᶜ

def kernelArcs (A : Set (α → α)) (p q : α) : Prop :=
  ∃ f ∈ A, UniqueMultiple f q ∧ p ∈ holes f

theorem UniqueMultiple.hit (hf : UniqueMultiple f q) : q ∉ holes f := by
  obtain ⟨x,_,_,hx,_⟩ := hf.1
  exact fun h => (mem_compl.mp h) (mem_image.mpr ⟨x,mem_univ _,hx⟩)

theorem UniqueMultiple.omits (hf : UniqueMultiple f q) : (holes f).Nonempty := by
  obtain ⟨x,y,hne,hx,hy⟩ := hf.1
  by_contra ht
  have hsurj : Function.Surjective f := by
    intro z
    have hz : z ∈ univ.image f := by
      by_contra hn
      exact ht ⟨z,mem_compl.mpr hn⟩
    obtain ⟨u,_,hu⟩ := mem_image.mp hz
    exact ⟨u,hu⟩
  have hi : univ.image f = univ := eq_univ_iff_forall.mpr fun z => by
    obtain ⟨u,hu⟩ := hsurj z
    exact mem_image.mpr ⟨u,mem_univ _,hu⟩
  have hb : rank f = Fintype.card α := by rw [rank,hi,card_univ]
  exact hne ((rank_full hb).1 (hx.trans hy.symm))

theorem UniqueMultiple.star (hf : UniqueMultiple f q) (ha : f ∈ A) :
    InStar (kernelArcs A) (holes f) q :=
  ⟨hf.omits,hf.hit,fun _ hp => ⟨f,ha,hf,hp⟩⟩

theorem UniqueMultiple.without (hf : UniqueMultiple f q) (h : q ∉ S) :
    (pre f S).card + (S ∩ holes f).card = S.card := by
  have hinj : Set.InjOn f (↑(pre f S) : Set α) := by
    intro x hx y _ hxy
    by_contra hne
    exact h (hf.2 x y hne hxy ▸ mem_pre.mp hx)
  have he : (pre f S).image f = S \ holes f := by
    ext x
    rw [mem_sdiff, holes, mem_compl, not_not]
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact ⟨mem_pre.mp hy, mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
    · rintro ⟨hx,hh⟩
      obtain ⟨y,_,rfl⟩ := mem_image.mp hh
      exact mem_image.mpr ⟨y,mem_pre.mpr hx,rfl⟩
  rw [← card_image_iff.mpr hinj,he,card_sdiff_add_card_inter]

theorem UniqueMultiple.with_target (hf : UniqueMultiple f q) (h : q ∈ S) :
    (pre f S).card = S.card + (Sᶜ ∩ holes f).card := by
  have eq : pre f Sᶜ = (pre f S)ᶜ := by ext; simp [mem_pre]
  have hc := hf.without (show q ∉ Sᶜ by simpa)
  rw [eq,card_compl,card_compl] at hc
  have := card_le_univ (pre f S)
  have := card_le_univ S
  omega

theorem UniqueMultiple.size (hf : UniqueMultiple f q) :
    (pre f {q}).card = (holes f).card + 1 := by
  have hs : ({q} : Finset α)ᶜ ∩ holes f = holes f := by
    ext x
    rw [mem_inter, mem_compl, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨fun he => hf.hit (he ▸ h),h⟩⟩
  rw [hf.with_target (mem_singleton_self _),hs,card_singleton,Nat.add_comm]

theorem kernel_entering (A : Set (α → α)) (B : Set (α → α)) (h : B ⊆ A) :
    Entering A (kernelArcs B) := by
  rintro p q ⟨f,ha,hf,hp⟩ S hS hq
  refine ⟨f,h ha,?_⟩
  rw [hf.with_target hq]
  have := card_pos.mpr (show (Sᶜ ∩ holes f).Nonempty from
    ⟨p,mem_inter.mpr ⟨mem_compl.mpr hS,hp⟩⟩)
  omega

theorem kernel_balanced (P : Set (Equiv.Perm α))
    (hr : ∀ f ∈ A, Function.Bijective f ∨ ∃ q, UniqueMultiple f q) :
    Balanced A (finalWeak P (kernelArcs A)) := by
  intro f ha S hS
  rcases hr _ ha with hf | ⟨q,hf⟩
  · exact bij_pre_card hf _
  have mem (p) (hp : p ∈ holes f) : p ∈ S ↔ q ∈ S := by
    have e : edge P (kernelArcs A) (Fintype.card α - 1) p q :=
      ⟨p,q,id,⟨f,ha,hf,hp⟩,.empty _,rfl,rfl⟩
    exact ⟨fun h => hS h (Relation.ReflTransGen.single (Or.inr e)),
      fun h => hS h (Relation.ReflTransGen.single (Or.inl e))⟩
  by_cases h : q ∈ S
  · have eq : Sᶜ ∩ holes f = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hc,hh⟩ := mem_inter.mp hp
      exact (mem_compl.mp hc) ((mem p hh).mpr h)
    rw [hf.with_target h, eq,card_empty,Nat.add_zero]
  · have eq : S ∩ holes f = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hc,hh⟩ := mem_inter.mp hp
      exact h ((mem p hh).mp hc)
    have := hf.without h
    rwa [eq,card_empty,Nat.add_zero] at this

/-- B is a selected set of letters. Additional letters are allowed if balanced. -/
theorem reset_bound_kernels (ht : TransOn P) (hp : permLetters P ⊆ A)
    {B : Set (α → α)} (hBA : B ⊆ A) (ha : f ∈ B) (hf : UniqueMultiple f q)
    (hs : Sync A) (hb : Balanced A (finalWeak P (kernelArcs B))) :
    ∃ g z, Short A (kernelBound (Fintype.card α) (components P (kernelArcs B))
      (Fintype.card α - rank f)) g ∧ ∀ x, g x = z := by
  have he : (holes f).card = Fintype.card α - rank f := card_compl _
  rw [← he]
  exact reset_bound_entering (kernel_entering A B hBA) ht hp (hf.star ha)
    hs hb (hBA ha) hf.size.ge

/-- Quantitative theorem in terms of actual symbols and the generated subgroup.
The choice of singular letter a is arbitrary. -/
theorem labelled_kernel_bound {σ : Type*} (δ : σ → α → α)
    (ht : groupTransitive (generators δ))
    (hr : ∀ a : σ, Function.Bijective (δ a) ∨ ∃ d, UniqueMultiple (δ a) d)
    (a : σ) (ha : UniqueMultiple (δ a) q)
    (hs : ∃ v : List σ, ∃ z, ∀ x, run δ v x = z) :
    ∃ w : List σ, w.length ≤ kernelBound (Fintype.card α)
      (components (generators δ) (kernelArcs (Set.range δ))) (Fintype.card α - rank (δ a)) ∧
      ∃ z, ∀ x, run δ w x = z := by
  have hr' : ∀ f ∈ Set.range δ, Function.Bijective f ∨ ∃ d, UniqueMultiple f d := by
    rintro _ ⟨u,rfl⟩
    exact hr u
  obtain ⟨g,z,hg,hz⟩ := reset_bound_kernels (group_cut ht) (generators_subset δ)
    (Set.Subset.refl _) (Set.mem_range_self a) ha (labelled_sync δ hs) (kernel_balanced _ hr')
  obtain ⟨w,hw,hw'⟩ := realize δ hg
  exact ⟨w,hw,z,by rw [hw']; exact hz⟩

end Orbital
end
