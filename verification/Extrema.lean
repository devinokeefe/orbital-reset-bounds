module

public import Joint

/-!
A second diameter estimate. If the count of an extremal family
is unchanged, every generator sends its union into the next union.
Counting which families can grow in a single merger gives a potential
dropping by five, with initial value at most three times the degree.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α σ : Type*} [Fintype α]
variable {P : Set (Equiv.Perm α)} {E : α → α → Prop}
variable {A : Set (α → α)} {H : Finset α} {q : α} {d i j : ℕ}

namespace Reach

variable (R S : Reach α)

def ends := R.sources ∪ R.rev.sources

@[simp] theorem ends_rev : R.rev.ends = R.ends := by
  simp only [ends, rev_rev, union_comm]

theorem mem_ends {C : Finset α} :
    C ∈ R.ends ↔ C ∈ R.blocks ∧ R.Extreme C := by
  simp only [ends, mem_union, sources, mem_filter, rev_blocks, Extreme, and_or_left]

theorem ends_sub : R.ends ⊆ R.blocks := fun _ h => (R.mem_ends.mp h).1

theorem ends_count : R.potential = R.blocks.card + R.ends.card := by
  have ha : R.ends = R.blocks.filter R.Extreme := by
    ext C
    rw [mem_ends,mem_filter]
  rw [ha]
  simp [potential, mass, sum_add_distrib, ← sum_filter]

/-- Images of old strong components lie inside single new components. -/
def target (a : Equiv.Perm α) (C : Finset α) :=
  if h : C.Nonempty then S.block (a h.choose) else ∅

variable {a : Equiv.Perm α}
theorem target_eq (hs : ∀ ⦃x y⦄, R.rel x y → S.rel (a x) (a y))
    {C : Finset α} (hc : C ∈ R.blocks) {x : α} (hx : x ∈ C) :
    S.target a C = S.block (a x) := by
  have hh := R.block_nonempty hc
  have h : hh.choose ∈ R.block x := by rw [R.block_eq hc hx]; exact hh.choose_spec
  unfold target
  rw [dite_eq_left hh]
  exact S.block_eq (S.block_mem _) (S.mem_block.mpr
    ⟨hs (R.mem_block.mp h).1, hs (R.mem_block.mp h).2⟩)

theorem onto_sources (hs : ∀ ⦃x y⦄, R.rel x y → S.rel (a x) (a y)) :
    S.sources ⊆ R.sources.image (S.target a) := by
  intro D hd
  obtain ⟨hb,hi⟩ := mem_filter.mp hd
  obtain ⟨x,hx⟩ := S.block_nonempty hb
  have hp : R.Initial (pre a D) := by
    intro u v hv huv
    exact mem_pre.mpr (hi (mem_pre.mp hv) (hs huv))
  have ne : (pre a D).Nonempty := ⟨a.symm x,mem_pre.mpr (by simpa using hx)⟩
  obtain ⟨C,hc,hsub⟩ := R.has_source ne hp
  have hb' := (mem_filter.mp hc).1
  obtain ⟨y,hy⟩ := R.block_nonempty hb'
  exact mem_image.mpr ⟨C,hc,(R.target_eq S hs hb' hy).trans
    (S.block_eq hb (mem_pre.mp (hsub hy)))⟩

@[simp] theorem rev_target (a : Equiv.Perm α) : S.rev.target a = S.target a := by
  funext C
  simp [target]

theorem onto_ends (hs : ∀ ⦃x y⦄, R.rel x y → S.rel (a x) (a y)) :
    S.ends ⊆ R.ends.image (S.target a) := by
  have hr := R.rev.onto_sources S.rev (a := a) (fun _ _ h => hs h)
  rw [rev_target] at hr
  rw [ends,ends,image_union]
  exact union_subset_union (R.onto_sources S hs) hr

theorem source_count (he : R.Extends S) : S.sources.card ≤ R.sources.card :=
  (card_le_card (R.onto_sources S (a := Equiv.refl _) he)).trans card_image_le

theorem end_count (he : R.Extends S) : S.ends.card ≤ R.ends.card :=
  (card_le_card (R.onto_ends S (a := Equiv.refl _) he)).trans card_image_le

/-- Count the old components contained in the union of a new family. -/
def contents (F : Finset (Finset α)) :=
  R.blocks.filter (fun C => S.target (Equiv.refl _) C ∈ F)

theorem contents_cost (he : R.Extends S) {F : Finset (Finset α)}
    (hf : F ⊆ S.blocks) :
    S.blocks.card + (R.contents S F).card ≤ R.blocks.card + F.card := by
  have sub : S.blocks \ F ⊆
      (R.blocks \ R.contents S F).image (S.target (Equiv.refl _)) := by
    intro D hd
    obtain ⟨hb,ho⟩ := mem_sdiff.mp hd
    obtain ⟨x,hx⟩ := S.block_nonempty hb
    have eq : S.target (Equiv.refl _) (R.block x) = D :=
      (R.target_eq S (a := Equiv.refl _) he (R.block_mem _) (R.self_block x)).trans
        (S.block_eq hb hx)
    exact mem_image.mpr ⟨_,mem_sdiff.mpr ⟨R.block_mem x,
      fun h => ho (eq ▸ (mem_filter.mp h).2)⟩,eq⟩
  have h := (card_le_card sub).trans card_image_le
  have hsub : R.contents S F ⊆ R.blocks := filter_subset _ _
  rw [card_sdiff_of_subset hf,card_sdiff_of_subset hsub] at h
  have := card_le_card hf
  have := card_le_card hsub
  omega

theorem grows {L F : Finset (Finset α)} (ht : TransOn P)
    (he : R.Extends S) (hs : R.Shift S P) (hl : L ⊆ R.blocks) (hne : L.Nonempty)
    (hout : L.card < R.blocks.card)
    (move : ∀ a : Equiv.Perm α, (∀ ⦃x y⦄, R.rel x y → S.rel (a x) (a y)) →
      ∀ C ∈ L, S.target a C ∈ F) :
    L.card < (R.contents S F).card := by
  have sub : L ⊆ R.contents S F :=
    fun C hc => mem_filter.mpr ⟨hl hc,move (Equiv.refl _) he C hc⟩
  refine card_lt_card ⟨sub,?_⟩
  obtain ⟨C,hc⟩ := hne
  obtain ⟨y,hy⟩ := R.block_nonempty (hl hc)
  obtain ⟨D,hd,hd'⟩ : ∃ D ∈ R.blocks, D ∉ L := by
    by_contra! h
    exact (not_le_of_gt hout) (card_le_card h)
  obtain ⟨z,hz⟩ := R.block_nonempty hd
  obtain ⟨a,ha,x,hx,hx'⟩ := ht (fun x => R.block x ∉ L)
    ⟨z,by rwa [R.block_eq hd hz]⟩ ⟨y,by simp [R.block_eq (hl hc) hy,hc]⟩
  intro contra
  apply hx'
  apply contra
  refine mem_filter.mpr ⟨R.block_mem _,?_⟩
  have h := move a (hs a ha) _ (not_not.mp hx)
  rw [R.target_eq S (a := Equiv.refl _) he (R.block_mem _) (R.self_block (a x))]
  rw [R.target_eq S (hs a ha) (R.block_mem _) (R.self_block x)] at h
  exact h

/-- If there is a non-extremal component then there is a sink
which is not a source, and by reversal a source which is not a sink. -/
theorem only_sink (h : R.ends.card < R.blocks.card) :
    (R.ends \ R.sources).Nonempty := by
  obtain ⟨C,hc,hne⟩ : ∃ C ∈ R.blocks, C ∉ R.ends := by
    by_contra! h'
    exact (not_le_of_gt h) (card_le_card h')
  obtain ⟨x,hx⟩ := R.block_nonempty hc
  let V := univ.filter (fun y => R.rel x y)
  have hn : V.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,R.refl x⟩⟩
  have ho : R.rev.Initial V := fun _ _ h h' =>
    mem_filter.mpr ⟨mem_univ _,R.trans (mem_filter.mp h).2 h'⟩
  obtain ⟨D,hd,hs⟩ := R.rev.has_source hn ho
  obtain ⟨hb,hi⟩ := mem_filter.mp hd
  rw [rev_blocks] at hb
  obtain ⟨y,hy⟩ := R.block_nonempty hb
  refine ⟨D,mem_sdiff.mpr ⟨mem_union.mpr (.inr hd),fun h' => hne ?_⟩⟩
  have hh : x ∈ D := (mem_filter.mp h').2 hy (mem_filter.mp (hs hy)).2
  rw [R.unique hc hb hx hh]
  exact mem_union.mpr (.inr hd)

theorem one_sided (h : R.ends.card < R.blocks.card) :
    R.sources.card < R.ends.card :=
  card_lt_card (show R.sources ⊂ R.ends from ⟨subset_union_left,fun hf => by
    obtain ⟨D,hd⟩ := R.only_sink h
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hd
    exact ho (hf hi)⟩)

theorem some_source (h : R.ends.card < R.blocks.card) : R.sources.Nonempty := by
  obtain ⟨C,hc⟩ := R.rev.only_sink (by simpa using h)
  simp only [mem_sdiff,ends,mem_union,rev_rev] at hc
  exact ⟨C,hc.1.resolve_left hc.2⟩

theorem sources_transport (hc : R.sources.card = S.sources.card)
    (hs : ∀ ⦃x y⦄, R.rel x y → S.rel (a x) (a y)) :
    R.sources.image (S.target a) = S.sources := by
  exact (eq_of_subset_of_card_le (R.onto_sources S hs) (hc ▸ card_image_le)).symm

/-- If both the source and extremal counts are unchanged, the old
sink-only components must fill exactly the new sink-only components. -/
theorem remainder_transport (hc : R.sources.card = S.sources.card)
    (he : R.ends.card = S.ends.card)
    (hs : ∀ ⦃x y⦄, R.rel x y → S.rel (a x) (a y))
    {C : Finset α} (hu : C ∈ R.ends \ R.sources) :
    S.target a C ∈ S.ends \ S.sources := by
  have h1 := R.sources_transport S hc hs
  have h2 := R.onto_ends S hs
  have h3 := card_le_card h2
  have h4 : (R.ends.image (S.target a)).card = R.ends.card :=
    le_antisymm card_image_le (he ▸ h3)
  have h5 := card_image_iff.mp h4
  have h6 := eq_of_subset_of_card_le h2 (by omega)
  obtain ⟨hu₁,hu₂⟩ := mem_sdiff.mp hu
  refine mem_sdiff.mpr ⟨by rw [h6]; exact mem_image_of_mem _ hu₁,?_⟩
  rw [← h1]
  intro hin
  obtain ⟨D,hd,eq⟩ := mem_image.mp hin
  have hD : D ∈ R.ends := mem_union.mpr (.inl hd)
  have eq' : D = C := h5 hD hu₁ eq
  exact hu₂ (eq' ▸ hd)

theorem separate_growth (ht : TransOn P) (he : R.Extends S) (hs : R.Shift S P)
    (hu : R.ends.card < R.blocks.card) (heq : R.ends.card = S.ends.card)
    (hc : R.sources.card = S.sources.card) :
    S.blocks.card + 2 ≤ R.blocks.card := by
  have h1 := R.one_sided hu
  have h2 : R.sources ⊆ R.ends := subset_union_left
  have h3 := R.grows S (F := S.sources) ht he hs (h2.trans R.ends_sub)
    (R.some_source hu) (by omega) (fun a h C hC => by
      rw [← R.sources_transport S hc h]
      exact mem_image_of_mem _ hC)
  have h4 : R.ends \ R.sources ⊆ R.ends := sdiff_subset
  have h5 := R.grows S (F := S.ends \ S.sources) ht he hs (h4.trans R.ends_sub)
    (R.only_sink hu) (lt_of_le_of_lt (card_le_card h4) hu)
    (fun _ h _ hC => R.remainder_transport S hc heq h hC)
  have dis : Disjoint (R.contents S S.sources) (R.contents S (S.ends \ S.sources)) := by
    refine disjoint_left.mpr ?_
    intro C hc' hc''
    exact (mem_sdiff.mp (mem_filter.mp hc'').2).2 (mem_filter.mp hc').2
  have sub : R.contents S S.sources ∪ R.contents S (S.ends \ S.sources) ⊆
      R.contents S S.ends := by
    intro C hC
    rcases mem_union.mp hC with h|h
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,mem_union.mpr (.inl (mem_filter.mp h).2)⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_sdiff.mp (mem_filter.mp h).2).1⟩
  have := card_le_card sub
  rw [card_union_of_disjoint dis] at this
  rw [card_sdiff_of_subset h2] at h5
  have := R.contents_cost S he S.ends_sub
  omega

theorem simultaneous_growth (ht : TransOn P) (he : R.Extends S) (hs : R.Shift S P)
    (hu : R.ends.card < R.blocks.card)
    (hc : R.sources.card = S.sources.card)
    (hc' : R.rev.sources.card = S.rev.sources.card) :
    S.blocks.card + R.ends.card + 1 ≤ R.blocks.card + S.ends.card := by
  have h1 : R.ends.Nonempty := (R.only_sink hu).mono sdiff_subset
  have h2 := R.grows S (F := S.ends) ht he hs R.ends_sub h1 hu (by
    intro a h C hC
    have h₁ := R.sources_transport S hc h
    have h₂ := R.rev.sources_transport S.rev hc' (a := a) (fun _ _ r => h r)
    rw [rev_target] at h₂
    rw [ends, ← h₁, ← h₂, ← image_union]
    exact mem_image_of_mem _ hC)
  have := R.contents_cost S he S.ends_sub
  omega

/-- Multiplying by five keeps the potential integral. -/
def weight :=
  min (5 * R.blocks.card)
    (3 * R.blocks.card + R.ends.card + R.sources.card + R.rev.sources.card)

theorem weight_drop (ht : TransOn P) (he : R.Extends S) (hs : R.Shift S P)
    (hc : S.blocks.card < R.blocks.card) :
    S.weight + 5 ≤ R.weight := by
  have hr : R.rev.Extends S.rev := fun _ _ h => he h
  have hsr : R.rev.Shift S.rev P := fun a ha _ _ h => hs a ha h
  have h₁ := R.source_count S he
  have h₂ := R.rev.source_count S.rev hr
  have h₃ := R.end_count S he
  unfold weight
  by_cases hu : R.ends.card < R.blocks.card
  · have h₄ := R.separate_growth S ht he hs hu
    have h₅ := R.rev.separate_growth S.rev ht hr hsr (by simpa using hu)
    rw [rev_blocks,rev_blocks,ends_rev,ends_rev] at h₅
    have h₆ := R.simultaneous_growth S ht he hs hu
    omega
  · have hu' := card_le_card R.ends_sub
    have h₄ : R.ends.card ≤ R.sources.card + R.rev.sources.card := card_union_le _ _
    omega

theorem weight_upper (hh : ∀ C ∈ R.blocks, R.Extreme C → 2 ≤ C.card)
    (hn : 3 ≤ Fintype.card α) : R.weight + 2 ≤ 3 * Fintype.card α := by
  have h := R.upper hh
  rw [ends_count] at h
  unfold weight
  by_cases hu : R.ends.card < R.blocks.card
  · have h₁ := R.one_sided hu
    have h₂ := R.rev.one_sided (by simpa using hu)
    rw [ends_rev] at h₂
    omega
  · omega

theorem weight_lower : 5 * R.potential ≤ 2 * R.weight := by
  rw [ends_count]
  have h := card_le_card R.ends_sub
  have h' : R.ends.card ≤ R.sources.card + R.rev.sources.card := card_union_le _ _
  unfold weight
  omega

end Reach

namespace PointDiameter

theorem weight_total (hd : PointDiameter P d) (hE : ∃ p q, E p q ∧ p ≠ q)
    (hn : 3 ≤ Fintype.card α)
    (hu : ¬ (finalWeak P E).Extends (strong P E (d+i))) :
    (strong P E (d+(i+1))).weight + 5*(i+1) + 2 ≤ 3 * Fintype.card α := by
  induction i with
  | zero =>
    have h := (strong P E d).weight_upper (hd.extremes hE) hn
    have h' := (strong P E d).weight_drop (strong P E (d+1)) hd.cut
      (strong_mono (Nat.le_succ d)) strong_shift (hd.declines le_rfl hu).1
    change (strong P E (d+1)).weight + 5*1 + 2 ≤ _
    omega
  | succ i ih =>
    have hu' : ¬ (finalWeak P E).Extends (strong P E (d+i)) :=
      fun h => hu (fun _ _ h' => strong_mono (Nat.le_succ (d+i)) (h h'))
    have h := ih hu'
    have h' := (strong P E (d+(i+1))).weight_drop _ hd.cut
      (strong_mono (Nat.le_succ _)) strong_shift (hd.declines (Nat.le_add_right _ _) hu).1
    change (strong P E (d+(i+1)).succ).weight + 5*(i+1+1) + 2 ≤ _
    omega

/-- The extra count reduces the directed diameter surcharge
to at most three fifths of the degree, less the final block count. -/
theorem fifths (hd : PointDiameter P d) (hE : ∃ p q, E p q ∧ p ≠ q)
    (hn : 3 ≤ Fintype.card α) :
    (finalWeak P E).Extends (strong P E (d+((3*Fintype.card α-2)/5 - components P E))) := by
  by_contra hu
  have h := hd.weight_total hE hn hu
  let k := d+((3*Fintype.card α-2)/5 - components P E+1)
  have := (strong P E k).weight_lower
  have h' : components P E * 2 ≤ (strong P E k).potential := strong_lower
  unfold k at this h'
  omega

end PointDiameter

theorem reset_bound_point (he : Entering A E) (hd : PointDiameter P d)
    (hp : permLetters P ⊆ A) (hh : InStar E H q)
    (hs : Sync A ∨ components P E = 1) (hb : Balanced A (finalWeak P E))
    {a : α → α} (ha : a ∈ A) {z : α} (hz : H.card + 1 ≤ (pre a {z}).card)
    (hn : 3 ≤ Fintype.card α) (hsmall : 5*d ≤ 2*Fintype.card α + 6 ∨
      3*d ≤ Fintype.card α + components P E + 2 ∨
      (2 ≤ H.card ∧ 2*d ≤ Fintype.card α + components P E*(H.card-1) + 1)) :
    ∃ f z, Short A ((Fintype.card α-1)^2) f ∧ ∀ x, f x = z := by
  obtain ⟨hb1, hbn⟩ := hh.blocks hd.cut
  have hh1 := card_pos.mpr hh.1
  have h2 := Nat.mul_le_mul_left (components P E) (show 2 ≤ H.card+1 by omega)
  suffices hi : ∃ t, (finalWeak P E).Extends (strong P E t) ∧
      t + components P E ≤ Fintype.card α by
    obtain ⟨t,ht,ht'⟩ := hi
    obtain ⟨f,w,hf,hr⟩ := reset_bound_at he hd.cut hp hh hs hb ha hz ht
    exact ⟨f,w,hf.mono (point_cerny_arith hn hb1 hbn hh1 ht'),hr⟩
  rcases hsmall with hs'|hs'|⟨hk,hs'⟩
  · exact ⟨_,hd.fifths hh.arc hn,by omega⟩
  · exact ⟨_,hd.joint hh.arc,by omega⟩
  · have eq : components P E * (H.card+1) =
        components P E * (H.card-1) + components P E * 2 := by
      rw [← Nat.mul_add,show H.card-1+2 = H.card+1 by omega]
    exact ⟨_,hd.joint_star hh hk,by omega⟩

/-- The directed diameter criterion with an explicit input alphabet. -/
theorem labelled_point_cerny (δ : σ → α → α) (hd : PointRouting δ d)
    (hr : ∀ a : σ, Function.Bijective (δ a) ∨ ∃ u, UniqueMultiple (δ a) u)
    (hs : ∃ v : List σ, ∃ z, ∀ x, run δ v x = z)
    (hn : 3 ≤ Fintype.card α) (hsmall : 5*d ≤ 2 * Fintype.card α + 6) :
    ∃ w : List σ, w.length ≤ (Fintype.card α-1)^2 ∧ ∃ z, ∀ x, run δ w x = z := by
  have hr' : ∀ f ∈ Set.range δ, Function.Bijective f ∨ ∃ u, UniqueMultiple f u := by
    rintro _ ⟨a,rfl⟩
    exact hr a
  have sy := labelled_sync δ hs
  obtain ⟨g,hg,q,hq⟩ : ∃ g ∈ Set.range δ, ∃ q, UniqueMultiple g q := by
    by_contra hn'
    have perm : ∀ f ∈ Set.range δ, Function.Bijective f :=
      fun f hf => (hr' f hf).resolve_right (fun h => hn' ⟨f,hf,h⟩)
    obtain ⟨_,f,z,hf,hrf⟩ := sy
    have bij : Function.Bijective f := by
      clear hrf
      induction hf with
      | empty => exact Function.bijective_id
      | step _ ha ih => exact (perm _ ha).comp ih
    obtain ⟨x,_,y,_,hne⟩ := one_lt_card.mp
      (show 1 < (univ : Finset α).card by rw [card_univ]; omega)
    exact hne (bij.1 ((hrf x).trans (hrf y).symm))
  have he := kernel_entering (Set.range δ) (Set.range δ) (Set.Subset.refl _)
  obtain ⟨f,z,hf,hz⟩ := reset_bound_point he hd.diameter (generators_subset δ)
    (hq.star hg) (.inl sy) (kernel_balanced _ hr') hg hq.size.ge hn (.inl hsmall)
  obtain ⟨w,hw,hw'⟩ := realize δ hf
  exact ⟨w,hw,z,by rw [hw']; exact hz⟩

end Orbital
end
