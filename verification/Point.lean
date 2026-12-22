module

public import RankBound
public import Mathlib.Data.Finset.Prod

/-!
Directed diameter of the action on single states. This parameter uses
positive words, and is different from the Cayley diameter of the group.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α σ : Type*} [Fintype α]
variable {P : Set (Equiv.Perm α)} {E : α → α → Prop}
variable {A : Set (α → α)} {H : Finset α} {q : α} {d i j : ℕ}

def PointDiameter (P : Set (Equiv.Perm α)) (d : ℕ) :=
  ∀ x y, ∃ f, Short (permLetters P) d f ∧ f x = y

omit [Fintype α] in
theorem PointDiameter.cut (hd : PointDiameter P d) : TransOn P := by
  intro U hu hv
  obtain ⟨y,hy⟩ := hu
  obtain ⟨x,hx⟩ := hv
  obtain ⟨f,hf,rfl⟩ := hd x y
  by_contra hn
  suffices h : ¬ U (f x) from h hy
  clear hy hd
  induction hf with
  | empty => exact hx
  | @step _ g a hg ha ih =>
    obtain ⟨a,ha,rfl⟩ := ha
    exact fun h => hn ⟨a,ha,g x,ih,h⟩

namespace Reach

variable (R T : Reach α)

/-- The equivalence relation of mutual reachability. -/
def twoWay : Reach α where
  rel x y := R.rel x y ∧ R.rel y x
  refl x := ⟨R.refl x,R.refl x⟩
  trans h g := ⟨R.trans h.1 g.1,R.trans g.2 h.2⟩

omit [Fintype α] in
theorem twoWay_symm : R.twoWay.Symm := fun _ _ h => ⟨h.2,h.1⟩

@[simp] theorem twoWay_blocks : R.twoWay.blocks = R.blocks := by
  have eq : R.twoWay.block = R.block := by
    funext x
    ext y
    simp [twoWay,and_comm]
  simp [blocks,eq]

theorem strict_merge (he : R.Extends T) {x y : α}
    (ho : ¬ R.twoWay.rel x y) (hn : T.twoWay.rel x y) :
    T.blocks.card < R.blocks.card := by
  by_contra! h
  have he' : R.twoWay.Extends T.twoWay := fun _ _ r => ⟨he r.1,he r.2⟩
  exact ho (R.twoWay.extends_back T.twoWay he' (by rwa [twoWay_blocks,twoWay_blocks])
    T.twoWay_symm hn)

/-- A finite bijection preserving a relation also reflects it. -/
theorem reflect {f : α → α} (hb : Function.Bijective f)
    (h : ∀ ⦃x y⦄, R.rel x y → R.rel (f x) (f y)) {x y : α} (he : R.rel (f x) (f y)) :
    R.rel x y := by
  let V := ((univ : Finset α) ×ˢ univ).filter fun p => R.rel p.1 p.2
  let g : α × α → α × α := fun p => (f p.1, f p.2)
  have hg : Function.Injective g := fun a b eq => Prod.ext
    (hb.1 (congrArg Prod.fst eq)) (hb.1 (congrArg Prod.snd eq))
  have sub : V.image g ⊆ V := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,h (mem_filter.mp hz).2⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ hg])
  have mem : g (x,y) ∈ V.image g := by
    rw [eq]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,he⟩
  obtain ⟨p,hp,heq⟩ := mem_image.mp mem
  have hv : (x,y) ∈ V := hg heq ▸ hp
  exact (mem_filter.mp hv).2

theorem two_blocks (he : R.Extends T) {x y : α}
    (ho : ¬ R.twoWay.rel x y) (hn : T.twoWay.rel x y) :
    (R.block x).card + (R.block y).card ≤ (T.block x).card := by
  have hdis : Disjoint (R.block x) (R.block y) := by
    apply disjoint_left.2
    intro z hx hy
    obtain ⟨hx1,hx2⟩ := R.mem_block.mp hx
    obtain ⟨hy1,hy2⟩ := R.mem_block.mp hy
    exact ho ⟨R.trans hx1 hy2,R.trans hy1 hx2⟩
  rw [← card_union_of_disjoint hdis]
  apply card_le_card
  intro z hz
  rcases mem_union.mp hz with h|h
  · obtain ⟨hx,hy⟩ := R.mem_block.mp h
    exact T.mem_block.mpr ⟨he hx,he hy⟩
  · obtain ⟨hx,hy⟩ := R.mem_block.mp h
    exact T.mem_block.mpr ⟨T.trans hn.1 (he hx),T.trans (he hy) hn.2⟩

theorem size_count {k : ℕ} (h : ∀ x, k ≤ (R.block x).card) :
    R.blocks.card * k ≤ Fintype.card α := by
  rw [← R.sum_card,← sum_const_nat (s := R.blocks) (f := fun _ => k) (fun _ _ => rfl)]
  apply sum_le_sum
  intro C hc
  obtain ⟨x,rfl⟩ := R.mem_blocks.mp hc
  exact h x

end Reach

/-- After d, unchanged SCCs would form an invariant partition. A crossing
seed arc could then be moved into a source, a contradiction. -/
theorem PointDiameter.merges (hd : PointDiameter P d) (hi : d ≤ i)
    (hu : ¬ (finalWeak P E).Extends (strong P E i)) :
    ∃ x y, ¬ (strong P E i).twoWay.rel x y ∧ (strong P E (i+1)).twoWay.rel x y := by
  let R := strong P E i
  by_contra h
  have same {x y} (r : (strong P E (i+1)).twoWay.rel x y) :
      R.twoWay.rel x y := by
    by_contra hn
    exact h ⟨x,y,hn,r⟩
  have preserve {j : ℕ} {f : α → α} (hf : Short (permLetters P) j f)
      ⦃x y⦄ (r : R.twoWay.rel x y) : R.twoWay.rel (f x) (f y) := by
    induction hf with
    | empty => exact r
    | step _ ha ih =>
      obtain ⟨a,ha,rfl⟩ := ha
      exact same ⟨strong_shift a ha ih.1, strong_shift a ha ih.2⟩
  apply hu
  suffices hs : (finalWeak P E).Extends R.twoWay from fun _ _ h => (hs h).1
  apply weak_le R.twoWay_symm
  apply close_le
  rintro x y ⟨p,q,f,hpq,hf,rfl,rfl⟩
  apply preserve hf
  obtain ⟨C,hC,-⟩ := R.has_source
    (show (univ : Finset α).Nonempty from ⟨p,mem_univ _⟩) (fun _ _ _ _ => mem_univ _)
  obtain ⟨hc,hs⟩ := mem_filter.mp hC
  obtain ⟨z,hz⟩ := R.block_nonempty hc
  obtain ⟨g,hg,rfl⟩ := hd q z
  have edge' : R.rel (g p) (g q) := Relation.ReflTransGen.single (r := edge P E i)
    ⟨p,q,g,hpq,hg.mono hi,rfl,rfl⟩
  have eq := R.block_eq hc (hs hz edge')
  exact R.twoWay.reflect hg.bij (preserve hg)
    (R.mem_block.mp (show g q ∈ R.block (g p) by rw [eq]; exact hz))

omit [Fintype α] in
theorem shift_word {f : α → α} (hf : Short (permLetters P) j f)
    {x y} (h : (strong P E i).rel x y) : (strong P E (i+j)).rel (f x) (f y) := by
  induction hf with
  | empty => exact strong_mono (Nat.le_add_right _ _) h
  | step _ ha ih =>
    obtain ⟨a,ha,rfl⟩ := ha
    exact strong_shift a ha ih

theorem PointDiameter.propagate (hd : PointDiameter P d) (E : α → α → Prop)
    (i : ℕ) (x y : α) : ((strong P E i).block x).card ≤ ((strong P E (i+d)).block y).card := by
  obtain ⟨f,hf,rfl⟩ := hd x y
  apply card_le_card_of_injOn f _ hf.bij.1.injOn
  intro z hz
  obtain ⟨hz1,hz2⟩ := (strong P E i).mem_block.mp hz
  exact (strong P E (i+d)).mem_block.mpr ⟨shift_word hf hz1,shift_word hf hz2⟩

theorem PointDiameter.initial_size (hd : PointDiameter P d)
    (hE : ∃ p q, E p q ∧ p ≠ q) :
    ∀ x, 2 ≤ ((strong P E (d+d)).block x).card := by
  let R := strong P E d
  obtain ⟨p,q,hpq,hne⟩ := hE
  obtain ⟨C,hC,-⟩ := R.has_source (show (univ : Finset α).Nonempty from ⟨p,mem_univ _⟩)
    (fun _ _ _ _ => mem_univ _)
  obtain ⟨hc,hs⟩ := mem_filter.mp hC
  obtain ⟨z,hz⟩ := R.block_nonempty hc
  have eq := R.block_eq hc hz
  intro x
  apply le_trans _ (hd.propagate E d z x)
  rw [eq]
  obtain ⟨g,hg,rfl⟩ := hd q z
  have h : R.rel (g p) (g q) := Relation.ReflTransGen.single (r := edge P E d)
    ⟨p,q,g,hpq,hg,rfl,rfl⟩
  exact one_lt_card.mpr ⟨_,hs hz h,_,hz,fun e => hne (hg.bij.1 e)⟩

theorem PointDiameter.advance (hd : PointDiameter P d) (hi : d ≤ i)
    (hu : ¬ (finalWeak P E).Extends (strong P E i))
    {k : ℕ} (hk : ∀ x, k ≤ ((strong P E i).block x).card) :
    ∀ y, k*2 ≤ ((strong P E (i+1+d)).block y).card := by
  obtain ⟨x,z,hxz,hnew⟩ := hd.merges hi hu
  intro y
  have h := (strong P E i).two_blocks _ (strong_mono (Nat.le_succ i)) hxz hnew
  rw [Nat.succ_eq_add_one] at h
  have := hd.propagate E (i+1) x y
  have := hk x
  have := hk z
  omega

/-- Finish in at most one step per remaining excess component. -/
theorem PointDiameter.finish (hd : PointDiameter P d) (hi : d ≤ i)
    {t : ℕ} (ht : (strong P E i).blocks.card ≤ t + components P E) :
    (finalWeak P E).Extends (strong P E (i+t)) := by
  by_contra hn
  have fall (j) (hj : j ≤ t) :
      (strong P E (i+j+1)).blocks.card < (strong P E (i+j)).blocks.card := by
    have hu : ¬ (finalWeak P E).Extends (strong P E (i+j)) := by
      intro h
      exact hn (fun _ _ h' => strong_mono (Nat.add_le_add_left hj i) (h h'))
    obtain ⟨x,y,h,r⟩ := hd.merges (by omega) hu
    exact Reach.strict_merge _ _ (strong_mono (Nat.le_succ _)) h r
  have count (j) (hj : j ≤ t+1) :
      (strong P E (i+j)).blocks.card + j ≤ t + components P E := by
    induction j with
    | zero => exact ht
    | succ j ih =>
      have h := fall j (by omega)
      have := ih (by omega)
      rw [← Nat.add_assoc i j 1]
      omega
  have lo : components P E ≤ (strong P E (i+(t+1))).blocks.card :=
    Reach.card_le _ (finalWeak P E) (fun _ _ h => weak_stable le_rfl _ (strong_weak h))
  have := count _ le_rfl
  omega

/-- At time 2d or earlier every SCC has at least two vertices. -/
theorem PointDiameter.radius (hd : PointDiameter P d) (hE : ∃ p q, E p q ∧ p ≠ q) :
    (finalWeak P E).Extends
      (strong P E (d+d+(Fintype.card α / 2 - components P E))) := by
  have h := (strong P E (d+d)).size_count (hd.initial_size hE)
  exact hd.finish (Nat.le_add_right d d) (by omega)

def roundTime (d t : ℕ) := d+d+t*(d+1)

/-- At the end of each additional round of d+1 letters the smallest
component at least doubles, unless the terminal partition is already reached. -/
theorem PointDiameter.rounds (hd : PointDiameter P d) (hE : ∃ p q, E p q ∧ p ≠ q)
    (t : ℕ) (hu : ¬ (finalWeak P E).Extends (strong P E (roundTime d t))) :
    ∀ x, 2^(t+1) ≤ ((strong P E (roundTime d t)).block x).card := by
  induction t with
  | zero =>
    rw [roundTime,Nat.zero_mul,Nat.add_zero]
    exact hd.initial_size hE
  | succ t ih =>
    have eq : roundTime d (t+1) = roundTime d t + 1 + d := by
      rw [roundTime,roundTime,Nat.succ_mul]
      omega
    have prev : ¬ (finalWeak P E).Extends (strong P E (roundTime d t)) :=
      fun h => hu (fun _ _ r => strong_mono (by omega : roundTime d t ≤ roundTime d (t+1)) (h r))
    rw [eq,pow_succ]
    exact hd.advance (by unfold roundTime; omega) prev (ih prev)

theorem PointDiameter.radius_rounds (hd : PointDiameter P d)
    (hE : ∃ p q, E p q ∧ p ≠ q) (t : ℕ) :
    (finalWeak P E).Extends (strong P E (roundTime d t +
       (Fintype.card α / 2^(t+1) - components P E))) := by
  by_cases hu : (finalWeak P E).Extends (strong P E (roundTime d t))
  · exact fun _ _ h => strong_mono (Nat.le_add_right _ _) (hu h)
  have hc := (strong P E (roundTime d t)).size_count (hd.rounds hE t hu)
  have hk : 0 < 2 ^ (t+1) := Nat.pow_pos (by decide)
  have h := (Nat.le_div_iff_mul_le hk).mpr hc
  exact hd.finish (by unfold roundTime; omega) (by omega)

/-- Stop as soon as two SCCs would no longer fit in a weak block. -/
theorem PointDiameter.radius_small_blocks (hd : PointDiameter P d)
    (hE : ∃ p q, E p q ∧ p ≠ q) (t : ℕ)
    (hm : ∀ B ∈ (finalWeak P E).blocks, B.card < 2^(t+2)) :
    (finalWeak P E).Extends (strong P E (roundTime d t)) := by
  by_contra hu
  let i := roundTime d t
  obtain ⟨x,y,hxy,hmr⟩ := hd.merges (by unfold roundTime; omega) hu
  have up : (strong P E (i+1)).Extends (finalWeak P E) :=
    fun _ _ h => weak_stable le_rfl _ (strong_weak h)
  have he : (strong P E i).Extends (finalWeak P E) :=
    fun _ _ h => weak_stable le_rfl _ (strong_weak h)
  have hh : (finalWeak P E).twoWay.rel x y := ⟨up hmr.1,up hmr.2⟩
  have h := (strong P E i).two_blocks _ he hxy hh
  have hx := hd.rounds hE t hu x
  have hy := hd.rounds hE t hu y
  have hsz := hm _ ((finalWeak P E).block_mem x)
  rw [pow_succ] at hsz
  unfold i at h
  omega

/-- Single-state routing by permutation symbols in at most d letters. -/
def PointRouting (δ : σ → α → α) (d : ℕ) :=
  ∀ x y, ∃ w : List σ, w.length ≤ d ∧
    (∀ a ∈ w, Function.Bijective (δ a)) ∧ run δ w x = y

omit [Fintype α] in
theorem PointRouting.diameter {δ : σ → α → α} (hp : PointRouting δ d) :
    PointDiameter (generators δ) d := by
  intro x y
  obtain ⟨w,hw,hb,hr⟩ := hp x y
  refine ⟨run δ w, Short.mono ?_ hw, hr⟩
  clear hw hr
  induction w with
  | nil => exact Short.empty 0
  | cons a w ih =>
    rw [List.length_cons, Nat.add_comm]
    have ha : δ a ∈ permLetters (generators δ) :=
      ⟨Equiv.ofBijective _ (hb a List.mem_cons_self),⟨a,rfl⟩,rfl⟩
    exact (Short.letter ha).concat (ih (fun u h => hb u (List.mem_cons_of_mem _ h)))

end Orbital
end
