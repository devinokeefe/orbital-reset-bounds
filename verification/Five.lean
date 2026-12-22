module

public import BlockBound

/-!
Sharp upper bound for final weak components of size five.  Every stage
with a two-vertex source loses at least one such source.  The reversed
argument runs at the same time.  A weak block of five vertices cannot
contain two different sources and a sink of size at least two.
-/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Orbital

variable {α : Type*} [Fintype α]
variable {P : Set (Equiv.Perm α)} {E : α → α → Prop}

namespace Reach

variable (R W : Reach α)
def pairs := R.sources.filter fun C => C.card = 2

theorem pairs_sub (S : Reach α) (he : R.Extends S)
    (hu : ∀ C ∈ R.blocks, R.Extreme C → 2 ≤ C.card) :
    S.pairs ⊆ R.pairs := by
  intro C hc
  obtain ⟨hb,hk⟩ := mem_filter.mp hc
  obtain ⟨hc',hi⟩ := mem_filter.mp hb
  obtain ⟨D,hd,hsub⟩ := R.has_source (S.block_nonempty hc') (fun _ _ h h' => hi h (he h'))
  obtain ⟨hd',hi'⟩ := mem_filter.mp hd
  have hh := hu _ hd' (Or.inl hi')
  obtain rfl := eq_of_subset_of_card_le hsub (by omega)
  exact mem_filter.mpr ⟨hd,hk⟩

theorem pairs_drop (S : Reach α) (he : R.Extends S)
    (hu : ∀ C ∈ R.blocks, R.Extreme C → 2 ≤ C.card)
    (ht : TransOn P) (hs : R.Shift S P) (hn : ¬ R.Symm) (hp : R.pairs.Nonempty) :
    S.pairs.card < R.pairs.card := by
  apply card_lt_card
  refine ⟨R.pairs_sub S he hu,?_⟩
  intro back
  unfold Symm at hn
  push Not at hn
  obtain ⟨x,y,hxy,hyx⟩ := hn
  let U := fun p => ∃ C ∈ R.pairs, p ∈ C
  have u1 : ∃ p, U p := by
    obtain ⟨C,hC⟩ := hp
    obtain ⟨p,hp⟩ := R.block_nonempty (mem_filter.mp (mem_filter.mp hC).1).1
    exact ⟨p,C,hC,hp⟩
  have u2 : ∃ p, ¬ U p := by
    refine ⟨y, ?_⟩
    rintro ⟨C,hC,hy⟩
    obtain ⟨hc,hi⟩ := mem_filter.mp (mem_filter.mp hC).1
    have hx : x ∈ C := hi hy hxy
    rw [← R.block_eq hc hy] at hx
    exact hyx (R.mem_block.mp hx).1
  obtain ⟨a,ha,p,hp,C,hC,hap⟩ := ht U u1 u2
  obtain ⟨hc,hcard⟩ := mem_filter.mp (back hC)
  have hi := (mem_filter.mp hc).2
  let V := C.map a.symm.toEmbedding
  have hv (z) : z ∈ V ↔ a z ∈ C := Finset.mem_map_equiv
  have hinit : R.Initial V := fun i j hj hij =>
    (hv i).2 (hi ((hv j).1 hj) (hs a ha hij))
  have hpV := (hv p).2 hap
  obtain ⟨F,hF,hFV⟩ := R.has_source ⟨p,hpV⟩ hinit
  have hvd : V.card = 2 := by rw [show V = _ from rfl, card_map, hcard]
  obtain ⟨hb,hi'⟩ := mem_filter.mp hF
  have := hu _ hb (Or.inl hi')
  have eq := eq_of_subset_of_card_le hFV (by omega)
  exact hp ⟨F,mem_filter.mpr ⟨hF, eq ▸ hvd⟩,eq.symm ▸ hpV⟩

/-- Distinct strong components are disjoint. -/
theorem apart {C D : Finset α} (hc : C ∈ R.blocks) (hd : D ∈ R.blocks) (hne : C ≠ D) :
    Disjoint C D := disjoint_left.2 fun _ hx hy => hne (R.unique hc hd hx hy)

/-- If both roles are held by C, then C fills its weak block. -/
theorem fills {B C : Finset α} (hw : B ∈ W.blocks) (hc : C ∈ R.blocks)
    (hfix : ∀ C, R.twoEnded C → W.Initial C) (hcb : C ⊆ B) (h : R.twoEnded C) :
    C = B := by
  obtain ⟨x,hx⟩ := R.block_nonempty hc
  apply Subset.antisymm hcb
  intro y hy
  rw [← W.block_eq hw (hcb hx)] at hy
  exact hfix C h hx (W.mem_block.mp hy).2

theorem count_pairs (he : R.Extends W) (hw : W.Symm)
    (hfix : ∀ C, R.twoEnded C → W.Initial C)
    (h5 : ∀ B ∈ W.blocks, B.card = 5)
    (hu : ∀ C ∈ R.blocks, R.Extreme C → 2 ≤ C.card) :
    R.pairs.card ≤ W.blocks.card := by
  classical
  let g C := if h : C ∈ R.blocks then W.block (R.block_nonempty h).choose else ∅
  have block (C) (hc : C ∈ R.pairs) : g C ∈ W.blocks ∧ C ⊆ g C := by
    have hb := (mem_filter.mp (mem_filter.mp hc).1).1
    let x := (R.block_nonempty hb).choose
    have hx : x ∈ C := (R.block_nonempty hb).choose_spec
    have eq : g C = W.block x := dite_eq_left hb
    rw [eq]
    refine ⟨W.block_mem _,?_⟩
    intro y hy
    rw [← R.block_eq hb hx] at hy
    exact W.mem_block.mpr ⟨he (R.mem_block.mp hy).1, he (R.mem_block.mp hy).2⟩
  apply card_le_card_of_injOn g (fun C hc => (block C hc).1)
  intro C hc D hd hx
  have hb := (block _ hc).1
  have hcb := (block _ hc).2
  have hdb := (block _ hd).2
  rw [← hx] at hdb
  have hB := h5 _ hb
  have hi := W.initial_of_symm hw hb
  obtain ⟨T,ht,htb⟩ := R.rev.has_source (W.block_nonempty hb)
    (fun _ _ h r => hi h (hw (he r)))
  obtain ⟨ht',ht''⟩ := mem_filter.mp ht
  rw [rev_blocks] at ht'
  have ht2 := hu _ ht' (Or.inr ht'')
  have aux (F) (hm : F ∈ R.pairs) (hs : F ⊆ g C) : Disjoint F T := by
    obtain ⟨hf,h2⟩ := mem_filter.mp hm
    obtain ⟨hf',hin⟩ := mem_filter.mp hf
    apply R.apart hf' ht'
    rintro rfl
    have eq := R.fills W hb hf' hfix hs ⟨hin,ht''⟩
    rw [eq] at h2
    omega
  by_contra hn
  have cc := (mem_filter.mp (mem_filter.mp hc).1).1
  have dd := (mem_filter.mp (mem_filter.mp hd).1).1
  have dis := R.apart cc dd hn
  have du := disjoint_union_left.mpr ⟨aux C hc hcb,aux D hd hdb⟩
  have sz := card_le_card (union_subset (union_subset hcb hdb) htb)
  rw [card_union_of_disjoint du,card_union_of_disjoint dis] at sz
  have := (mem_filter.mp hc).2
  have := (mem_filter.mp hd).2
  omega

/-- In a block with at most five points a source and a sink of size at
least three must intersect, so they coincide and fill the block. -/
theorem finished (he : R.Extends W) (hw : W.Symm)
    (hfix : ∀ C, R.twoEnded C → W.Initial C)
    (h5 : ∀ B ∈ W.blocks, B.card ≤ 5)
    (hu : ∀ C ∈ R.blocks, R.Extreme C → 3 ≤ C.card) :
    W.Extends R := by
  intro x y hxy
  have hb := W.block_mem x
  have hi := W.initial_of_symm hw hb
  obtain ⟨C,hc,hcb⟩ := R.has_source (W.block_nonempty hb)
    (fun _ _ h r => hi h (he r))
  obtain ⟨T,ht,htb⟩ := R.rev.has_source (W.block_nonempty hb)
    (fun _ _ h r => hi h (hw (he r)))
  obtain ⟨hc',hc''⟩ := mem_filter.mp hc
  obtain ⟨ht',ht''⟩ := mem_filter.mp ht
  rw [rev_blocks] at ht'
  have eq : C = T := by
    by_contra hn
    have sz := card_le_card (union_subset hcb htb)
    rw [card_union_of_disjoint (R.apart hc' ht' hn)] at sz
    have := hu _ hc' (Or.inl hc'')
    have := hu _ ht' (Or.inr ht'')
    have := h5 _ hb
    omega
  subst T
  have hfull := R.fills W hb hc' hfix hcb ⟨hc'',ht''⟩
  have hx : x ∈ C := by rw [hfull]; exact W.self_block x
  have hy : y ∈ C := by rw [hfull]; exact W.mem_block.mpr ⟨hxy,hw hxy⟩
  rw [← R.block_eq hc' hx] at hy
  exact (R.mem_block.mp hy).1

theorem no_pair (G : ℕ → Reach α) (t : ℕ)
    (ht : TransOn P) (hshift : ∀ j, (G j).Shift (G (j+1)) P)
    (hmono : ∀ j, (G j).Extends (G (j+1)))
    (hn : ∀ j ≤ t, ¬ (G j).Symm)
    (hu : ∀ j, ∀ C ∈ (G j).blocks, (G j).Extreme C → 2 ≤ C.card)
    (hi : (G 0).pairs.card ≤ t) :
    ∀ C ∈ (G t).sources, 3 ≤ C.card := by
  have count (j) (hj : j ≤ t) : (G j).pairs.card + j ≤ t := by
    induction j with
    | zero => exact hi
    | succ j ih =>
      have := ih (by omega)
      by_cases hp : (G j).pairs.Nonempty
      · have := (G j).pairs_drop _ (hmono j) (hu j) ht (hshift j) (hn j (by omega)) hp
        omega
      · have := card_le_card ((G j).pairs_sub _ (hmono j) (hu j))
        have hz : (G j).pairs.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hp)
        omega
  intro C hc
  obtain ⟨hb,hi'⟩ := mem_filter.mp hc
  have hh := hu t C hb (Or.inl hi')
  by_contra hn'
  have := card_pos.mpr (show (G t).pairs.Nonempty from ⟨C, mem_filter.mpr ⟨hc,by omega⟩⟩)
  have := count _ le_rfl
  omega

end Reach

theorem radius_five (ht : TransOn P) (hE : ∃ p q, E p q ∧ p ≠ q)
    (h5 : ∀ B ∈ (finalWeak P E).blocks, B.card = 5) :
    (finalWeak P E).Extends (strong P E (Fintype.card α - 1 + components P E)) := by
  let d := Fintype.card α - 1
  let t := components P E
  let G := fun j => strong P E (d+j)
  let W := finalWeak P E
  have hw : W.Symm := weak_symm
  have up (j) : (G j).Extends W := fun _ _ h => weak_stable le_rfl _ (strong_weak h)
  have fix (j) (C) (h : (G j).twoEnded C) : W.Initial C := by
    have hi := twoEnded_weak h
    exact fun _ _ hx hy => hi hx (weak_mono (Nat.le_add_right d j) hy)
  have sz (j) : ∀ C ∈ (G j).blocks, (G j).Extreme C → 2 ≤ C.card :=
    extreme_size ht hE (Nat.le_add_right d j)
  have sz' (j) : ∀ C ∈ (G j).rev.blocks, (G j).rev.Extreme C → 2 ≤ C.card := by
    rw [Reach.rev_blocks]
    exact fun C h he => sz j C h he.symm
  by_contra bad
  have ns (j) (hj : j ≤ t) : ¬ (G j).Symm := by
    intro hs
    have h : W.Extends (G j) := weak_le hs (strong_mono (Nat.le_add_right _ _))
    exact bad fun _ _ r => strong_mono (Nat.add_le_add_left hj d) (h r)
  have pos := Reach.no_pair G t ht (fun _ => strong_shift)
    (fun _ => strong_mono (Nat.le_succ _)) ns sz
    ((G 0).count_pairs W (up 0) hw (fix 0) h5 (sz 0))
  have neg := Reach.no_pair (fun j => (G j).rev) t ht
    (fun _ a ha _ _ r => strong_shift a ha r)
    (fun _ _ _ r => strong_mono (Nat.le_succ _) r)
    (fun j hj h => ns j hj (fun _ _ e => h e)) sz'
    ((G 0).rev.count_pairs W (fun _ _ h => hw (up 0 h)) hw
      (fun C h => fix 0 C ⟨h.2,h.1⟩) h5 (sz' 0))
  apply bad
  apply (G t).finished W (up t) hw (fix t) (fun B h => (h5 B h).le)
  intro C hc he
  rcases he with hi|hi
  · exact pos C (mem_filter.mpr ⟨hc,hi⟩)
  · exact neg C (mem_filter.mpr ⟨by rw [Reach.rev_blocks]; exact hc,hi⟩)

end Orbital
end
