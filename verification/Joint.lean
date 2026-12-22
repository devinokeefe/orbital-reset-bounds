module

public import Point

/-!
At the directed point diameter, weak connectivity may not have stabilized.
Count weak components and strong components separately, in addition to
the source-and-sink potential.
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

/-- The number of extremal components is nonincreasing under coarsening
by adding relations, even before the weak components have stabilized. -/
theorem ends_mono (he : R.Extends S) :
    S.potential + R.blocks.card ≤ R.potential + S.blocks.card := by
  rw [card_eq_sum_ones R.blocks, ← R.fibers S he, card_eq_sum_ones S.blocks,
    potential, potential, ← R.fibers S he, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro D hd
  rw [inside_sum]
  simp only [sum_const, smul_eq_mul, mul_one]
  unfold mass
  split
  next h =>
    obtain ⟨x,hx⟩ := S.block_nonempty hd
    have h' : (R.endpoints D).Nonempty := by
      rcases h with hi|hi
      · obtain ⟨B,hB,hBD⟩ := R.has_source ⟨x,hx⟩ (fun _ _ h r => hi h (he r))
        obtain ⟨hb,hi'⟩ := mem_filter.mp hB
        exact ⟨B,mem_filter.mpr ⟨R.mem_inside.mpr ⟨hb,hBD⟩,Or.inl hi'⟩⟩
      · obtain ⟨B,hB,hBD⟩ := R.rev.has_source ⟨x,hx⟩ (fun _ _ h r => hi h (he r))
        obtain ⟨hb,hi'⟩ := mem_filter.mp hB
        rw [rev_blocks] at hb
        exact ⟨B,mem_filter.mpr ⟨R.mem_inside.mpr ⟨hb,hBD⟩,Or.inr hi'⟩⟩
    have := card_pos.mpr h'
    omega
  · omega

end Reach

/-- Weak stabilization after two consecutive weak partitions agree. -/
theorem fixed_at_pause (hw : (weak P E (i+1)).Extends (weak P E i)) :
    (strong P E i).Fixed (strong P E (i+1)) := by
  intro C hc he
  have hC := twoEnded_weak he
  have hh : (weak P E (i+1)).Initial C := fun _ _ h h' => hC h (hw h')
  have hin : (strong P E (i+1)).Initial C := fun _ _ h h' => hh h (strong_weak h')
  have hout : (strong P E (i+1)).rev.Initial C := fun _ _ h h' => hh h (weak_symm (strong_weak h'))
  refine ⟨?_,hin,hout⟩
  obtain ⟨x,rfl⟩ := (strong P E i).mem_blocks.mp hc
  apply (strong P E (i+1)).mem_blocks.mpr
  refine ⟨x,?_⟩
  ext y
  rw [Reach.mem_block]
  constructor
  · exact fun h => hin ((strong P E i).self_block x) h.2
  · intro h
    have h' := (strong P E i).mem_block.mp h
    exact ⟨strong_mono (Nat.le_succ i) h'.1,strong_mono (Nat.le_succ i) h'.2⟩

namespace PointDiameter

theorem extremes (hd : PointDiameter P d) (hE : ∃ p q, E p q ∧ p ≠ q) :
    ∀ C ∈ (strong P E d).blocks, (strong P E d).Extreme C → 2 ≤ C.card := by
  intro C hc hx
  obtain ⟨p,q,hpq,hne⟩ := hE
  obtain ⟨x,hxC⟩ := (strong P E d).block_nonempty hc
  rcases hx with hin|hout
  · obtain ⟨f,hf,rfl⟩ := hd q x
    have h : (strong P E d).rel (f p) (f q) :=
      Relation.ReflTransGen.single (r := edge P E d) ⟨p,q,f,hpq,hf,rfl,rfl⟩
    exact one_lt_card.mpr ⟨_,hin hxC h,_,hxC,fun h => hne (hf.bij.1 h)⟩
  · obtain ⟨f,hf,rfl⟩ := hd p x
    have h : (strong P E d).rel (f p) (f q) :=
      Relation.ReflTransGen.single (r := edge P E d) ⟨p,q,f,hpq,hf,rfl,rfl⟩
    exact one_lt_card.mpr ⟨_,hxC,_,hout hxC h,fun h => hne (hf.bij.1 h)⟩

theorem source_size (hd : PointDiameter P d) (he : InStar E H q)
    {C : Finset α} (hc : C ∈ (strong P E d).sources) :
    H.card + 1 ≤ C.card := by
  let R := strong P E d
  obtain ⟨hb,hi⟩ := mem_filter.mp hc
  obtain ⟨z,hz⟩ := R.block_nonempty hb
  obtain ⟨f,hf,rfl⟩ := hd q z
  rw [← card_insert_of_notMem he.2.1]
  apply card_le_card_of_injOn f _ hf.bij.1.injOn
  intro u hu
  rcases mem_insert.mp hu with rfl | hu
  · exact hz
  · exact hi hz (Relation.ReflTransGen.single (r := edge P E _)
      ⟨u,q,f,he.2.2 _ hu,hf,rfl,rfl⟩)

/-- An SCC disappears, and the sum of the old potential and the number
of weak components falls by at least two. -/
theorem declines (hd : PointDiameter P d) (hi : d ≤ i)
    (hu : ¬ (finalWeak P E).Extends (strong P E i)) :
    (strong P E (i+1)).blocks.card < (strong P E i).blocks.card ∧
    (strong P E (i+1)).potential + (weak P E (i+1)).blocks.card + 2 ≤
      (strong P E i).potential + (weak P E i).blocks.card := by
  obtain ⟨x,y,h,r⟩ := hd.merges hi hu
  have he : (strong P E i).Extends (strong P E (i+1)) := strong_mono (Nat.le_succ i)
  have hc := Reach.strict_merge _ _ he h r
  refine ⟨hc,?_⟩
  have hw : (weak P E i).Extends (weak P E (i+1)) := weak_mono (Nat.le_succ i)
  by_cases hv : (weak P E i).blocks.card ≤ (weak P E (i+1)).blocks.card
  · have hb := Reach.extends_back _ _ hw hv weak_symm
    have hn : ¬ (strong P E i).Symm := fun hs =>
      hu (fun _ _ h' => weak_le hs (fun _ _ h'' => h'') (weak_stop hb _ h'))
    have := Reach.drop _ _ he (fixed_at_pause hb) hd.cut strong_shift hn
    have := Reach.card_le _ _ hw
    omega
  · have := Reach.ends_mono _ _ he
    omega

/-- Count progress from the point diameter. The final index is arbitrary,
and the estimates include the last transition into a finished graph. -/
theorem total (hd : PointDiameter P d) {t : ℕ}
    (hu : ¬ (finalWeak P E).Extends (strong P E (d+t))) :
    components P E + (t+1) ≤ (strong P E d).blocks.card ∧
    3 * components P E + 2 * (t+1) ≤
      (strong P E d).potential + (weak P E d).blocks.card := by
  have count (j) (hj : j ≤ t+1) :
      (strong P E (d+j)).blocks.card + j ≤ (strong P E d).blocks.card ∧
      (strong P E (d+j)).potential + (weak P E (d+j)).blocks.card + 2*j ≤
        (strong P E d).potential + (weak P E d).blocks.card := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h : ¬ (finalWeak P E).Extends (strong P E (d+j)) := fun hu' =>
        hu (fun _ _ h' => strong_mono (Nat.add_le_add_left (show j ≤ t by omega) d) (hu' h'))
      obtain ⟨h₁,h₂⟩ := hd.declines (Nat.le_add_right d j) h
      have := ih (by omega)
      rw [← Nat.add_assoc d j 1]
      omega
  let k := d+(t+1)
  have hw : (weak P E k).Extends (finalWeak P E) := weak_stable le_rfl _
  have hw' : components P E ≤ (weak P E k).blocks.card := Reach.card_le _ _ hw
  have hc : components P E ≤ (strong P E k).blocks.card :=
    Reach.card_le _ (finalWeak P E) (fun _ _ h => hw (strong_weak h))
  have hl : components P E * 2 ≤ (strong P E k).potential := strong_lower
  have := count _ le_rfl
  unfold k at hc hw' hl
  omega

/-- At the point diameter, #strong + #weak ≤ potential ≤ n.
Combining the two progress estimates costs at most (2n-4b)/3 steps. -/
theorem joint (hd : PointDiameter P d) (hE : ∃ p q, E p q ∧ p ≠ q) :
    (finalWeak P E).Extends
      (strong P E (d+(2*Fintype.card α - 4*components P E)/3)) := by
  by_contra hn
  obtain ⟨h₁,h₂⟩ := hd.total hn
  have h := (strong P E d).ends_mono (weak P E d) strong_weak
  rw [Reach.symmetric_mass _ weak_symm] at h
  have := (strong P E d).upper (hd.extremes hE)
  omega

/-- At least two tails with the same head absorb the weak-component term. -/
theorem joint_star (hd : PointDiameter P d) (hh : InStar E H q) (hk : 2 ≤ H.card) :
    (finalWeak P E).Extends
      (strong P E (d+(Fintype.card α - components P E*(H.card+1))/2)) := by
  by_contra hn
  have h := (hd.total hn).2
  have hs : ∀ C ∈ (strong P E d).sources, 2+(H.card-1) ≤ C.card := by
    intro C hc
    have := hd.source_size hh hc
    omega
  have := (strong P E d).mass_sources (weak P E d) strong_weak weak_symm
    (hd.extremes hh.arc) (H.card-1) hs
  have hw : components P E ≤ (weak P E d).blocks.card :=
    Reach.card_le _ (finalWeak P E) (weak_stable le_rfl _)
  have := Nat.mul_le_mul_right (H.card-2) hw
  have hsub : (weak P E d).blocks.card * (H.card-1) =
      (weak P E d).blocks.card * (H.card-2) + (weak P E d).blocks.card := by
    rw [← Nat.mul_succ, show Nat.succ (H.card-2) = H.card-1 by omega]
  have hsum : components P E*(H.card+1) = components P E*(H.card-2) + components P E*3 := by
    rw [← Nat.mul_add, show H.card-2+3 = H.card+1 by omega]
  omega

end PointDiameter

theorem point_cerny_arith {n b h radius : ℕ}
    (hn : 3 ≤ n) (hb : 1 ≤ b) (hbn : b*(h+1) ≤ n) (hh : 1 ≤ h) (hd : radius+b ≤ n) :
    1 + (n-h+1) + (n-h-2) * (radius+1) + (b-1)^2 ≤ (n-1)^2 := by
  have hsum : b * (h+1) = h + 1 + (b-1) * (h+1) := by
    rw [Nat.add_comm (h+1), ← Nat.succ_mul, show (b-1).succ = b by omega]
  have haux := Nat.mul_le_mul_left (b-1) (show 2 ≤ h+1 by omega)
  have hbound := Nat.mul_le_mul_left (n-h-2)
    (show radius+1+(b-1) ≤ n by omega)
  rw [Nat.mul_add] at hbound
  have hsq : (b-1)^2 ≤ (n-h-2) * (b-1) := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hmul := Nat.mul_le_mul_right n (show n-h-2 ≤ n-3 by omega)
  have eq : 1 + n + (n-3) * n = (n-1)^2 := by
    rw [sq, Nat.sub_mul n 1 (n-1),Nat.mul_sub,Nat.mul_one,Nat.one_mul,Nat.sub_mul n 3 n]
    have hnn := Nat.mul_le_mul_right n hn
    omega
  omega

end Orbital
end
