import Mathlib

namespace PEqualNP.Outside.L_lib_2984

def endsOf {m : ℕ} (p : {ij : Fin m × Fin m // ij.1 < ij.2}) : Finset (Fin m) :=
  {p.val.1, p.val.2}

def colorClass {m : ℕ} (ban : Fin m → Fin 3) (c : Fin 3) : Finset (Fin m) :=
  Finset.univ.filter (fun z => ban z = c)

lemma fin3_third_of_ne {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

lemma fin3_pair_exists : ∀ c bu bv : Fin 3, (bu = bv → bu = c) →
    ∃ a b : Fin 3, a ≠ c ∧ b ≠ c ∧ a ≠ b ∧ a ≠ bu ∧ b ≠ bv := by
  decide

lemma fin3_eq_of_ne_two : ∀ c c' x y : Fin 3,
    c' ≠ c → x ≠ y → x ≠ c → y ≠ c → x = c' ∨ y = c' := by
  decide

lemma fin3_other_two (c : Fin 3) :
    ∃ c1 c2 : Fin 3, c1 ≠ c ∧ c2 ≠ c ∧ c1 ≠ c2 ∧ ∀ x : Fin 3, x = c ∨ x = c1 ∨ x = c2 := by
  fin_cases c
  · exact ⟨1, 2, by decide, by decide, by decide, fun x => by fin_cases x <;> simp⟩
  · exact ⟨0, 2, by decide, by decide, by decide, fun x => by fin_cases x <;> simp⟩
  · exact ⟨0, 1, by decide, by decide, by decide, fun x => by fin_cases x <;> simp⟩

lemma sum_colorClass_card {m : ℕ} (ban : Fin m → Fin 3) :
    (colorClass ban 0).card + (colorClass ban 1).card + (colorClass ban 2).card = m := by
  have hpart : (Finset.univ : Finset (Fin m)).card =
      ∑ c : Fin 3, (colorClass ban c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ban) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rfl
  rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at hpart
  exact hpart.symm

lemma sum_colorClass_card_perm {m : ℕ} (ban : Fin m → Fin 3) {c0 c1 c2 : Fin 3}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    (colorClass ban c0).card + (colorClass ban c1).card + (colorClass ban c2).card = m := by
  have h := sum_colorClass_card ban
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> simp_all <;> omega

lemma mkK_of_ne {m : ℕ} {x y : Fin m} (hxy : x ≠ y) :
    ∃ e : {ij : Fin m × Fin m // ij.1 < ij.2}, endsOf e = {x, y} := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨⟨(x, y), hlt⟩, rfl⟩
  · exact ⟨⟨(y, x), hgt⟩, Finset.pair_comm y x⟩

lemma fits_iff {m : ℕ} (hm : 6 ≤ m) (ban : Fin m → Fin 3)
    (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban z) ∧
      ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
        (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    ∃ c : Fin 3, colorClass ban c ⊆ endsOf p ∧ (ban p.val.1 = ban p.val.2 → ban p.val.1 = c) := by
  let u := p.val.1
  let v := p.val.2
  have huv : u ≠ v := ne_of_lt p.property
  constructor
  · rintro ⟨col, hban, hcol⟩
    have hnot_sub : ¬ (Finset.univ : Finset (Fin m)) ⊆ endsOf p := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hle
      have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨z0, _, hz0⟩ := Finset.not_subset.mp hnot_sub
    let c := col z0
    have hcol_out : ∀ z : Fin m, z ∉ endsOf p → col z = c := by
      intro z hz
      by_cases hzz : z = z0
      · rw [hzz]
      · obtain ⟨e, he⟩ := mkK_of_ne hzz
        have hdisj : Disjoint (endsOf e) (endsOf p) := by
          rw [he, Finset.disjoint_left]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hz
          · exact hz0
        have heq := (hcol e).mpr hdisj
        have hmem1 : e.val.1 ∈ ({z, z0} : Finset (Fin m)) := by
          rw [← he]; exact Finset.mem_insert_self _ _
        have hmem2 : e.val.2 ∈ ({z, z0} : Finset (Fin m)) := by
          rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
        rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_e
        · rw [h1, h2] at heq; exact heq
        · rw [h1, h2] at heq; exact heq.symm
        · exact absurd (h1.trans h2.symm) hne_e
    have hcu : col u ≠ c := by
      have huz : u ≠ z0 := fun hEq => hz0 (hEq ▸ Finset.mem_insert_self u {v})
      obtain ⟨e, he⟩ := mkK_of_ne huz
      have hnd : ¬ Disjoint (endsOf e) (endsOf p) := by
        rw [he, Finset.not_disjoint_iff]
        exact ⟨u, Finset.mem_insert_self u {z0}, Finset.mem_insert_self u {v}⟩
      have hne := (hcol e).not.mpr hnd
      have hmem1 : e.val.1 ∈ ({u, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_self _ _
      have hmem2 : e.val.2 ∈ ({u, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_e
      · rw [h1, h2] at hne; exact hne
      · rw [h1, h2] at hne; exact Ne.symm hne
      · exact absurd (h1.trans h2.symm) hne_e
    have hcv : col v ≠ c := by
      have hvz : v ≠ z0 := fun hEq => hz0 (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      obtain ⟨e, he⟩ := mkK_of_ne hvz
      have hnd : ¬ Disjoint (endsOf e) (endsOf p) := by
        rw [he, Finset.not_disjoint_iff]
        exact ⟨v, Finset.mem_insert_self v {z0}, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
      have hne := (hcol e).not.mpr hnd
      have hmem1 : e.val.1 ∈ ({v, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_self _ _
      have hmem2 : e.val.2 ∈ ({v, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_e
      · rw [h1, h2] at hne; exact hne
      · rw [h1, h2] at hne; exact Ne.symm hne
      · exact absurd (h1.trans h2.symm) hne_e
    have hcuv : col u ≠ col v := by
      have hnd : ¬ Disjoint (endsOf p) (endsOf p) := by
        rw [Finset.not_disjoint_iff]
        exact ⟨u, Finset.mem_insert_self u {v}, Finset.mem_insert_self u {v}⟩
      exact (hcol p).not.mpr hnd
    refine ⟨c, ?_, ?_⟩
    · intro z hz
      simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      by_contra hnot
      exact hban z ((hcol_out z hnot).trans hz.symm)
    · intro hbuv
      exact fin3_third_of_ne hcuv hcu hcv (hban u).symm (hbuv ▸ (hban v).symm)
  · rintro ⟨c, hsub, hbuv⟩
    obtain ⟨a, b, hac, hbc, hab, hau, hbv⟩ := fin3_pair_exists c (ban u) (ban v) hbuv
    let col : Fin m → Fin 3 := fun z => if z = u then a else if z = v then b else c
    refine ⟨col, ?_, ?_⟩
    · intro z
      dsimp only [col]
      by_cases hzu : z = u
      · subst hzu; simp [hau]
      · simp only [hzu, ↓reduceIte]
        by_cases hzv : z = v
        · subst hzv; simp [hbv]
        · simp only [hzv, ↓reduceIte]
          intro hcz
          have hmem : z ∈ colorClass ban c := by
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact hcz.symm
          have hin := hsub hmem
          simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at hin
          rcases hin with rfl | rfl
          · exact hzu rfl
          · exact hzv rfl
    · intro e
      have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      have hdisj_iff : Disjoint (endsOf e) (endsOf p) ↔
          e.val.1 ≠ u ∧ e.val.1 ≠ v ∧ e.val.2 ≠ u ∧ e.val.2 ≠ v := by
        rw [Finset.disjoint_left]
        simp only [endsOf, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h
          refine ⟨fun h1 => h (Or.inl rfl) (Or.inl h1),
                  fun h1 => h (Or.inl rfl) (Or.inr h1),
                  fun h2 => h (Or.inr rfl) (Or.inl h2),
                  fun h2 => h (Or.inr rfl) (Or.inr h2)⟩
        · rintro ⟨h1u, h1v, h2u, h2v⟩ x (rfl | rfl) (hx | hx)
          · exact h1u hx
          · exact h1v hx
          · exact h2u hx
          · exact h2v hx
      rw [hdisj_iff]
      dsimp only [col]
      by_cases h1u : e.val.1 = u
      · have h2u : e.val.2 ≠ u := fun h => hne_e (h1u.trans h.symm)
        by_cases h2v : e.val.2 = v
        · simp [h1u, h2v, huv.symm, hab]
        · simp [h1u, h2u, h2v, hac]
      · by_cases h1v : e.val.1 = v
        · have h2v : e.val.2 ≠ v := fun h => hne_e (h1v.trans h.symm)
          by_cases h2u : e.val.2 = u
          · simp [h1v, h2u, huv.symm, hab.symm]
          · simp [h1v, h2u, h2v, huv.symm, hbc]
        · by_cases h2u : e.val.2 = u
          · simp [h1u, h1v, h2u, hac.symm]
          · by_cases h2v : e.val.2 = v
            · simp [h1u, h1v, h2v, huv.symm, hbc.symm]
            · simp [h1u, h1v, h2u, h2v]

lemma main_iff {m : ℕ} (hm : 6 ≤ m) (F : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∃ ban : Fin m → Fin 3, ∀ p ∈ F,
      ∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    (∃ bit : Fin m → Bool, ∀ p ∈ F, bit p.val.1 ≠ bit p.val.2) ∨
    (∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ F, ¬ Disjoint D (endsOf p)) := by
  constructor
  · rintro ⟨ban, hban⟩
    have hfit : ∀ p ∈ F, ∃ c : Fin 3,
        colorClass ban c ⊆ endsOf p ∧ (ban p.val.1 = ban p.val.2 → ban p.val.1 = c) :=
      fun p hp => (fits_iff hm ban p).mp (hban p hp)
    by_cases hempty : ∃ c : Fin 3, (colorClass ban c).card = 0
    · rcases hempty with ⟨c, hc0⟩
      obtain ⟨c1, c2, hc1c, hc2c, hc12, hall3⟩ := fin3_other_two c
      have hsum := sum_colorClass_card_perm ban hc1c.symm hc2c.symm hc12
      rw [hc0, zero_add] at hsum
      have hno_c : ∀ z : Fin m, ban z ≠ c := by
        intro z hzc
        have hmem : z ∈ colorClass ban c := by
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact hzc
        have hpos : 0 < (colorClass ban c).card := Finset.card_pos.mpr ⟨z, hmem⟩
        omega
      by_cases hsmall : ∃ c' : Fin 3, c' ≠ c ∧ 1 ≤ (colorClass ban c').card ∧ (colorClass ban c').card ≤ 2
      · rcases hsmall with ⟨c', hc'ne, hc'1, hc'2⟩
        right
        refine ⟨colorClass ban c', hc'2, fun p hp => ?_⟩
        obtain ⟨cp, hsubp, hbuvp⟩ := hfit p hp
        by_cases hcpc : cp = c
        · have hne_b : ban p.val.1 ≠ ban p.val.2 := fun hEq => hno_c p.val.1 ((hbuvp hEq).trans hcpc)
          have hne_c1 : ban p.val.1 ≠ c := hno_c p.val.1
          have hne_c2 : ban p.val.2 ≠ c := hno_c p.val.2
          have hor : ban p.val.1 = c' ∨ ban p.val.2 = c' :=
            fin3_eq_of_ne_two c c' (ban p.val.1) (ban p.val.2) hc'ne hne_b hne_c1 hne_c2
          rw [Finset.not_disjoint_iff]
          rcases hor with h1 | h2
          · refine ⟨p.val.1, ?_, Finset.mem_insert_self _ _⟩
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1
          · refine ⟨p.val.2, ?_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact h2
        · by_cases hcpc' : cp = c'
          · subst hcpc'
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (colorClass ban cp).card)
            rw [Finset.not_disjoint_iff]
            exact ⟨x, hx, hsubp hx⟩
          · exfalso
            have hbig : 3 ≤ (colorClass ban cp).card := by
              have hsum_p := sum_colorClass_card_perm ban hc'ne.symm (Ne.symm hcpc) (Ne.symm hcpc')
              rw [hc0, zero_add] at hsum_p
              omega
            have hle := Finset.card_le_card hsubp
            have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
            omega
      · left
        refine ⟨fun z => decide (ban z = c1), fun p hp => ?_⟩
        obtain ⟨cp, hsubp, hbuvp⟩ := hfit p hp
        have hcp0 : (colorClass ban cp).card = 0 := by
          have hle := Finset.card_le_card hsubp
          have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
          by_contra hpos
          have hge1 : 1 ≤ (colorClass ban cp).card := by omega
          have hcp_ne : cp ≠ c := fun hEq => by rw [hEq, hc0] at hge1; omega
          exact hsmall ⟨cp, hcp_ne, hge1, by omega⟩
        have hno_cp : ban p.val.1 ≠ cp := by
          intro hEq
          have hmem : p.val.1 ∈ colorClass ban cp := by
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact hEq
          have := Finset.card_pos.mpr ⟨p.val.1, hmem⟩
          omega
        have hne_b : ban p.val.1 ≠ ban p.val.2 := fun hEq => hno_cp (hbuvp hEq)
        have h1 := hall3 (ban p.val.1)
        have h2 := hall3 (ban p.val.2)
        have h1c := hno_c p.val.1
        have h2c := hno_c p.val.2
        rcases h1 with h1 | h1 | h1
        · exact absurd h1 h1c
        · rcases h2 with h2 | h2 | h2
          · exact absurd h2 h2c
          · exact absurd (h1.trans h2.symm) hne_b
          · simp [h1, h2, hc12.symm]
        · rcases h2 with h2 | h2 | h2
          · exact absurd h2 h2c
          · simp [h1, h2, hc12.symm]
          · exact absurd (h1.trans h2.symm) hne_b
    · push Not at hempty
      have hpos_all : ∀ c : Fin 3, 1 ≤ (colorClass ban c).card := fun c => Nat.pos_of_ne_zero (hempty c)
      let Small : Finset (Fin 3) := Finset.univ.filter (fun c => (colorClass ban c).card ≤ 2)
      have hmem_small : ∀ p ∈ F, ∃ c ∈ Small, colorClass ban c ⊆ endsOf p := by
        intro p hp
        obtain ⟨c, hsub, _⟩ := hfit p hp
        have hle := Finset.card_le_card hsub
        have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩, hsub⟩
      by_cases hcard1 : ∃ c0 ∈ Small, (colorClass ban c0).card = 1
      · rcases hcard1 with ⟨c0, hc0S, hc01⟩
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc01
        obtain ⟨c1, c2, hc10, hc20, hc12, hall3⟩ := fin3_other_two c0
        have hsum := sum_colorClass_card_perm ban hc10.symm hc20.symm hc12
        rw [hc01] at hsum
        have hnot_both : ¬ (c1 ∈ Small ∧ c2 ∈ Small) := by
          rintro ⟨h1, h2⟩
          simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
        right
        by_cases hc1S : c1 ∈ Small
        · have hc2nS : c2 ∉ Small := fun h2 => hnot_both ⟨hc1S, h2⟩
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (hpos_all c1)
          refine ⟨{a, b}, Finset.card_le_two, fun p hp => ?_⟩
          obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
          rw [Finset.not_disjoint_iff]
          rcases hall3 cp with rfl | rfl | rfl
          · exact ⟨a, Finset.mem_insert_self a {b}, hsubp (ha.symm ▸ Finset.mem_singleton_self a)⟩
          · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hsubp hb⟩
          · exact absurd hcpS hc2nS
        · by_cases hc2S : c2 ∈ Small
          · obtain ⟨b, hb⟩ := Finset.card_pos.mp (hpos_all c2)
            refine ⟨{a, b}, Finset.card_le_two, fun p hp => ?_⟩
            obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
            rw [Finset.not_disjoint_iff]
            rcases hall3 cp with rfl | rfl | rfl
            · exact ⟨a, Finset.mem_insert_self a {b}, hsubp (ha.symm ▸ Finset.mem_singleton_self a)⟩
            · exact absurd hcpS hc1S
            · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hsubp hb⟩
          · refine ⟨{a}, by simp, fun p hp => ?_⟩
            obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
            rw [Finset.not_disjoint_iff]
            rcases hall3 cp with rfl | rfl | rfl
            · exact ⟨a, Finset.mem_singleton_self a, hsubp (ha.symm ▸ Finset.mem_singleton_self a)⟩
            · exact absurd hcpS hc1S
            · exact absurd hcpS hc2S
      · push Not at hcard1
        have hall2 : ∀ c ∈ Small, (colorClass ban c).card = 2 := by
          intro c hc
          have h1 := hpos_all c
          have h2 : (colorClass ban c).card ≤ 2 := (Finset.mem_filter.mp hc).2
          have hne1 := hcard1 c hc
          omega
        left
        let rep : Fin 3 → Fin m := fun c => Classical.choose (Finset.card_pos.mp (hpos_all c))
        have hrep_mem : ∀ c : Fin 3, rep c ∈ colorClass ban c :=
          fun c => Classical.choose_spec (Finset.card_pos.mp (hpos_all c))
        have hrep_ban : ∀ c : Fin 3, ban (rep c) = c := fun c =>
          (Finset.mem_filter.mp (hrep_mem c)).2
        refine ⟨fun z => decide (z = rep (ban z)), fun p hp => ?_⟩
        obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
        have hcard_p : (endsOf p).card = 2 := Finset.card_pair (ne_of_lt p.property)
        have hEq_set : colorClass ban cp = endsOf p :=
          Finset.eq_of_subset_of_card_le hsubp (by rw [hcard_p, hall2 cp hcpS])
        have h1_mem : p.val.1 ∈ colorClass ban cp := hEq_set.symm ▸ Finset.mem_insert_self _ _
        have h2_mem : p.val.2 ∈ colorClass ban cp :=
          hEq_set.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hb1 : ban p.val.1 = cp := (Finset.mem_filter.mp h1_mem).2
        have hb2 : ban p.val.2 = cp := (Finset.mem_filter.mp h2_mem).2
        have hrep_in : rep cp ∈ endsOf p := hEq_set ▸ hrep_mem cp
        simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at hrep_in
        have hne_p : p.val.1 ≠ p.val.2 := ne_of_lt p.property
        rcases hrep_in with h1 | h2
        · dsimp only; rw [hb1, hb2, h1]; simp [hne_p.symm]
        · dsimp only; rw [hb1, hb2, h2]; simp [hne_p]
  · rintro (⟨bit, hbit⟩ | ⟨D, hDcard, hDhit⟩)
    · let ban : Fin m → Fin 3 := fun z => if bit z then 0 else 1
      refine ⟨ban, fun p hp => (fits_iff hm ban p).mpr ⟨2, ?_, ?_⟩⟩
      · intro z hz
        simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
        cases hbz : bit z <;> simp [hbz] at hz
      · intro hEq
        exfalso
        have hne := hbit p hp
        dsimp only [ban] at hEq
        cases h1 : bit p.val.1 <;> cases h2 : bit p.val.2 <;> simp_all
    · have hcases : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have hD0 : D = ∅ := Finset.card_eq_zero.mp h0
        refine ⟨fun _ => 0, fun p hp => ?_⟩
        exfalso
        have := hDhit p hp
        rw [hD0] at this
        exact this (Finset.disjoint_empty_left _)
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        let ban : Fin m → Fin 3 := fun z => if z = a then 0 else 1
        refine ⟨ban, fun p hp => (fits_iff hm ban p).mpr ⟨0, ?_, ?_⟩⟩
        · have ha_in : a ∈ endsOf p := by
            have hnd := hDhit p hp
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨x, hx1, hx2⟩
            rw [Finset.mem_singleton.mp hx1] at hx2
            exact hx2
          intro z hz
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
          by_cases hza : z = a
          · exact hza ▸ ha_in
          · simp [hza] at hz
        · intro hEq
          have ha_in : a ∈ endsOf p := by
            have hnd := hDhit p hp
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨x, hx1, hx2⟩
            rw [Finset.mem_singleton.mp hx1] at hx2
            exact hx2
          simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at ha_in
          have hne_p : p.val.1 ≠ p.val.2 := ne_of_lt p.property
          dsimp only [ban] at hEq
          rcases ha_in with h1a | h2a
          · have h2ne : p.val.2 ≠ a := fun h => hne_p (h1a.symm.trans h.symm)
            rw [← h1a] at hEq; simp [h2ne] at hEq
          · have h1ne : p.val.1 ≠ a := fun h => hne_p (h.trans h2a)
            rw [← h2a] at hEq; simp [h1ne] at hEq
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
        let ban : Fin m → Fin 3 := fun z => if z = a then 0 else if z = b then 1 else 2
        refine ⟨ban, fun p hp => (fits_iff hm ban p).mpr ?_⟩
        have hhit : a ∈ endsOf p ∨ b ∈ endsOf p := by
          have hnd := hDhit p hp
          rw [Finset.not_disjoint_iff] at hnd
          rcases hnd with ⟨x, hx1, hx2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with rfl | rfl
          · exact Or.inl hx2
          · exact Or.inr hx2
        have hne_p : p.val.1 ≠ p.val.2 := ne_of_lt p.property
        rcases hhit with ha_in | hb_in
        · refine ⟨0, ?_, ?_⟩
          · intro z hz
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
            by_cases hza : z = a
            · exact hza ▸ ha_in
            · by_cases hzb : z = b
              · simp [hzb, hab.symm] at hz
              · simp [hza, hzb] at hz
          · intro hEq
            simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at ha_in
            dsimp only [ban] at hEq
            rcases ha_in with h1a | h2a
            · have h2ne : p.val.2 ≠ a := fun h => hne_p (h1a.symm.trans h.symm)
              rw [← h1a] at hEq
              by_cases h2b : p.val.2 = b
              · simp [h2b, hab.symm] at hEq
              · simp [h2ne, h2b] at hEq
            · have h1ne : p.val.1 ≠ a := fun h => hne_p (h.trans h2a)
              rw [← h2a] at hEq
              by_cases h1b : p.val.1 = b
              · simp [h1b, hab.symm] at hEq
              · simp [h1ne, h1b] at hEq
        · refine ⟨1, ?_, ?_⟩
          · intro z hz
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
            by_cases hza : z = a
            · simp [hza] at hz
            · by_cases hzb : z = b
              · exact hzb ▸ hb_in
              · simp [hza, hzb] at hz
          · intro hEq
            simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at hb_in
            dsimp only [ban] at hEq
            rcases hb_in with h1b | h2b
            · have h2ne : p.val.2 ≠ b := fun h => hne_p (h1b.symm.trans h.symm)
              rw [← h1b] at hEq
              by_cases h2a : p.val.2 = a
              · simp [hab.symm, h2a] at hEq
              · simp [hab.symm, h2a, h2ne] at hEq
            · have h1ne : p.val.1 ≠ b := fun h => hne_p (h.trans h2b)
              rw [← h2b] at hEq
              by_cases h1a : p.val.1 = a
              · simp [hab.symm, h1a] at hEq
              · simp [hab.symm, h1a, h1ne] at hEq


lemma dite_t {α : Type*} {P : Prop} {d : Decidable P} {t : P → α} {e : ¬P → α} (h : P) :
    @dite α P d t e = t h := by
  cases d with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

lemma dite_f {α : Type*} {P : Prop} {d : Decidable P} {t : P → α} {e : ¬P → α} (h : ¬P) :
    @dite α P d t e = e h := by
  cases d with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

lemma exists_testBit_ne_lt_two_pow : ∀ k a b : ℕ, a < 2 ^ k → b < 2 ^ k → a ≠ b →
    ∃ r : Fin k, a.testBit r.val ≠ b.testBit r.val := by
  intro k
  induction k with
  | zero =>
      intro a b ha hb hne
      simp at ha hb
      omega
  | succ k ih =>
      intro a b ha hb hne
      by_cases h0 : a.testBit 0 ≠ b.testBit 0
      · exact ⟨⟨0, Nat.succ_pos k⟩, h0⟩
      · push Not at h0
        have hmod : a % 2 = b % 2 := by
          have ha0 := Nat.testBit_zero a
          have hb0 := Nat.testBit_zero b
          rw [ha0, hb0] at h0
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp_all
        have hdiv_ne : a / 2 ≠ b / 2 := by omega
        have ha_div : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
        have hb_div : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
        obtain ⟨r, hr⟩ := ih (a / 2) (b / 2) ha_div hb_div hdiv_ne
        refine ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, ?_⟩
        dsimp only
        rw [Nat.testBit_succ, Nat.testBit_succ]
        exact hr

lemma partition_finset_pairs {α : Type*} [DecidableEq α] :
    ∀ (s : ℕ) (D : Finset α), D.card ≤ 2 * s →
      ∃ P : Fin s → Finset α, (∀ j, (P j).card ≤ 2) ∧ ∀ x ∈ D, ∃ j : Fin s, x ∈ P j := by
  intro s
  induction s with
  | zero =>
      intro D hD
      have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun x hx => ?_⟩
      rw [hD0] at hx; exact absurd hx (Finset.notMem_empty x)
  | succ s ih =>
      intro D hD
      by_cases hle2 : D.card ≤ 2
      · refine ⟨fun j => if j.val = 0 then D else ∅, ?_, ?_⟩
        · intro j
          by_cases h0 : j.val = 0
          · simp [h0, hle2]
          · simp [h0]
        · intro x hx
          exact ⟨⟨0, Nat.succ_pos s⟩, by simp [hx]⟩
      · have hpos1 : 0 < D.card := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos1
        let D1 := D.erase a
        have hpos2 : 0 < D1.card := by rw [Finset.card_erase_of_mem ha]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos2
        let D2 := D1.erase b
        have hD2_card : D2.card ≤ 2 * s := by
          rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
        obtain ⟨P', hP'card, hP'cov⟩ := ih D2 hD2_card
        refine ⟨fun j => if hlt : j.val < s then P' ⟨j.val, hlt⟩ else {a, b}, ?_, ?_⟩
        · intro j
          dsimp only
          by_cases hlt : j.val < s
          · rw [dite_t hlt]; exact hP'card ⟨j.val, hlt⟩
          · rw [dite_f hlt]; exact Finset.card_le_two
        · intro x hx
          by_cases hxa : x = a
          · refine ⟨⟨s, Nat.lt_succ_self s⟩, ?_⟩
            dsimp only
            have hnot : ¬ (s < s) := Nat.lt_irrefl s
            rw [dite_f hnot, hxa]; exact Finset.mem_insert_self a {b}
          · by_cases hxb : x = b
            · refine ⟨⟨s, Nat.lt_succ_self s⟩, ?_⟩
              dsimp only
              have hnot : ¬ (s < s) := Nat.lt_irrefl s
              rw [dite_f hnot, hxb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            · have hx2 : x ∈ D2 := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
              obtain ⟨j, hj⟩ := hP'cov x hx2
              refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
              dsimp only
              rw [dite_t j.isLt]
              exact hj

lemma main_2980 {m t : ℕ} (hm : 6 ≤ m) (F : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∃ ban : Fin t → Fin m → Fin 3, ∀ p ∈ F, ∃ j : Fin t,
      ∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban j z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    ∃ s ≤ t, ∃ D : Finset (Fin m), D.card ≤ 2 * s ∧
      ∃ code : Fin m → Fin (2 ^ (t - s)), ∀ p ∈ F, Disjoint D (endsOf p) →
        code p.val.1 ≠ code p.val.2 := by
  classical
  constructor
  · rintro ⟨ban, hban⟩
    let fitsB : (Fin m → Fin 3) → {ij : Fin m × Fin m // ij.1 < ij.2} → Prop :=
      fun b p => ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))
    let Fj : Fin t → Finset {ij : Fin m × Fin m // ij.1 < ij.2} :=
      fun j => F.filter (fun p => fitsB (ban j) p)
    have hsplit : ∀ j : Fin t,
        (∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2) ∨
        (∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint D (endsOf p)) := by
      intro j
      apply (main_iff hm (Fj j)).mp
      refine ⟨ban j, fun p hp => ?_⟩
      exact (Finset.mem_filter.mp hp).2
    let S : Finset (Fin t) := Finset.univ.filter (fun j =>
      ¬ ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2)
    let R : Finset (Fin t) := Finset.univ \ S
    let s := S.card
    have hs_le : s ≤ t := by
      calc s = S.card := rfl
        _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_card (Finset.subset_univ S)
        _ = t := by rw [Finset.card_univ, Fintype.card_fin]
    have hR_card : R.card = t - s := by
      have hdisj : Disjoint S R := disjoint_sdiff_self_right
      have hunion : S ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at htot
      omega
    let Dj : Fin t → Finset (Fin m) := fun j =>
      if h : ∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint D (endsOf p) then
        Classical.choose h
      else ∅
    have hDj : ∀ j ∈ S, (Dj j).card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint (Dj j) (endsOf p) := by
      intro j hj
      have hnb : ¬ ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2 :=
        (Finset.mem_filter.mp hj).2
      have hex : ∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint D (endsOf p) :=
        (hsplit j).resolve_left hnb
      dsimp only [Dj]
      rw [dite_t hex]
      exact Classical.choose_spec hex
    let D : Finset (Fin m) := S.biUnion Dj
    have hD_card : D.card ≤ 2 * s := by
      calc D.card ≤ ∑ j ∈ S, (Dj j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ S, 2 := Finset.sum_le_sum fun j hj => (hDj j hj).1
        _ = 2 * s := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    let bitj : Fin t → Fin m → Bool := fun j =>
      if h : ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2 then
        Classical.choose h
      else fun _ => false
    have hbitj : ∀ j ∈ R, ∀ p ∈ Fj j, bitj j p.val.1 ≠ bitj j p.val.2 := by
      intro j hj
      have hnotS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      have hex : ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2 := by
        by_contra hnb
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnb⟩)
      dsimp only [bitj]
      rw [dite_t hex]
      exact Classical.choose_spec hex
    let eR : Fin (t - s) ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])).symm
    let ePow : (Fin (t - s) → Bool) ≃ Fin (2 ^ (t - s)) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
    let code : Fin m → Fin (2 ^ (t - s)) := fun z =>
      ePow (fun idx => bitj (eR idx).val z)
    refine ⟨s, hs_le, D, hD_card, code, fun p hp hdisj => ?_⟩
    obtain ⟨j, hj⟩ := hban p hp
    have hpFj : p ∈ Fj j := Finset.mem_filter.mpr ⟨hp, hj⟩
    have hjR : j ∈ R := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ j, fun hjS => ?_⟩
      have hnd := (hDj j hjS).2 p hpFj
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨x, hxDj, hxp⟩
      exact Finset.disjoint_left.mp hdisj (Finset.mem_biUnion.mpr ⟨j, hjS, hxDj⟩) hxp
    intro hcodeEq
    have hvecEq : (fun idx => bitj (eR idx).val p.val.1) = (fun idx => bitj (eR idx).val p.val.2) :=
      ePow.injective hcodeEq
    let idx0 : Fin (t - s) := eR.symm ⟨j, hjR⟩
    have hbitEq := congrFun hvecEq idx0
    have heR0 : (eR idx0).val = j := congrArg Subtype.val (Equiv.apply_symm_apply eR ⟨j, hjR⟩)
    rw [heR0] at hbitEq
    exact hbitj j hjR p hpFj hbitEq
  · rintro ⟨s, hs_le, D, hD_card, code, hcode⟩
    obtain ⟨P, hPcard, hPcov⟩ := partition_finset_pairs s D hD_card
    have hban_cov : ∀ j : Fin s, ∃ b : Fin m → Fin 3,
        ∀ p ∈ F.filter (fun p => ¬ Disjoint (P j) (endsOf p)),
          ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
            ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
              (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)) := by
      intro j
      apply (main_iff hm _).mpr
      right
      exact ⟨P j, hPcard j, fun p hp => (Finset.mem_filter.mp hp).2⟩
    have hban_bit : ∀ r : Fin (t - s), ∃ b : Fin m → Fin 3,
        ∀ p ∈ F.filter (fun p => (code p.val.1).val.testBit r.val ≠ (code p.val.2).val.testBit r.val),
          ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
            ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
              (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)) := by
      intro r
      apply (main_iff hm _).mpr
      left
      exact ⟨fun z => (code z).val.testBit r.val, fun p hp => (Finset.mem_filter.mp hp).2⟩
    let ban : Fin t → Fin m → Fin 3 := fun j =>
      if hlt : j.val < s then Classical.choose (hban_cov ⟨j.val, hlt⟩)
      else Classical.choose (hban_bit ⟨j.val - s, by omega⟩)
    refine ⟨ban, fun p hp => ?_⟩
    by_cases hdisj : Disjoint D (endsOf p)
    · have hne : (code p.val.1).val ≠ (code p.val.2).val :=
        fun h => hcode p hp hdisj (Fin.ext h)
      obtain ⟨r, hr⟩ := exists_testBit_ne_lt_two_pow (t - s)
        (code p.val.1).val (code p.val.2).val (code p.val.1).isLt (code p.val.2).isLt hne
      let j : Fin t := ⟨s + r.val, by omega⟩
      refine ⟨j, ?_⟩
      dsimp only [ban]
      have hnot : ¬ (j.val < s) := by dsimp only [j]; omega
      rw [dite_f hnot]
      have hr' : (code p.val.1).val.testBit (j.val - s) ≠ (code p.val.2).val.testBit (j.val - s) := by
        have hval : j.val - s = r.val := by dsimp only [j]; omega
        rw [hval]; exact hr
      exact Classical.choose_spec (hban_bit ⟨j.val - s, by omega⟩) p (Finset.mem_filter.mpr ⟨hp, hr'⟩)
    · rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨x, hxD, hxp⟩
      obtain ⟨j0, hj0⟩ := hPcov x hxD
      let j : Fin t := ⟨j0.val, by omega⟩
      refine ⟨j, ?_⟩
      dsimp only [ban]
      have hlt : j.val < s := j0.isLt
      rw [dite_t hlt]
      have hjEq : (⟨j.val, hlt⟩ : Fin s) = j0 := Fin.ext rfl
      rw [hjEq]
      have hnd : ¬ Disjoint (P j0) (endsOf p) := Finset.not_disjoint_iff.mpr ⟨x, hj0, hxp⟩
      exact Classical.choose_spec (hban_cov j0) p (Finset.mem_filter.mpr ⟨hp, hnd⟩)

lemma main_2982 {m q t : ℕ} (hm : 6 ≤ m) (ht : 1 ≤ t)
    (H F : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∃ (ask : Fin q → Finset (Fin q) → Finset {ij : Fin m × Fin m // ij.1 < ij.2})
        (menu : Finset (Fin q) → Fin t → Fin m → Fin 3),
      (∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1) ∧
      ∀ p ∈ F, ∀ A : Finset (Fin q),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)),
          ¬ Disjoint (endsOf e) (endsOf p)) →
        ∃ j : Fin t, ∃ col : Fin m → Fin 3, (∀ z, col z ≠ menu A j z) ∧
          ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
            (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    ∃ Q ⊆ H, Q.card ≤ q ∧ ∃ s ≤ t, ∃ D : Finset (Fin m), D.card ≤ 2 * s ∧
      ∃ code : Fin m → Fin (2 ^ (t - s)), ∀ p ∈ F,
        Disjoint (endsOf p) (D ∪ Q.biUnion endsOf) → code p.val.1 ≠ code p.val.2 := by
  constructor
  · rintro ⟨ask, menu, hask, hcov⟩
    let Q : Finset {ij : Fin m × Fin m // ij.1 < ij.2} :=
      Finset.univ.biUnion (fun i : Fin q => ask i ∅)
    have hQH : Q ⊆ H := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
      exact (hask i ∅).1 hi
    have hQcard : Q.card ≤ q := by
      calc Q.card ≤ ∑ i : Fin q, (ask i ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin q, 1 := Finset.sum_le_sum (fun i _ => (hask i ∅).2)
        _ = q := by simp
    let F' := F.filter (fun p => Disjoint (endsOf p) (Q.biUnion endsOf))
    have hF' : ∀ p ∈ F', ∃ j : Fin t,
        ∃ col : Fin m → Fin 3, (∀ z, col z ≠ menu ∅ j z) ∧
          ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
            (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)) := by
      intro p hp
      have hpF : p ∈ F := (Finset.mem_filter.mp hp).1
      have hdisjQ : Disjoint (endsOf p) (Q.biUnion endsOf) := (Finset.mem_filter.mp hp).2
      apply hcov p hpF ∅
      intro i
      constructor
      · intro hi; exact False.elim (Finset.notMem_empty i hi)
      · rintro ⟨e, he, hnd⟩
        have hfilt : (∅ : Finset (Fin q)).filter (fun j => j < i) = ∅ := by simp
        rw [hfilt] at he
        have heQ : e ∈ Q := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, he⟩
        have hsub : endsOf e ⊆ Q.biUnion endsOf := Finset.subset_biUnion_of_mem endsOf heQ
        exact False.elim (hnd (Disjoint.mono_left hsub hdisjQ.symm))
    obtain ⟨s, hs, D, hDcard, code, hcode⟩ := (main_2980 hm F').mp ⟨menu ∅, hF'⟩
    refine ⟨Q, hQH, hQcard, s, hs, D, hDcard, code, fun p hpF hdisj => ?_⟩
    have hD : Disjoint (endsOf p) D := (Finset.disjoint_union_right.mp hdisj).1
    have hQ : Disjoint (endsOf p) (Q.biUnion endsOf) := (Finset.disjoint_union_right.mp hdisj).2
    exact hcode p (Finset.mem_filter.mpr ⟨hpF, hQ⟩) hD.symm
  · rintro ⟨Q, hQH, hQcard, s, hs, D, hDcard, code, hcode⟩
    let eQ : Fin Q.card ≃ Q := (Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm
    let ask : Fin q → Finset (Fin q) → Finset {ij : Fin m × Fin m // ij.1 < ij.2} :=
      fun i _ => if hlt : i.val < Q.card then {(eQ ⟨i.val, hlt⟩).val} else ∅
    have hask : ∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1 := by
      intro i _
      dsimp only [ask]
      by_cases hlt : i.val < Q.card
      · rw [dite_t hlt]
        exact ⟨Finset.singleton_subset_iff.mpr (hQH (eQ ⟨i.val, hlt⟩).property), by simp⟩
      · rw [dite_f hlt]
        exact ⟨Finset.empty_subset H, by simp⟩
    let F0 := F.filter (fun p => Disjoint (endsOf p) (Q.biUnion endsOf))
    have hcode0 : ∀ p ∈ F0, Disjoint D (endsOf p) → code p.val.1 ≠ code p.val.2 := by
      intro p hp hD
      have hpF : p ∈ F := (Finset.mem_filter.mp hp).1
      have hQ : Disjoint (endsOf p) (Q.biUnion endsOf) := (Finset.mem_filter.mp hp).2
      exact hcode p hpF (Finset.disjoint_union_right.mpr ⟨hD.symm, hQ⟩)
    obtain ⟨menu0, hmenu0⟩ := (main_2980 hm F0).mpr ⟨s, hs, D, hDcard, code, hcode0⟩
    have hban_idx : ∀ i : Fin q, ∃ b : Fin m → Fin 3,
        ∀ e ∈ ask i ∅, ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2},
          ¬ Disjoint (endsOf e) (endsOf p) →
          ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
            ∀ e' : {ij : Fin m × Fin m // ij.1 < ij.2},
              (col e'.val.1 = col e'.val.2 ↔ Disjoint (endsOf e') (endsOf p)) := by
      intro i
      by_cases hlt : i.val < Q.card
      · let e0 := (eQ ⟨i.val, hlt⟩).val
        obtain ⟨b, hb⟩ :=
          (main_iff hm (Finset.univ.filter (fun p => ¬ Disjoint (endsOf e0) (endsOf p)))).mpr
            (Or.inr ⟨endsOf e0, Finset.card_le_two, fun p hp => (Finset.mem_filter.mp hp).2⟩)
        refine ⟨b, fun e he p hnd => ?_⟩
        dsimp only [ask] at he
        rw [dite_t hlt] at he
        rw [Finset.mem_singleton.mp he] at hnd
        exact hb p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnd⟩)
      · refine ⟨fun _ => 0, fun e he => ?_⟩
        dsimp only [ask] at he
        rw [dite_f hlt] at he
        exact False.elim (Finset.notMem_empty e he)
    let menu : Finset (Fin q) → Fin t → Fin m → Fin 3 := fun A =>
      if hne : A.Nonempty then fun _ => Classical.choose (hban_idx (Classical.choose hne))
      else menu0
    refine ⟨ask, menu, hask, fun p hpF A hA => ?_⟩
    by_cases hne : A.Nonempty
    · let i0 : Fin q := Classical.choose hne
      have hi0 : i0 ∈ A := Classical.choose_spec hne
      obtain ⟨e, he, hnd⟩ := (hA i0).mp hi0
      refine ⟨⟨0, by omega⟩, ?_⟩
      dsimp only [menu]
      rw [dite_t hne]
      exact Classical.choose_spec (hban_idx i0) e he p hnd
    · have hdisjQ : Disjoint (endsOf p) (Q.biUnion endsOf) := by
        rw [Finset.disjoint_left]
        intro v hvp hvQ
        rcases Finset.mem_biUnion.mp hvQ with ⟨e, heQ, hve⟩
        have hnd : ¬ Disjoint (endsOf e) (endsOf p) :=
          Finset.not_disjoint_iff.mpr ⟨v, hve, hvp⟩
        let k : Fin Q.card := eQ.symm ⟨e, heQ⟩
        let i : Fin q := ⟨k.val, lt_of_lt_of_le k.isLt hQcard⟩
        have he_ask : e ∈ ask i (A.filter (fun j => j < i)) := by
          dsimp only [ask]
          have hlt : i.val < Q.card := k.isLt
          rw [dite_t hlt]
          have heq : (eQ ⟨i.val, hlt⟩).val = e := by
            have hk : (⟨i.val, hlt⟩ : Fin Q.card) = k := Fin.ext rfl
            rw [hk]
            exact congrArg Subtype.val (eQ.apply_symm_apply ⟨e, heQ⟩)
          rw [heq]
          exact Finset.mem_singleton_self e
        have hiA : i ∈ A := (hA i).mpr ⟨e, he_ask, hnd⟩
        exact hne ⟨i, hiA⟩
      have hpF0 : p ∈ F0 := Finset.mem_filter.mpr ⟨hpF, hdisjQ⟩
      obtain ⟨j, hj⟩ := hmenu0 p hpF0
      refine ⟨j, ?_⟩
      dsimp only [menu]
      rw [dite_f hne]
      exact hj

lemma two_mul_add_two_pow_le_two_pow (s r : ℕ) (hr : 1 ≤ r) :
    2 * s + 2 ^ r ≤ 2 ^ (s + r) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hpow : 2 ≤ 2 ^ (s + r) := by
      have h1 : 1 ≤ s + r := by omega
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (s + r) := Nat.pow_le_pow_right (by omega) h1
    have hstep : 2 ^ (s + 1 + r) = 2 ^ (s + r) + 2 ^ (s + r) := by
      rw [show s + 1 + r = (s + r) + 1 by omega, pow_succ, mul_two]
    omega

lemma two_mul_add_two_pow_le_max (t s : ℕ) (hs : s ≤ t) :
    2 * s + 2 ^ (t - s) ≤ max (2 ^ t) (2 * t + 1) := by
  by_cases hst : s = t
  · subst hst; simp
  · have hr : 1 ≤ t - s := by omega
    have h1 := two_mul_add_two_pow_le_two_pow s (t - s) hr
    rw [show s + (t - s) = t by omega] at h1
    exact le_trans h1 (le_max_left _ _)

lemma card_endsOf {m : ℕ} (e : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (endsOf e).card = 2 := by
  dsimp only [endsOf]
  exact Finset.card_pair (ne_of_lt e.property)

lemma exists_matching_add_card {m : ℕ} (Q : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) :
    ∃ N ⊆ Q, (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint (endsOf e) (endsOf f)) ∧
      (Q.biUnion endsOf).card ≤ Q.card + N.card := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
  | @insert e Q' he ih =>
    obtain ⟨N', hN'sub, hN'match, hN'card⟩ := ih
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem he]
    by_cases hdisj : Disjoint (endsOf e) (Q'.biUnion endsOf)
    · refine ⟨insert e N', Finset.insert_subset_insert e hN'sub, ?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact False.elim (hab rfl)
          · exact Disjoint.mono_right (Finset.subset_biUnion_of_mem endsOf (hN'sub hb')) hdisj
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem endsOf (hN'sub ha')) hdisj).symm
          · exact hN'match a ha' b hb' hab
      · have heN' : e ∉ N' := fun h => he (hN'sub h)
        rw [Finset.card_insert_of_notMem heN']
        have hun : (endsOf e ∪ Q'.biUnion endsOf).card ≤
            (endsOf e).card + (Q'.biUnion endsOf).card := Finset.card_union_le _ _
        have he2 : (endsOf e).card = 2 := card_endsOf e
        omega
    · refine ⟨N', hN'sub.trans (Finset.subset_insert e Q'), hN'match, ?_⟩
      rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨v, hve, hvQ'⟩
      have hinter : 1 ≤ (endsOf e ∩ Q'.biUnion endsOf).card :=
        Finset.one_le_card.mpr ⟨v, Finset.mem_inter.mpr ⟨hve, hvQ'⟩⟩
      have hadd := Finset.card_union_add_card_inter (endsOf e) (Q'.biUnion endsOf)
      have he2 : (endsOf e).card = 2 := card_endsOf e
      omega

lemma card_biUnion_ends_le {m q : ℕ}
    (H M Q : Finset {ij : Fin m × Fin m // ij.1 < ij.2})
    (hMmax : ∀ N ⊆ H, (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint (endsOf e) (endsOf f)) →
      N.card ≤ M.card)
    (hQH : Q ⊆ H) (hQcard : Q.card ≤ q) :
    (Q.biUnion endsOf).card ≤ min (H.biUnion endsOf).card (min (2 * q) (q + M.card)) := by
  refine le_min ?_ (le_min ?_ ?_)
  · exact Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left endsOf hQH)
  · calc (Q.biUnion endsOf).card ≤ ∑ e ∈ Q, (endsOf e).card := Finset.card_biUnion_le
      _ = ∑ _e ∈ Q, 2 := Finset.sum_congr rfl (fun e _ => card_endsOf e)
      _ = Q.card * 2 := by simp
      _ ≤ 2 * q := by omega
  · obtain ⟨N, hNQ, hNmatch, hNcard⟩ := exists_matching_add_card Q
    have hNM : N.card ≤ M.card := hMmax N (hNQ.trans hQH) hNmatch
    omega

lemma card_biUnion_matching {m : ℕ}
    (N : Finset {ij : Fin m × Fin m // ij.1 < ij.2})
    (hNmatch : ∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint (endsOf e) (endsOf f)) :
    (N.biUnion endsOf).card = 2 * N.card := by
  rw [Finset.card_biUnion (fun e he f hf hef => hNmatch e he f hf hef)]
  rw [Finset.sum_congr rfl (fun e _ => card_endsOf e)]
  simp [mul_comm]

lemma exists_Q_step {m : ℕ}
    (H M : Finset {ij : Fin m × Fin m // ij.1 < ij.2})
    (hMH : M ⊆ H)
    (hMmatch : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (endsOf e) (endsOf f)) :
    ∀ k : ℕ, ∃ Q ⊆ H, Q.card ≤ M.card + k ∧
      min (H.biUnion endsOf).card (2 * M.card + k) ≤ (Q.biUnion endsOf).card := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨M, hMH, by omega, ?_⟩
    rw [card_biUnion_matching M hMmatch]
    exact min_le_right _ _
  | succ k ih =>
    obtain ⟨Q, hQH, hQcard, hQcov⟩ := ih
    by_cases hfull : (H.biUnion endsOf).card ≤ (Q.biUnion endsOf).card
    · exact ⟨Q, hQH, by omega, le_trans (min_le_left _ _) hfull⟩
    · have hsub : Q.biUnion endsOf ⊆ H.biUnion endsOf :=
        Finset.biUnion_subset_biUnion_of_subset_left endsOf hQH
      have hlt : (Q.biUnion endsOf).card < (H.biUnion endsOf).card := by omega
      obtain ⟨v, hvH, hvQ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rcases Finset.mem_biUnion.mp hvH with ⟨e, heH, hve⟩
      have heQ : e ∉ Q := fun h => hvQ (Finset.mem_biUnion.mpr ⟨e, h, hve⟩)
      refine ⟨insert e Q, Finset.insert_subset heH hQH, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem heQ]; omega
      · have hss : Q.biUnion endsOf ⊂ (insert e Q).biUnion endsOf := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.biUnion_subset_biUnion_of_subset_left endsOf (Finset.subset_insert e Q), ?_⟩
          intro heq
          have hvIn : v ∈ (insert e Q).biUnion endsOf :=
            Finset.mem_biUnion.mpr ⟨e, Finset.mem_insert_self e Q, hve⟩
          rw [← heq] at hvIn
          exact hvQ hvIn
        have hlt2 : (Q.biUnion endsOf).card < ((insert e Q).biUnion endsOf).card :=
          Finset.card_lt_card hss
        have hge : 2 * M.card + k ≤ (Q.biUnion endsOf).card := by
          have := hQcov
          omega
        exact le_trans (min_le_right _ _) (by omega)

lemma exists_Q_large_biUnion {m q : ℕ}
    (H M : Finset {ij : Fin m × Fin m // ij.1 < ij.2})
    (hMH : M ⊆ H)
    (hMmatch : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (endsOf e) (endsOf f)) :
    ∃ Q ⊆ H, Q.card ≤ q ∧
      min (H.biUnion endsOf).card (min (2 * q) (q + M.card)) ≤ (Q.biUnion endsOf).card := by
  by_cases hqM : q ≤ M.card
  · obtain ⟨Q, hQM, hQcard⟩ := Finset.exists_subset_card_eq hqM
    have hQmatch : ∀ e ∈ Q, ∀ f ∈ Q, e ≠ f → Disjoint (endsOf e) (endsOf f) :=
      fun e he f hf hef => hMmatch e (hQM he) f (hQM hf) hef
    refine ⟨Q, hQM.trans hMH, by omega, ?_⟩
    rw [card_biUnion_matching Q hQmatch, hQcard]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  · obtain ⟨Q, hQH, hQcard, hQcov⟩ := exists_Q_step H M hMH hMmatch (q - M.card)
    refine ⟨Q, hQH, by omega, ?_⟩
    have heq : 2 * M.card + (q - M.card) = q + M.card := by omega
    rw [heq] at hQcov
    have hmin : min (H.biUnion endsOf).card (min (2 * q) (q + M.card)) ≤
        min (H.biUnion endsOf).card (q + M.card) :=
      min_le_min_left _ (min_le_right _ _)
    exact le_trans hmin hQcov

lemma main_2984 {m q t : ℕ} (hm : 6 ≤ m) (ht : 1 ≤ t)
    (H M : Finset {ij : Fin m × Fin m // ij.1 < ij.2})
    (hMH : M ⊆ H)
    (hMmatch : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (endsOf e) (endsOf f))
    (hMmax : ∀ N ⊆ H, (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint (endsOf e) (endsOf f)) →
      N.card ≤ M.card) :
    (∃ (ask : Fin q → Finset (Fin q) → Finset {ij : Fin m × Fin m // ij.1 < ij.2})
        (menu : Finset (Fin q) → Fin t → Fin m → Fin 3),
      (∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1) ∧
      ∀ p ∈ (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}), ∀ A : Finset (Fin q),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)),
          ¬ Disjoint (endsOf e) (endsOf p)) →
        ∃ j : Fin t, ∃ col : Fin m → Fin 3, (∀ z, col z ≠ menu A j z) ∧
          ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
            (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    m ≤ max (2 ^ t) (2 * t + 1) +
      min (H.biUnion endsOf).card (min (2 * q) (q + M.card)) := by
  rw [main_2982 hm ht H Finset.univ]
  constructor
  · rintro ⟨Q, hQH, hQcard, s, hs, D, hDcard, code, hcode⟩
    let X : Finset (Fin m) := D ∪ Q.biUnion endsOf
    let U : Finset (Fin m) := Finset.univ \ X
    have hinj : Set.InjOn code (U : Set (Fin m)) := by
      intro x hx y hy hxy
      by_contra hne
      have hxNot : x ∉ X := (Finset.mem_sdiff.mp hx).2
      have hyNot : y ∉ X := (Finset.mem_sdiff.mp hy).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let p : {ij : Fin m × Fin m // ij.1 < ij.2} := ⟨(x, y), hlt⟩
        have hdisj : Disjoint (endsOf p) X := by
          rw [Finset.disjoint_left]
          intro v hvp hvX
          dsimp only [endsOf, p] at hvp
          rcases Finset.mem_insert.mp hvp with rfl | hv2
          · exact hxNot hvX
          · rw [Finset.mem_singleton.mp hv2] at hvX
            exact hyNot hvX
        exact hcode p (Finset.mem_univ p) hdisj hxy
      · let p : {ij : Fin m × Fin m // ij.1 < ij.2} := ⟨(y, x), hgt⟩
        have hdisj : Disjoint (endsOf p) X := by
          rw [Finset.disjoint_left]
          intro v hvp hvX
          dsimp only [endsOf, p] at hvp
          rcases Finset.mem_insert.mp hvp with rfl | hv2
          · exact hyNot hvX
          · rw [Finset.mem_singleton.mp hv2] at hvX
            exact hxNot hvX
        exact hcode p (Finset.mem_univ p) hdisj hxy.symm
    have hUcard : U.card ≤ 2 ^ (t - s) := by
      have hle := Finset.card_le_card_of_injOn code (fun _ _ => Finset.mem_univ _) hinj
      simpa using hle
    have hUniv : (Finset.univ : Finset (Fin m)).card = U.card + X.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
      exact h1.symm
    have hXle : X.card ≤ D.card + (Q.biUnion endsOf).card := Finset.card_union_le _ _
    have hQle := card_biUnion_ends_le H M Q hMmax hQH hQcard
    have hst := two_mul_add_two_pow_le_max t s hs
    have hfin : (Finset.univ : Finset (Fin m)).card = m := by simp
    omega
  · intro hm_le
    obtain ⟨Q, hQH, hQcard, hQcov⟩ := exists_Q_large_biUnion H M hMH hMmatch
    let R : Finset (Fin m) := Finset.univ \ Q.biUnion endsOf
    have hRcard_eq : R.card + (Q.biUnion endsOf).card = m := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Q.biUnion endsOf))
      simpa [R] using h1
    by_cases hcmp : 2 ^ t ≤ 2 * t + 1
    · have hm_le2 : m ≤ (2 * t + 1) + (Q.biUnion endsOf).card := by
        rw [max_eq_right hcmp] at hm_le
        exact le_trans hm_le (Nat.add_le_add_left hQcov _)
      have hRle : R.card ≤ 2 * t + 1 := by omega
      have hminle : min R.card (2 * t) ≤ R.card := min_le_left _ _
      obtain ⟨D, hDR, hDcard⟩ := Finset.exists_subset_card_eq hminle
      refine ⟨Q, hQH, hQcard, t, le_refl t, D, by omega, fun _ => ⟨0, by simp⟩, fun p _ hdisj => ?_⟩
      have h1R : p.val.1 ∈ R \ D := by
        have h1notD : p.val.1 ∉ D := fun h =>
          Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _) (Finset.mem_union_left _ h)
        have h1notQ : p.val.1 ∉ Q.biUnion endsOf := fun h =>
          Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _) (Finset.mem_union_right _ h)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1notQ⟩, h1notD⟩
      have h2R : p.val.2 ∈ R \ D := by
        have h2mem : p.val.2 ∈ endsOf p := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have h2notD : p.val.2 ∉ D := fun h =>
          Finset.disjoint_left.mp hdisj h2mem (Finset.mem_union_left _ h)
        have h2notQ : p.val.2 ∉ Q.biUnion endsOf := fun h =>
          Finset.disjoint_left.mp hdisj h2mem (Finset.mem_union_right _ h)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2notQ⟩, h2notD⟩
      have hpair : ({p.val.1, p.val.2} : Finset (Fin m)) ⊆ R \ D := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact h1R
        · rw [Finset.mem_singleton.mp hv2]; exact h2R
      have h2le : 2 ≤ (R \ D).card := by
        have hcp : ({p.val.1, p.val.2} : Finset (Fin m)).card = 2 :=
          Finset.card_pair (ne_of_lt p.property)
        rw [← hcp]
        exact Finset.card_le_card hpair
      have hRD : (R \ D).card + D.card = R.card := Finset.card_sdiff_add_card_eq_card hDR
      omega
    · have hRle : R.card ≤ 2 ^ (t - 0) := by
        simp only [Nat.sub_zero]
        omega
      let eR : R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
      let code : Fin m → Fin (2 ^ (t - 0)) := fun v =>
        if hv : v ∈ R then ⟨(eR ⟨v, hv⟩).val, lt_of_lt_of_le (eR ⟨v, hv⟩).isLt hRle⟩
        else ⟨0, Nat.two_pow_pos _⟩
      refine ⟨Q, hQH, hQcard, 0, Nat.zero_le t, ∅, by simp, code, fun p _ hdisj heq => ?_⟩
      have h1R : p.val.1 ∈ R := by
        have h1notQ : p.val.1 ∉ Q.biUnion endsOf := fun h =>
          Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _) (Finset.mem_union_right _ h)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1notQ⟩
      have h2R : p.val.2 ∈ R := by
        have h2mem : p.val.2 ∈ endsOf p := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have h2notQ : p.val.2 ∉ Q.biUnion endsOf := fun h =>
          Finset.disjoint_left.mp hdisj h2mem (Finset.mem_union_right _ h)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2notQ⟩
      dsimp only [code] at heq
      rw [dite_t h1R, dite_t h2R] at heq
      have hval : (eR ⟨p.val.1, h1R⟩).val = (eR ⟨p.val.2, h2R⟩).val :=
        congrArg (Fin.val : Fin (2 ^ (t - 0)) → ℕ) heq
      have hsub : (⟨p.val.1, h1R⟩ : R) = ⟨p.val.2, h2R⟩ := eR.injective (Fin.ext hval)
      have h12 : p.val.1 = p.val.2 := congrArg Subtype.val hsub
      exact ne_of_lt p.property h12

end PEqualNP.Outside.L_lib_2984

theorem PEqualNP.Outside.L_lib_2984 : ∀ m q t : ℕ, 6 ≤ m → 1 ≤ t →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  ∀ H : Finset K,
    let F := (Finset.univ : Finset K)
    let policy := ∃ (ask : Fin q → Finset (Fin q) → Finset K)
        (menu : Finset (Fin q) → Fin t → V → Fin 3),
      (∀ i A, ask i A ⊆ H ∧ (ask i A).card ≤ 1) ∧
      ∀ p ∈ F, ∀ A : Finset (Fin q),
        (∀ i, i ∈ A ↔ ∃ e ∈ ask i (A.filter (fun j => j < i)),
          ¬ Disjoint (ends e) (ends p)) →
        ∃ j : Fin t, fits (menu A j) p
    ∀ M ⊆ H,
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (ends e) (ends f)) →
      (∀ N ⊆ H, (∀ e ∈ N, ∀ f ∈ N, e ≠ f → Disjoint (ends e) (ends f)) →
        N.card ≤ M.card) →
      (policy ↔ m ≤ max (2^t) (2*t+1) +
        min (H.biUnion ends).card (min (2*q) (q+M.card))) := by
  intro m q t hm ht _ _ _ _ H _ _ M hMH hMmatch hMmax
  exact PEqualNP.Outside.L_lib_2984.main_2984 hm ht H M hMH hMmatch hMmax
