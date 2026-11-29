import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PEqualNP.Outside.L_meta_61184

def med (a b c : Bool) : Bool := (a && b) || (b && c) || (c && a)

lemma med_aab (a b : Bool) : med a a b = a := by cases a <;> cases b <;> rfl
lemma med_aba (a b : Bool) : med a b a = a := by cases a <;> cases b <;> rfl
lemma med_baa (a b : Bool) : med b a a = a := by cases a <;> cases b <;> rfl

lemma op_val_med {m : Nat} (f : Fin m → Fin m → Fin m → Fin m)
    (hmaj : ∀ a b, f a a b = a ∧ f a b a = a ∧ f b a a = a)
    {x y z : Fin m}
    {a b c : Bool} (hxa : x.val = a.toNat) (hyb : y.val = b.toNat) (hzc : z.val = c.toNat) :
    (f x y z).val = (med a b c).toNat := by
  cases a <;> cases b <;> cases c
  · have hxy : x = y := Fin.ext (by simp [hxa, hyb])
    rw [hxy, (hmaj y z).1, hyb]; rfl
  · have hxy : x = y := Fin.ext (by simp [hxa, hyb])
    rw [hxy, (hmaj y z).1, hyb]; rfl
  · have hxz : x = z := Fin.ext (by simp [hxa, hzc])
    rw [hxz, (hmaj z y).2.1, hzc]; rfl
  · have hyz : y = z := Fin.ext (by simp [hyb, hzc])
    rw [hyz, (hmaj z x).2.2, hzc]; rfl
  · have hyz : y = z := Fin.ext (by simp [hyb, hzc])
    rw [hyz, (hmaj z x).2.2, hzc]; rfl
  · have hxz : x = z := Fin.ext (by simp [hxa, hzc])
    rw [hxz, (hmaj z y).2.1, hzc]; rfl
  · have hxy : x = y := Fin.ext (by simp [hxa, hyb])
    rw [hxy, (hmaj y z).1, hyb]; rfl
  · have hxy : x = y := Fin.ext (by simp [hxa, hyb])
    rw [hxy, (hmaj y z).1, hyb]; rfl

lemma card_ge_three_exists {α : Type} [DecidableEq α] {S : Finset α} (h : 3 ≤ S.card) :
    ∃ a b c : α, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := h1
  have h2 : (S.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨b, hb⟩ := h2
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
  have h3 : ((S.erase a).erase b).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega)
  obtain ⟨c, hc⟩ := h3
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hc1 := Finset.mem_erase.mp (Finset.mem_erase.mp hc).2
  exact ⟨a, b, c, ha, hbS, hc1.2, hba.symm, hc1.1.symm, hcb.symm⟩

lemma med_ideal_box {k : Nat} (S : Set (Fin k → Bool))
    (hideal : ∀ g1 g2 : Fin k → Bool, g1 ∈ S → g2 ∈ S → ∀ h : Fin k → Bool,
      (fun i => med (g1 i) (g2 i) (h i)) ∈ S)
    (F : Finset (Fin k))
    (hF : ∀ i, i ∈ F ↔ ∀ g1 g2, g1 ∈ S → g2 ∈ S → g1 i = g2 i) :
    ∀ g0 ∈ S, ∀ h : Fin k → Bool, (∀ i ∈ F, h i = g0 i) → h ∈ S := by
  classical
  intro g0 hg0 h hagree
  let dist (g : Fin k → Bool) : Nat := (Finset.univ.filter (fun i => g i ≠ h i)).card
  let Sf : Finset (Fin k → Bool) := Finset.univ.filter (fun g => g ∈ S)
  have hSf_ne : Sf.Nonempty := ⟨g0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg0⟩⟩
  obtain ⟨g, hgSf, hg_min⟩ := Finset.exists_min_image Sf dist hSf_ne
  have hgS : g ∈ S := (Finset.mem_filter.mp hgSf).2
  by_cases hgh : g = h
  · rwa [← hgh]
  · exfalso
    have hdiff : ∃ i : Fin k, g i ≠ h i := by
      by_contra hall; push Not at hall; exact hgh (funext hall)
    obtain ⟨i, hi_ne⟩ := hdiff
    have hi_notF : i ∉ F := by
      intro hiF
      have h1 : h i = g0 i := hagree i hiF
      have h2 : g i = g0 i := (hF i).mp hiF g g0 hgS hg0
      exact hi_ne (h2.trans h1.symm)
    have hex_g' : ∃ g' ∈ S, g' i = h i := by
      have hnot : ¬ ∀ g1 g2, g1 ∈ S → g2 ∈ S → g1 i = g2 i := fun hall => hi_notF ((hF i).mpr hall)
      push Not at hnot
      obtain ⟨g1, g2, hg1, hg2, hne12⟩ := hnot
      cases hgi : g i <;> cases hhi : h i
      · exact absurd (hgi.trans hhi.symm) hi_ne
      · by_cases h1 : g1 i = true
        · exact ⟨g1, hg1, h1⟩
        · have h2 : g2 i = true := by cases hg1i : g1 i <;> cases hg2i : g2 i <;> simp_all
          exact ⟨g2, hg2, h2⟩
      · by_cases h1 : g1 i = false
        · exact ⟨g1, hg1, h1⟩
        · have h2 : g2 i = false := by cases hg1i : g1 i <;> cases hg2i : g2 i <;> simp_all
          exact ⟨g2, hg2, h2⟩
      · exact absurd (hgi.trans hhi.symm) hi_ne
    obtain ⟨g', hg'S, hg'i⟩ := hex_g'
    let g'' : Fin k → Bool := fun j => med (g j) (g' j) (h j)
    have hg''S : g'' ∈ S := hideal g g' hgS hg'S h
    have hssub : Finset.univ.filter (fun j => g'' j ≠ h j) ⊂
        Finset.univ.filter (fun j => g j ≠ h j) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro j hj
        have hne'' : g'' j ≠ h j := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro heq; apply hne''; dsimp [g'']; rw [heq, med_aba]
      · intro heq
        have hi_in : i ∈ Finset.univ.filter (fun j => g'' j ≠ h j) :=
          heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ne⟩
        have hne'' : g'' i ≠ h i := (Finset.mem_filter.mp hi_in).2
        apply hne''; dsimp [g'']; rw [hg'i, med_baa]
    have hlt : dist g'' < dist g := Finset.card_lt_card hssub
    have hle := hg_min g'' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg''S⟩)
    omega

lemma bool_square_3_med (p1 p2 p3 q0 : Bool × Bool)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hq1 : q0 ≠ p1) (hq2 : q0 ≠ p2) (hq3 : q0 ≠ p3) :
    ((med p1.1 p2.1 p3.1, med p1.2 p2.2 p3.2) = p2 ∧ (med q0.1 p2.1 p3.1, med q0.2 p2.2 p3.2) = p3) ∨
    ((med p1.1 p2.1 p3.1, med p1.2 p2.2 p3.2) = p3 ∧ (med q0.1 p2.1 p3.1, med q0.2 p2.2 p3.2) = p2) ∨
    (med p1.1 q0.1 p2.1, med p1.2 q0.2 p2.2) = p2 := by
  rcases p1 with ⟨a1, a2⟩; rcases p2 with ⟨b1, b2⟩; rcases p3 with ⟨c1, c2⟩; rcases q0 with ⟨d1, d2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> simp_all [med]

lemma analyze_pin {k m : Nat} (Dv : Finset (Fin m))
    (opv : Fin m → Fin m → Fin m → Fin m)
    (hmaj : ∀ a b, opv a a b = a ∧ opv a b a = a ∧ opv b a a = a)
    (hcons : ∀ a b c, opv a b c = a ∨ opv a b c = b ∨ opv a b c = c)
    (Supp : Fin m → Set (Fin k → Bool))
    (hcov : ∀ g : Fin k → Bool, ∃ a ∈ Dv, g ∈ Supp a)
    (hmed : ∀ a b c g1 g2 g3, g1 ∈ Supp a → g2 ∈ Supp b → g3 ∈ Supp c →
      (fun i => med (g1 i) (g2 i) (g3 i)) ∈ Supp (opv a b c))
    (hpriv : ∀ a ∈ Dv, ∃ g : Fin k → Bool, ∀ b ∈ Dv, g ∈ Supp b → b = a) :
    ∃ Jv : Finset (Fin k),
      Jv.card ≤ 2 ∧ Dv.card = 2 ^ Jv.card ∧
      (∀ g : Fin k → Bool, ∃! a : Fin m, a ∈ Dv ∧ g ∈ Supp a) ∧
      (∀ a ∈ Dv, ∀ g h : Fin k → Bool, g ∈ Supp a → (h ∈ Supp a ↔ ∀ i ∈ Jv, g i = h i)) := by
  classical
  let Word := Fin k → Bool
  have hSupp_ideal : ∀ a g1 g2, g1 ∈ Supp a → g2 ∈ Supp a →
      ∀ h : Word, (fun i => med (g1 i) (g2 i) (h i)) ∈ Supp a := by
    intro a g1 g2 h1 h2 h
    obtain ⟨b, _, hb⟩ := hcov h
    have hm := hmed a a b g1 g2 h h1 h2 hb
    rwa [(hmaj a b).1] at hm
  let Fbox (a : Fin m) : Finset (Fin k) :=
    Finset.univ.filter (fun i => ∀ g1 g2, g1 ∈ Supp a → g2 ∈ Supp a → g1 i = g2 i)
  let privW (a : Fin m) : Word :=
    if ha : a ∈ Dv then (hpriv a ha).choose else fun _ => false
  have hpriv_only : ∀ a ∈ Dv, ∀ b ∈ Dv, privW a ∈ Supp b → b = a := by
    intro a ha b hb hmem
    dsimp [privW] at hmem; rw [dite_eq_left ha] at hmem
    exact (hpriv a ha).choose_spec b hb hmem
  have hpriv_in : ∀ a ∈ Dv, privW a ∈ Supp a := by
    intro a ha
    obtain ⟨b, hb, hmem⟩ := hcov (privW a)
    exact (hpriv_only a ha b hb hmem) ▸ hmem
  have hBox_iff : ∀ a ∈ Dv, ∀ h : Word, h ∈ Supp a ↔ ∀ i ∈ Fbox a, h i = privW a i := by
    intro a ha h
    constructor
    · intro hh i hi
      exact (Finset.mem_filter.mp hi).2 h (privW a) hh (hpriv_in a ha)
    · intro hagree
      exact med_ideal_box (Supp a) (hSupp_ideal a) (Fbox a)
        (fun i => by simp [Fbox]) (privW a) (hpriv_in a ha) h hagree
  have hFbox_le2 : ∀ a ∈ Dv, (Fbox a).card ≤ 2 := by
    intro a ha
    by_contra hgt
    have hge3 : 3 ≤ (Fbox a).card := by omega
    obtain ⟨i1, i2, i3, h1F, h2F, h3F, h12, h13, h23⟩ := card_ge_three_exists hge3
    let flip (idx : Fin k) : Word := fun j => if j = idx then !(privW a j) else privW a j
    have hflip_out : ∀ idx ∈ Fbox a, ∃ b ∈ Dv, flip idx ∈ Supp b ∧ b ≠ a := by
      intro idx hidx
      obtain ⟨b, hb, hmem⟩ := hcov (flip idx)
      refine ⟨b, hb, hmem, ?_⟩
      intro hba; rw [hba] at hmem
      have heq := (hBox_iff a ha (flip idx)).mp hmem idx hidx
      dsimp [flip] at heq; rw [ite_eq_left rfl] at heq
      cases hval : privW a idx <;> simp [hval] at heq
    obtain ⟨b1, hb1, hm1, hne1⟩ := hflip_out i1 h1F
    obtain ⟨b2, hb2, hm2, hne2⟩ := hflip_out i2 h2F
    obtain ⟨b3, hb3, hm3, hne3⟩ := hflip_out i3 h3F
    have hmed_eq : (fun j => med (flip i1 j) (flip i2 j) (flip i3 j)) = privW a := by
      funext j
      by_cases hj1 : j = i1
      · subst hj1; simp [flip, h12, h13, med_baa]
      · by_cases hj2 : j = i2
        · subst hj2; simp [flip, h12.symm, h23, med_aba]
        · simp [flip, hj1, hj2, med_aab]
    have hmin := hmed b1 b2 b3 _ _ _ hm1 hm2 hm3
    rw [hmed_eq] at hmin
    have hop_in : opv b1 b2 b3 ∈ Dv := by
      rcases hcons b1 b2 b3 with h | h | h <;> rw [h] <;> assumption
    have hop_eq := hpriv_only a ha (opv b1 b2 b3) hop_in hmin
    rcases hcons b1 b2 b3 with h | h | h
    · exact hne1 (h.symm.trans hop_eq)
    · exact hne2 (h.symm.trans hop_eq)
    · exact hne3 (h.symm.trans hop_eq)
  let Sits (a : Fin m) : Finset (Fin k × Bool) := (Fbox a).image (fun i => (i, privW a i))
  have hSits_card : ∀ a, (Sits a).card = (Fbox a).card := by
    intro a; apply Finset.card_image_of_injective; intro i1 i2 h; exact (Prod.mk.inj h).1
  have hstep_cover : ∀ a b c, a ∈ Dv → b ∈ Dv → c ∈ Dv →
      (opv a b c = a → Sits a ⊆ Sits b ∪ Sits c) ∧
      (opv a b c = b → Sits b ⊆ Sits a ∪ Sits c) ∧
      (opv a b c = c → Sits c ⊆ Sits a ∪ Sits b) := by
    have hex_opp : ∀ (y : Fin m) (_hy : y ∈ Dv) (i : Fin k) (val : Bool),
        (i, val) ∉ Sits y → ∃ h ∈ Supp y, h i = !val := by
      intro y hy i val hny
      let h : Word := fun j => if j = i then !val else privW y j
      refine ⟨h, (hBox_iff y hy h).mpr ?_, by simp [h]⟩
      intro j hjF; dsimp [h]
      by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl]; by_contra hne; apply hny
        refine Finset.mem_image.mpr ⟨j, hjF, Prod.ext rfl ?_⟩
        cases h1 : privW y j <;> cases val <;> simp_all
      · rw [ite_eq_right hji]
    intro a b c ha hb hc
    refine ⟨?_, ?_, ?_⟩
    · intro hop lit hlit
      obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp hlit
      by_contra hnot; rw [Finset.mem_union, not_or] at hnot
      obtain ⟨hb_w, hb_in, hbi⟩ := hex_opp b hb i (privW a i) hnot.1
      obtain ⟨hc_w, hc_in, hci⟩ := hex_opp c hc i (privW a i) hnot.2
      have hm := hmed a b c (privW a) hb_w hc_w (hpriv_in a ha) hb_in hc_in
      rw [hop] at hm
      have heq := (hBox_iff a ha _).mp hm i hiF
      rw [hbi, hci, med_baa] at heq
      cases hval : privW a i <;> simp [hval] at heq
    · intro hop lit hlit
      obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp hlit
      by_contra hnot; rw [Finset.mem_union, not_or] at hnot
      obtain ⟨ha_w, ha_in, hai⟩ := hex_opp a ha i (privW b i) hnot.1
      obtain ⟨hc_w, hc_in, hci⟩ := hex_opp c hc i (privW b i) hnot.2
      have hm := hmed a b c ha_w (privW b) hc_w ha_in (hpriv_in b hb) hc_in
      rw [hop] at hm
      have heq := (hBox_iff b hb _).mp hm i hiF
      rw [hai, hci, med_aba] at heq
      cases hval : privW b i <;> simp [hval] at heq
    · intro hop lit hlit
      obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.mp hlit
      by_contra hnot; rw [Finset.mem_union, not_or] at hnot
      obtain ⟨ha_w, ha_in, hai⟩ := hex_opp a ha i (privW c i) hnot.1
      obtain ⟨hb_w, hb_in, hbi⟩ := hex_opp b hb i (privW c i) hnot.2
      have hm := hmed a b c ha_w hb_w (privW c) ha_in hb_in (hpriv_in c hc)
      rw [hop] at hm
      have heq := (hBox_iff c hc _).mp hm i hiF
      rw [hai, hbi, med_aab] at heq
      cases hval : privW c i <;> simp [hval] at heq
  let Jv : Finset (Fin k) := Dv.biUnion Fbox
  let Lits : Finset (Fin k × Bool) := Dv.biUnion Sits
  have hLits_both : ∀ i ∈ Jv, (i, true) ∈ Lits ∧ (i, false) ∈ Lits := by
    intro i hiJ
    obtain ⟨a, haD, hiFa⟩ := Finset.mem_biUnion.mp hiJ
    have h1 : (i, privW a i) ∈ Lits :=
      Finset.mem_biUnion.mpr ⟨a, haD, Finset.mem_image_of_mem _ hiFa⟩
    let gf : Word := fun j => if j = i then !(privW a i) else privW a j
    obtain ⟨b, hbD, hgf_b⟩ := hcov gf
    have hba : b ≠ a := by
      intro heq; rw [heq] at hgf_b
      have := (hBox_iff a haD gf).mp hgf_b i hiFa
      dsimp [gf] at this; rw [ite_eq_left rfl] at this
      cases hval : privW a i <;> simp [hval] at this
    have hiFb : i ∈ Fbox b := by
      by_contra hni
      have hga_in_b : privW a ∈ Supp b := by
        rw [hBox_iff b hbD]
        intro j hjFb
        have hji : j ≠ i := fun h => hni (h ▸ hjFb)
        have hjgf := (hBox_iff b hbD gf).mp hgf_b j hjFb
        simpa [gf, hji] using hjgf
      exact hba (hpriv_only a haD b hbD hga_in_b)
    have hgb_i : privW b i = !(privW a i) := by
      have := (hBox_iff b hbD gf).mp hgf_b i hiFb
      simpa [gf] using this.symm
    have h2 : (i, !(privW a i)) ∈ Lits :=
      Finset.mem_biUnion.mpr ⟨b, hbD, hgb_i ▸ Finset.mem_image_of_mem _ hiFb⟩
    cases hval : privW a i
    · rw [hval] at h1 h2; exact ⟨h2, h1⟩
    · rw [hval] at h1 h2; exact ⟨h1, h2⟩
  have hLits_card_eq : Lits.card = 2 * Jv.card := by
    have heq : Lits = Jv ×ˢ ({false, true} : Finset Bool) := by
      ext ⟨i, bit⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hmem
        obtain ⟨a, haD, hlit⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨i', hi'F, hpair⟩ := Finset.mem_image.mp hlit
        have hii' : i' = i := (Prod.mk.inj hpair).1
        subst hii'
        exact ⟨Finset.mem_biUnion.mpr ⟨a, haD, hi'F⟩, by cases bit <;> simp⟩
      · rintro ⟨hiJ, hbit⟩
        have hb := hLits_both i hiJ
        rcases hbit with rfl | rfl
        · exact hb.2
        · exact hb.1
    rw [heq, Finset.card_product]
    have h2 : ({false, true} : Finset Bool).card = 2 := by decide
    rw [h2, mul_comm]
  have hLits_le4 : Lits.card ≤ 4 := by
    let Covers : Finset (Finset (Fin m)) := Dv.powerset.filter (fun B => B.biUnion Sits = Lits)
    have hCov_ne : Covers.Nonempty :=
      ⟨Dv, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), rfl⟩⟩
    obtain ⟨B, hBCov, hBmin⟩ := Finset.exists_min_image Covers Finset.card hCov_ne
    have hBsub : B ⊆ Dv := Finset.mem_powerset.mp (Finset.mem_filter.mp hBCov).1
    have hBeq : B.biUnion Sits = Lits := (Finset.mem_filter.mp hBCov).2
    have hBle2 : B.card ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ B.card := by omega
      obtain ⟨a, b, c, haB, hbB, hcB, hab, hac, hbc⟩ := card_ge_three_exists hge3
      have hcov3 := hstep_cover a b c (hBsub haB) (hBsub hbB) (hBsub hcB)
      have hred : ∃ x ∈ B, Sits x ⊆ (B.erase x).biUnion Sits := by
        rcases hcons a b c with hop | hop | hop
        · refine ⟨a, haB, fun l hl => ?_⟩
          rcases Finset.mem_union.mp (hcov3.1 hop hl) with hlb | hlc
          · exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hbB⟩, hlb⟩
          · exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_erase.mpr ⟨hac.symm, hcB⟩, hlc⟩
        · refine ⟨b, hbB, fun l hl => ?_⟩
          rcases Finset.mem_union.mp (hcov3.2.1 hop hl) with hla | hlc
          · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨hab, haB⟩, hla⟩
          · exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_erase.mpr ⟨hbc.symm, hcB⟩, hlc⟩
        · refine ⟨c, hcB, fun l hl => ?_⟩
          rcases Finset.mem_union.mp (hcov3.2.2 hop hl) with hla | hlb
          · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨hac, haB⟩, hla⟩
          · exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨hbc, hbB⟩, hlb⟩
      obtain ⟨x, hxB, hxsub⟩ := hred
      have hBeq' : (B.erase x).biUnion Sits = Lits := by
        rw [← hBeq]
        apply Finset.Subset.antisymm
        · exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)
        · intro l hl
          obtain ⟨y, hyB, hly⟩ := Finset.mem_biUnion.mp hl
          by_cases hyx : y = x
          · subst hyx; exact hxsub hly
          · exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, hyB⟩, hly⟩
      have hmem' : B.erase x ∈ Covers :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hBsub), hBeq'⟩
      have hle := hBmin (B.erase x) hmem'
      have := Finset.card_erase_add_one hxB
      omega
    calc Lits.card = (B.biUnion Sits).card := by rw [hBeq]
      _ ≤ B.sum (fun a => (Sits a).card) := Finset.card_biUnion_le
      _ ≤ B.sum (fun _ => 2) := Finset.sum_le_sum (fun a haB => by rw [hSits_card]; exact hFbox_le2 a (hBsub haB))
      _ = 2 * B.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
      _ ≤ 4 := by omega
  have hJv_le2 : Jv.card ≤ 2 := by omega
  have hDv_ne : Dv.Nonempty := by
    obtain ⟨a, ha, _⟩ := hcov (fun _ => false); exact ⟨a, ha⟩
  have hFsubJ : ∀ a ∈ Dv, Fbox a ⊆ Jv := fun a ha => Finset.subset_biUnion_of_mem _ ha
  have hpriv_inj : ∀ a1 ∈ Dv, ∀ a2 ∈ Dv, (∀ i ∈ Jv, privW a1 i = privW a2 i) → a1 = a2 := by
    intro a1 ha1 a2 ha2 hagree
    have hin : privW a2 ∈ Supp a1 := by
      rw [hBox_iff a1 ha1]; intro i hiF; exact (hagree i (hFsubJ a1 ha1 hiF)).symm
    exact hpriv_only a2 ha2 a1 ha1 hin
  have hDv_le_pow : Dv.card ≤ 2 ^ Jv.card := by
    have hle : Dv.card ≤ (Finset.univ : Finset (Jv → Bool)).card := by
      apply Finset.card_le_card_of_injOn (fun a => fun i : Jv => privW a i.1)
      · intro _ _; exact Finset.mem_univ _
      · intro a1 ha1 a2 ha2 heq
        exact hpriv_inj a1 ha1 a2 ha2 (fun i hiJ => congrFun heq ⟨i, hiJ⟩)
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using hle
  have hDv_eq_pow : Dv.card = 2 ^ Jv.card := by
    by_cases hJ0 : Jv.card = 0
    · rw [hJ0, pow_zero] at hDv_le_pow ⊢
      have := Finset.card_pos.mpr hDv_ne; omega
    · by_cases hJ1 : Jv.card = 1
      · rw [hJ1, pow_one] at hDv_le_pow ⊢
        obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hJ1
        have hb := hLits_both i0 (hi0 ▸ Finset.mem_singleton_self i0)
        obtain ⟨a1, ha1D, h1⟩ := Finset.mem_biUnion.mp hb.1
        obtain ⟨a0, ha0D, h0⟩ := Finset.mem_biUnion.mp hb.2
        have hne01 : a1 ≠ a0 := by
          intro heq; subst heq
          obtain ⟨i1, _, hp1⟩ := Finset.mem_image.mp h1
          obtain ⟨i2, _, hp2⟩ := Finset.mem_image.mp h0
          have e1 := (Prod.mk.inj hp1).1; have e2 := (Prod.mk.inj hp2).1
          have b1 := (Prod.mk.inj hp1).2; have b2 := (Prod.mk.inj hp2).2
          subst e1; subst e2; rw [b1] at b2; cases b2
        have h2le : 2 ≤ Dv.card := by
          have hsub : ({a0, a1} : Finset (Fin m)) ⊆ Dv := by
            intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hne01.symm] at hc; exact hc
        omega
      · have hJ2 : Jv.card = 2 := by omega
        rw [hJ2] at hDv_le_pow ⊢
        have hDv_le4 : Dv.card ≤ 4 := hDv_le_pow
        obtain ⟨i0, i1, hi01, hJeq⟩ := Finset.card_eq_two.mp hJ2
        have hnot_le2 : ¬ Dv.card ≤ 2 := by
          intro hle2
          have hLcard : Lits.card = 4 := by rw [hLits_card_eq, hJ2]
          have hcard_sum : Lits.card ≤ Dv.sum (fun a => (Sits a).card) := Finset.card_biUnion_le
          have hD2 : Dv.card = 2 := by
            have hle : Dv.sum (fun a => (Sits a).card) ≤ 2 * Dv.card := by
              calc Dv.sum (fun a => (Sits a).card)
                  ≤ Dv.sum (fun _ => 2) := Finset.sum_le_sum (fun a ha => by rw [hSits_card]; exact hFbox_le2 a ha)
                _ = 2 * Dv.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
            omega
          obtain ⟨a, b, hab, hDeq⟩ := Finset.card_eq_two.mp hD2
          have haD : a ∈ Dv := hDeq ▸ Finset.mem_insert_self _ _
          have hbD : b ∈ Dv := hDeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hsum_ab : Lits.card ≤ (Fbox a).card + (Fbox b).card := by
            have hc : Lits.card ≤ Dv.sum (fun x => (Sits x).card) := Finset.card_biUnion_le
            rw [hDeq, Finset.sum_pair hab, hSits_card, hSits_card] at hc; exact hc
          have hle1 := hFbox_le2 a haD; have hle2' := hFbox_le2 b hbD
          have hFa_eq : Fbox a = Jv := Finset.eq_of_subset_of_card_le (hFsubJ a haD) (by omega)
          have hFb_eq : Fbox b = Jv := Finset.eq_of_subset_of_card_le (hFsubJ b hbD) (by omega)
          let w0 : Word := fun j => if j = i0 then privW a i0 else !(privW a j)
          obtain ⟨c, hcD, hcw⟩ := hcov w0
          have hc_ab : c = a ∨ c = b := by rw [hDeq] at hcD; simpa using hcD
          rcases hc_ab with rfl | rfl
          · have := (hBox_iff c haD w0).mp hcw i1 (hFa_eq ▸ hJeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            dsimp [w0] at this; rw [ite_eq_right hi01.symm] at this
            cases hval : privW c i1 <;> simp [hval] at this
          · have heq0 := (hBox_iff c hbD w0).mp hcw i0 (hFb_eq ▸ hJeq ▸ Finset.mem_insert_self _ _)
            dsimp [w0] at heq0; rw [ite_eq_left rfl] at heq0
            have hnot_opp : (i0, !(privW a i0)) ∈ Lits := by
              have hb0 := hLits_both i0 (hJeq ▸ Finset.mem_insert_self _ _)
              cases hval : privW a i0
              · exact hb0.1
              · exact hb0.2
            obtain ⟨d0, hd0D, hdlit⟩ := Finset.mem_biUnion.mp hnot_opp
            obtain ⟨i', _, hpair⟩ := Finset.mem_image.mp hdlit
            have hi' : i' = i0 := (Prod.mk.inj hpair).1
            have hvald : privW d0 i0 = !(privW a i0) := by subst hi'; exact (Prod.mk.inj hpair).2
            rw [hDeq] at hd0D; simp at hd0D
            rcases hd0D with rfl | rfl
            · cases hval : privW d0 i0 <;> simp [hval] at hvald
            · rw [← heq0] at hvald; cases hval : privW a i0 <;> simp [hval] at hvald
        have hnot_eq3 : Dv.card ≠ 3 := by
          intro hD3
          obtain ⟨a, b, c, haD, hbD, hcD, hab, hac, hbc⟩ := card_ge_three_exists (by omega : 3 ≤ Dv.card)
          have hD_abc : ({a, b, c} : Finset (Fin m)) = Dv := by
            apply Finset.eq_of_subset_of_card_le
            · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            · rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
                Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]; omega
          let pairOf (y : Fin m) : Bool × Bool := (privW y i0, privW y i1)
          have hpair_ne : ∀ {u1 u2 : Fin m}, u1 ∈ Dv → u2 ∈ Dv → u1 ≠ u2 → pairOf u1 ≠ pairOf u2 := by
            intro u1 u2 hu1 hu2 hne hpeq
            apply hne; apply hpriv_inj u1 hu1 u2 hu2
            intro i hiJ; rw [hJeq] at hiJ; simp only [Finset.mem_insert, Finset.mem_singleton] at hiJ
            rcases hiJ with rfl | rfl
            · exact congrArg Prod.fst hpeq
            · exact congrArg Prod.snd hpeq
          have hex_q : ∃ q : Bool × Bool, q ≠ pairOf a ∧ q ≠ pairOf b ∧ q ≠ pairOf c := by
            let S3 : Finset (Bool × Bool) := {pairOf a, pairOf b, pairOf c}
            have hS3 : S3.card < (Finset.univ : Finset (Bool × Bool)).card := by
              have h1 : S3.card ≤ 3 := by
                dsimp [S3]
                have ha1 := Finset.card_insert_le (pairOf a) {pairOf b, pairOf c}
                have hb1 := Finset.card_insert_le (pairOf b) {pairOf c}
                simp at hb1; omega
              have h4 : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
              omega
            have hne : (Finset.univ \ S3).Nonempty := by
              rw [← Finset.card_pos]
              have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S3)
              omega
            obtain ⟨q, hq⟩ := hne
            have hqn : q ∉ S3 := (Finset.mem_sdiff.mp hq).2
            simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hqn
            exact ⟨q, hqn.1, hqn.2.1, hqn.2.2⟩
          obtain ⟨q, hqa, hqb, hqc⟩ := hex_q
          let mkWord (p : Bool × Bool) : Word := fun j => if j = i0 then p.1 else if j = i1 then p.2 else false
          have hmk_in : ∀ y ∈ Dv, mkWord (pairOf y) ∈ Supp y := by
            intro y hy; rw [hBox_iff y hy]; intro j hjF
            have hjJ := hFsubJ y hy hjF
            rw [hJeq] at hjJ; simp only [Finset.mem_insert, Finset.mem_singleton] at hjJ
            rcases hjJ with rfl | rfl
            · simp [mkWord, pairOf]
            · simp [mkWord, pairOf, hi01.symm]
          have hmk_only : ∀ y ∈ Dv, ∀ z ∈ Dv, mkWord (pairOf y) ∈ Supp z → z = y := by
            intro y hy z hz hmem
            have hin : privW y ∈ Supp z := by
              rw [hBox_iff z hz]; intro j hjF
              have hjJ := hFsubJ z hz hjF
              have h1 := (hBox_iff z hz _).mp hmem j hjF
              rw [hJeq] at hjJ; simp only [Finset.mem_insert, Finset.mem_singleton] at hjJ
              rcases hjJ with rfl | rfl
              · simpa [mkWord, pairOf] using h1
              · simpa [mkWord, pairOf, hi01.symm] using h1
            exact hpriv_only y hy z hz hin
          have hmed_mk : ∀ p1 p2 p3 : Bool × Bool,
              (fun j => med (mkWord p1 j) (mkWord p2 j) (mkWord p3 j)) =
                mkWord (med p1.1 p2.1 p3.1, med p1.2 p2.2 p3.2) := by
            intro p1 p2 p3; funext j; dsimp [mkWord]
            by_cases hj0 : j = i0
            · simp [hj0]
            · by_cases hj1 : j = i1
              · simp [hj1, hi01.symm]
              · simp [hj0, hj1, med]
          have hq_cov : mkWord q ∈ Supp a ∨ mkWord q ∈ Supp b ∨ mkWord q ∈ Supp c := by
            obtain ⟨y, hyD, hyq⟩ := hcov (mkWord q)
            have hm : y ∈ ({a, b, c} : Finset (Fin m)) := hD_abc.symm ▸ hyD
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact Or.inl hyq
            · exact Or.inr (Or.inl hyq)
            · exact Or.inr (Or.inr hyq)
          have hcontra3 : ∀ u1 u2 u3, u1 ∈ Dv → u2 ∈ Dv → u3 ∈ Dv →
              u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
              q ≠ pairOf u1 → q ≠ pairOf u2 → q ≠ pairOf u3 →
              mkWord q ∈ Supp u1 → False := by
            intro u1 u2 u3 hu1 hu2 hu3 h12 h13 h23 hq1 hq2 hq3 hqu1
            have hop_in : opv u1 u2 u3 ∈ Dv := by
              rcases hcons u1 u2 u3 with h | h | h <;> rw [h] <;> assumption
            have h3_op : ∀ p1 p2 p3, mkWord p1 ∈ Supp u1 → mkWord p2 ∈ Supp u2 → mkWord p3 ∈ Supp u3 →
                mkWord (med p1.1 p2.1 p3.1, med p1.2 p2.2 p3.2) ∈ Supp (opv u1 u2 u3) := by
              intro p1 p2 p3 h1 h2 h3; rw [← hmed_mk]; exact hmed u1 u2 u3 _ _ _ h1 h2 h3
            have hres := bool_square_3_med (pairOf u1) (pairOf u2) (pairOf u3) q
              (hpair_ne hu1 hu2 h12) (hpair_ne hu1 hu3 h13) (hpair_ne hu2 hu3 h23) hq1 hq2 hq3
            have hm1 := h3_op _ _ _ (hmk_in u1 hu1) (hmk_in u2 hu2) (hmk_in u3 hu3)
            have hm2 := h3_op _ _ _ hqu1 (hmk_in u2 hu2) (hmk_in u3 hu3)
            rcases hres with ⟨e1, e2⟩ | ⟨e1, e2⟩ | e3
            · rw [e1] at hm1; rw [e2] at hm2
              exact h23 ((hmk_only u2 hu2 _ hop_in hm1).symm.trans (hmk_only u3 hu3 _ hop_in hm2))
            · rw [e1] at hm1; rw [e2] at hm2
              exact h23.symm ((hmk_only u3 hu3 _ hop_in hm1).symm.trans (hmk_only u2 hu2 _ hop_in hm2))
            · have hm3 : mkWord (med (pairOf u1).1 q.1 (pairOf u2).1, med (pairOf u1).2 q.2 (pairOf u2).2) ∈ Supp u1 := by
                rw [← hmed_mk]; exact hSupp_ideal u1 _ _ (hmk_in u1 hu1) hqu1 _
              rw [e3] at hm3
              exact h12 (hmk_only u2 hu2 u1 hu1 hm3)
          rcases hq_cov with hqa' | hqb' | hqc'
          · exact hcontra3 a b c haD hbD hcD hab hac hbc hqa hqb hqc hqa'
          · exact hcontra3 b a c hbD haD hcD hab.symm hbc hac hqb hqa hqc hqb'
          · exact hcontra3 c a b hcD haD hbD hac.symm hbc.symm hab hqc hqa hqb hqc'
        omega
  have hbij_priv : ∀ g : Word, ∃ a ∈ Dv, ∀ i ∈ Jv, g i = privW a i := by
    let toCell (a : Fin m) : Jv → Bool := fun i => privW a i.1
    have hinj : Set.InjOn toCell (Dv : Set (Fin m)) := by
      intro a1 ha1 a2 ha2 heq
      exact hpriv_inj a1 ha1 a2 ha2 (fun i hiJ => congrFun heq ⟨i, hiJ⟩)
    have himg_eq : Dv.image toCell = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injOn hinj, hDv_eq_pow]
      simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    intro g
    have hmem : (fun i : Jv => g i.1) ∈ Dv.image toCell := by rw [himg_eq]; exact Finset.mem_univ _
    obtain ⟨a, haD, haeq⟩ := Finset.mem_image.mp hmem
    exact ⟨a, haD, fun i hiJ => (congrFun haeq ⟨i, hiJ⟩).symm⟩
  have hFbox_eq : ∀ a ∈ Dv, Fbox a = Jv := by
    intro a haD
    apply Finset.Subset.antisymm (hFsubJ a haD)
    intro i hiJ
    by_contra hni
    let g' : Word := fun j => if j = i then !(privW a i) else privW a j
    obtain ⟨b, hbD, hb_ag⟩ := hbij_priv g'
    have hba : b ≠ a := by
      intro heq; subst heq
      have := hb_ag i hiJ
      dsimp [g'] at this; rw [ite_eq_left rfl] at this
      cases hval : privW b i <;> simp [hval] at this
    have hgb_in_a : privW b ∈ Supp a := by
      rw [hBox_iff a haD]; intro j hjFa
      have hji : j ≠ i := fun h => hni (h ▸ hjFa)
      have h1 := hb_ag j (hFsubJ a haD hjFa)
      simpa [g', hji] using h1.symm
    exact hba.symm (hpriv_only b hbD a haD hgb_in_a)
  refine ⟨Jv, hJv_le2, hDv_eq_pow, ?_, ?_⟩
  · intro g
    obtain ⟨a, haD, ha_ag⟩ := hbij_priv g
    refine ⟨a, ⟨haD, (hBox_iff a haD g).mpr (fun i hi => ha_ag i (hFsubJ a haD hi))⟩, ?_⟩
    rintro b ⟨hbD, hgb⟩
    apply hpriv_inj b hbD a haD
    intro i hiJ
    have h1 := (hBox_iff b hbD g).mp hgb i (hFbox_eq b hbD ▸ hiJ)
    exact h1.symm.trans (ha_ag i hiJ)
  · intro a haD g h hg
    rw [hBox_iff a haD h, hFbox_eq a haD]
    have hg' := (hBox_iff a haD g).mp hg
    rw [hFbox_eq a haD] at hg'
    constructor
    · intro hh i hiJ; exact (hg' i hiJ).trans (hh i hiJ).symm
    · intro heq i hiJ; exact (heq i hiJ).symm.trans (hg' i hiJ)

theorem core_61183 :
    ∀ n k : Nat, let P := Fin n
      let I := Fin k
      let Word := I → Bool
      ∀ d : P → Nat, let H := (v : P) → Fin (d v)
      ∀ (ok : H → Prop) (port : I → P)
        (op : (v : P) → Fin (d v) → Fin (d v) → Fin (d v) → Fin (d v)),
        (∀ v a b, op v a a b = a ∧ op v a b a = a ∧ op v b a a = a) →
        (∀ v a b c, op v a b c = a ∨ op v a b c = b ∨ op v a b c = c) →
        (∀ x y z, ok x → ok y → ok z → ok (fun v => op v (x v) (y v) (z v))) →
        (∃ x, ok x) → (∀ x, ok x → ∀ i, (x (port i)).val < 2) →
        (∀ i (a : Bool), ∃ x, ok x ∧ (x (port i)).val = a.toNat) →
        (∀ i j, i ≠ j → ∀ a b : Bool,
          ∃ x, ok x ∧ (x (port i)).val = a.toNat ∧ (x (port j)).val = b.toNat) →
        ∃ (D : (v : P) → Finset (Fin (d v))) (J : P → Finset I) (pick : Word → H),
          (∀ v, (J v).card ≤ 2 ∧ (D v).card = 2^(J v).card ∧
            (∀ g h : Word, pick g v = pick h v ↔ ∀ i ∈ J v, g i = h i)) ∧
          ∀ g h, (ok h ∧ (∀ v, h v ∈ D v) ∧ (∀ i, (h (port i)).val = (g i).toNat)) ↔ h = pick g := by
  classical
  intro n k P I Word d H ok port op hmaj hcons hclosed hne _hlt2 h1ary h2ary
  have hcube : ∀ (S : Finset I) (g : Word), ∃ x : H, ok x ∧ ∀ i ∈ S, (x (port i)).val = (g i).toNat := by
    intro S
    induction hSc : S.card using Nat.strong_induction_on generalizing S with
    | ind m ih =>
      intro g
      by_cases hm0 : m = 0
      · have hSe : S = ∅ := Finset.card_eq_zero.mp (hSc.trans hm0)
        obtain ⟨x, hx⟩ := hne
        exact ⟨x, hx, by simp [hSe]⟩
      · by_cases hm1 : m = 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (hSc.trans hm1)
          obtain ⟨x, hx, hxi⟩ := h1ary i (g i)
          exact ⟨x, hx, by simpa using hxi⟩
        · by_cases hm2 : m = 2
          · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (hSc.trans hm2)
            obtain ⟨x, hx, hxi, hxj⟩ := h2ary i j hij (g i) (g j)
            refine ⟨x, hx, ?_⟩
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> assumption
          · have hge3 : 3 ≤ S.card := by omega
            obtain ⟨i1, i2, i3, h1S, h2S, h3S, h12, h13, h23⟩ := card_ge_three_exists hge3
            obtain ⟨x1, hx1, h1m⟩ := ih (S.erase i1).card (by rw [Finset.card_erase_of_mem h1S]; omega) (S.erase i1) rfl g
            obtain ⟨x2, hx2, h2m⟩ := ih (S.erase i2).card (by rw [Finset.card_erase_of_mem h2S]; omega) (S.erase i2) rfl g
            obtain ⟨x3, hx3, h3m⟩ := ih (S.erase i3).card (by rw [Finset.card_erase_of_mem h3S]; omega) (S.erase i3) rfl g
            refine ⟨fun v => op v (x1 v) (x2 v) (x3 v), hclosed x1 x2 x3 hx1 hx2 hx3, ?_⟩
            intro r hr
            have hval : ∀ {a b c : Fin (d (port r))},
                (a.val = (g r).toNat ∧ b.val = (g r).toNat) ∨
                (a.val = (g r).toNat ∧ c.val = (g r).toNat) ∨
                (b.val = (g r).toNat ∧ c.val = (g r).toNat) →
                (op (port r) a b c).val = (g r).toNat := by
              intro a b c hcases
              rcases hcases with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
              · have heq : a = b := Fin.ext (ha.trans hb.symm)
                rw [heq, (hmaj _ b c).1, hb]
              · have heq : a = c := Fin.ext (ha.trans hc.symm)
                rw [heq, (hmaj _ c b).2.1, hc]
              · have heq : b = c := Fin.ext (hb.trans hc.symm)
                rw [heq, (hmaj _ c a).2.2, hc]
            apply hval
            by_cases hr1 : r = i1
            · subst hr1
              exact Or.inr (Or.inr ⟨h2m r (Finset.mem_erase.mpr ⟨h12, hr⟩),
                h3m r (Finset.mem_erase.mpr ⟨h13, hr⟩)⟩)
            · by_cases hr2 : r = i2
              · subst hr2
                exact Or.inr (Or.inl ⟨h1m r (Finset.mem_erase.mpr ⟨h12.symm, hr⟩),
                  h3m r (Finset.mem_erase.mpr ⟨h23, hr⟩)⟩)
              · exact Or.inl ⟨h1m r (Finset.mem_erase.mpr ⟨hr1, hr⟩),
                  h2m r (Finset.mem_erase.mpr ⟨hr2, hr⟩)⟩
  let Valid (D : (v : P) → Finset (Fin (d v))) : Prop :=
    ∀ g : Word, ∃ x : H, ok x ∧ (∀ v, x v ∈ D v) ∧ (∀ i, (x (port i)).val = (g i).toNat)
  have hex_valid : ∃ M : Nat, ∃ D : (v : P) → Finset (Fin (d v)),
      Valid D ∧ (∑ v : P, (D v).card) = M := by
    refine ⟨∑ v : P, (Finset.univ : Finset (Fin (d v))).card, fun _ => Finset.univ, ?_, rfl⟩
    intro g
    obtain ⟨x, hx, hxg⟩ := hcube Finset.univ g
    exact ⟨x, hx, fun _ => Finset.mem_univ _, fun i => hxg i (Finset.mem_univ _)⟩
  obtain ⟨D, hD_valid, hD_sum⟩ := Nat.find_spec hex_valid
  have hD_min : ∀ D' : (v : P) → Finset (Fin (d v)), Valid D' →
      ∑ v : P, (D v).card ≤ ∑ v : P, (D' v).card := by
    intro D' hD'
    rw [hD_sum]
    exact Nat.find_min' hex_valid ⟨D', hD', rfl⟩
  let okD (x : H) : Prop := ok x ∧ ∀ v, x v ∈ D v
  have hokD_closed : ∀ x y z, okD x → okD y → okD z → okD (fun v => op v (x v) (y v) (z v)) := by
    intro x y z hx hy hz
    refine ⟨hclosed x y z hx.1 hy.1 hz.1, fun v => ?_⟩
    dsimp only
    rcases hcons v (x v) (y v) (z v) with h | h | h <;> rw [h]
    · exact hx.2 v
    · exact hy.2 v
    · exact hz.2 v
  let Supp (v : P) (a : Fin (d v)) : Set Word :=
    {g : Word | ∃ x : H, okD x ∧ (∀ i, (x (port i)).val = (g i).toNat) ∧ x v = a}
  have hpriv : ∀ (v : P), ∀ a ∈ D v, ∃ g : Word, ∀ b ∈ D v, g ∈ Supp v b → b = a := by
    intro v a ha
    by_contra hno
    push Not at hno
    let D' : (w : P) → Finset (Fin (d w)) := fun w => if h : w = v then h ▸ (D v).erase a else D w
    have hD'_valid : Valid D' := by
      intro g
      obtain ⟨b, hbD, ⟨x, hxD, hxg, hxb⟩, hba⟩ := hno g
      refine ⟨x, hxD.1, ?_, hxg⟩
      intro w
      dsimp only [D']
      by_cases hwv : w = v
      · subst hwv; rw [dite_eq_left rfl]; exact Finset.mem_erase.mpr ⟨hxb.symm ▸ hba, hxD.2 w⟩
      · rw [dite_eq_right hwv]; exact hxD.2 w
    have hD'_lt : ∑ w : P, (D' w).card < ∑ w : P, (D w).card := by
      apply Finset.sum_lt_sum
      · intro w _
        dsimp only [D']
        by_cases hwv : w = v
        · subst hwv; rw [dite_eq_left rfl]; exact Finset.card_le_card (Finset.erase_subset _ _)
        · rw [dite_eq_right hwv]
      · refine ⟨v, Finset.mem_univ _, ?_⟩
        dsimp only [D']; rw [dite_eq_left rfl]
        have := Finset.card_erase_add_one ha
        omega
    have hge := hD_min D' hD'_valid
    omega
  have hpin : ∀ v : P, ∃ Jv : Finset I,
      Jv.card ≤ 2 ∧ (D v).card = 2 ^ Jv.card ∧
      (∀ g : Word, ∃! a : Fin (d v), a ∈ D v ∧ g ∈ Supp v a) ∧
      (∀ a ∈ D v, ∀ g h : Word, g ∈ Supp v a → (h ∈ Supp v a ↔ ∀ i ∈ Jv, g i = h i)) := by
    intro v
    apply analyze_pin (D v) (op v) (hmaj v) (hcons v) (Supp v)
    · intro g; obtain ⟨x, hx, hxD, hxg⟩ := hD_valid g
      exact ⟨x v, hxD v, ⟨x, ⟨hx, hxD⟩, hxg, rfl⟩⟩
    · intro a b c g1 g2 g3 ⟨x1, hx1, hg1, hv1⟩ ⟨x2, hx2, hg2, hv2⟩ ⟨x3, hx3, hg3, hv3⟩
      refine ⟨fun w => op w (x1 w) (x2 w) (x3 w), hokD_closed x1 x2 x3 hx1 hx2 hx3, ?_, ?_⟩
      · intro i; exact op_val_med (op (port i)) (hmaj (port i)) (hg1 i) (hg2 i) (hg3 i)
      · dsimp only; rw [hv1, hv2, hv3]
    · exact hpriv v
  let J : P → Finset I := fun v => (hpin v).choose
  let pick : Word → H := fun g v => ((hpin v).choose_spec.2.2.1 g).choose
  have hpick_spec : ∀ g v, pick g v ∈ D v ∧ g ∈ Supp v (pick g v) :=
    fun g v => ((hpin v).choose_spec.2.2.1 g).choose_spec.1
  have hpick_uniq : ∀ g v a, a ∈ D v → g ∈ Supp v a → a = pick g v :=
    fun g v a ha hg => ((hpin v).choose_spec.2.2.1 g).choose_spec.2 a ⟨ha, hg⟩
  refine ⟨D, J, pick, ?_, ?_⟩
  · intro v
    refine ⟨(hpin v).choose_spec.1, (hpin v).choose_spec.2.1, ?_⟩
    intro g h
    have haD := (hpick_spec g v).1
    have hg_in := (hpick_spec g v).2
    have hiff := (hpin v).choose_spec.2.2.2 (pick g v) haD g h hg_in
    constructor
    · intro heq
      have hh_in : h ∈ Supp v (pick g v) := heq ▸ (hpick_spec h v).2
      exact hiff.mp hh_in
    · intro hagree
      exact hpick_uniq h v (pick g v) haD (hiff.mpr hagree)
  · intro g h
    constructor
    · rintro ⟨hok, hD, hg⟩
      funext v
      exact hpick_uniq g v (h v) (hD v) ⟨h, ⟨hok, hD⟩, hg, rfl⟩
    · rintro rfl
      obtain ⟨x, hx, hxD, hxg⟩ := hD_valid g
      have hxeq : x = pick g := by
        funext v
        exact hpick_uniq g v (x v) (hxD v) ⟨x, ⟨hx, hxD⟩, hxg, rfl⟩
      rw [← hxeq]
      exact ⟨hx, hxD, hxg⟩


open Classical in
theorem main_proof_61184 :
    ∀ n k : Nat, let P := Fin n
      let I := Fin k
      ∀ (G : SimpleGraph P) (d : P → Nat) (L B : I → P)
        (op : (v : P) → Fin (d v) → Fin (d v) → Fin (d v) → Fin (d v)),
        (∀ v, 0 < d v) → Function.Injective (Sum.elim L B) →
        (∀ v a b, op v a a b = a ∧ op v a b a = a ∧ op v b a a = a) →
        (∀ v a b c, op v a b c = a ∨ op v a b c = b ∨ op v a b c = c) →
        let H := (v : P) → Fin (d v)
        let square := fun v => ∃ e : Bool × Bool → Fin (d v), Function.Injective e ∧
          ∀ a b c, op v (e a) (e b) (e c) =
            e (med a.1 b.1 c.1, med a.2 b.2 c.2)
        let budget := fun v => if d v < 2 then 0 else
          if (∃ i, L i = v ∨ B i = v) ∨ ¬ square v then 1 else 2
        (∃ (A : (v : P) → Fin (d v) → Prop)
          (R : (u v : P) → Fin (d u) → Fin (d v) → Prop),
          let ok := fun x : H => (∀ v, A v (x v)) ∧ (∀ u v, G.Adj u v → R u v (x u) (x v))
          (∀ x y z, ok x → ok y → ok z → ok (fun v => op v (x v) (y v) (z v))) ∧
          (∃ x, ok x) ∧
          (∀ x, ok x → ∀ i, (x (L i)).val < 2 ∧ (x (B i)).val = (x (L i)).val) ∧
          (∀ i (a : Bool), ∃ x, ok x ∧ (x (L i)).val = a.toNat) ∧
          (∀ i j, i ≠ j → ∀ a b : Bool, ∃ x, ok x ∧ (x (L i)).val = a.toNat ∧
            (x (L j)).val = b.toNat)) ↔
        ∃ T : I → Finset P,
          (∀ v, (Finset.univ.filter (fun i => v ∈ T i)).card ≤ budget v) ∧
          ∀ i, L i ∈ T i ∧ B i ∈ T i ∧ ∀ U : Finset P, L i ∈ U → B i ∉ U →
            ∃ u ∈ T i, ∃ v ∈ T i, u ∈ U ∧ v ∉ U ∧ G.Adj u v := by
  intro n k P I G d L B op hd hinjLB hmaj hcons H square budget
  let Word := I → Bool
  constructor
  · rintro ⟨A, R, hclosed, hne, hterm, h1ary, h2ary⟩
    let ok : H → Prop := fun x => (∀ v, A v (x v)) ∧ (∀ u v, G.Adj u v → R u v (x u) (x v))
    obtain ⟨D, J, pick, hJprop, hpick_iff⟩ := core_61183 n k d ok L op hmaj hcons hclosed hne
      (fun x hx i => (hterm x hx i).1) h1ary h2ary
    have hpick_ok : ∀ g : Word, ok (pick g) ∧ (∀ v, pick g v ∈ D v) ∧
        (∀ i, (pick g (L i)).val = (g i).toNat) :=
      fun g => (hpick_iff g (pick g)).mpr rfl
    have hpick_med : ∀ g1 g2 g3 : Word,
        pick (fun i => med (g1 i) (g2 i) (g3 i)) = fun v => op v (pick g1 v) (pick g2 v) (pick g3 v) := by
      intro g1 g2 g3
      symm
      rw [← hpick_iff]
      refine ⟨hclosed _ _ _ (hpick_ok g1).1 (hpick_ok g2).1 (hpick_ok g3).1, ?_, ?_⟩
      · intro v
        rcases hcons v (pick g1 v) (pick g2 v) (pick g3 v) with h | h | h <;> rw [h]
        · exact (hpick_ok g1).2.1 v
        · exact (hpick_ok g2).2.1 v
        · exact (hpick_ok g3).2.1 v
      · intro i
        exact op_val_med (op (L i)) (hmaj (L i))
          ((hpick_ok g1).2.2 i) ((hpick_ok g2).2.2 i) ((hpick_ok g3).2.2 i)
    have hJ_term : ∀ (i : I) (v : P), (∀ g : Word, (pick g v).val = (g i).toNat) → J v = {i} := by
      intro i v hval
      ext j
      simp only [Finset.mem_singleton]
      constructor
      · intro hjJ
        by_contra hji
        let g0 : Word := fun _ => false
        let g1 : Word := fun r => if r = j then true else false
        have hpeq : pick g0 v = pick g1 v := by
          apply Fin.ext; rw [hval g0, hval g1]; simp [g0, g1, Ne.symm hji]
        have hagree := ((hJprop v).2.2 g0 g1).mp hpeq j hjJ
        simp [g0, g1] at hagree
      · intro hji; subst hji
        by_contra hni
        let g0 : Word := fun _ => false
        let g1 : Word := fun r => if r = j then true else false
        have hpeq : pick g0 v = pick g1 v := by
          rw [(hJprop v).2.2]
          intro r hrJ
          have hri : r ≠ j := fun h => hni (h ▸ hrJ)
          simp [g0, g1, hri]
        have hveq := congrArg Fin.val hpeq
        rw [hval g0, hval g1] at hveq
        simp [g0, g1] at hveq
    have hJL : ∀ i : I, J (L i) = {i} := fun i => hJ_term i (L i) (fun g => (hpick_ok g).2.2 i)
    have hJB : ∀ i : I, J (B i) = {i} := fun i => hJ_term i (B i) (fun g =>
      (hterm (pick g) (hpick_ok g).1 i).2.trans ((hpick_ok g).2.2 i))
    let T : I → Finset P := fun i => Finset.univ.filter (fun v => i ∈ J v)
    have hfilt_eq : ∀ v : P, Finset.univ.filter (fun i => v ∈ T i) = J v := by
      intro v; ext i; simp [T]
    refine ⟨T, ?_, ?_⟩
    · intro v
      rw [hfilt_eq v]
      have hle2 : (J v).card ≤ 2 := (hJprop v).1
      have hpow_le : 2 ^ (J v).card ≤ d v := by
        rw [← (hJprop v).2.1]
        simpa [Fintype.card_fin] using Finset.card_le_univ (D v)
      dsimp [budget]
      by_cases hd2 : d v < 2
      · rw [ite_eq_left hd2]
        by_contra hpos
        have : 2 ^ 1 ≤ 2 ^ (J v).card := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · rw [ite_eq_right hd2]
        by_cases hcond : (∃ i, L i = v ∨ B i = v) ∨ ¬ square v
        · rw [ite_eq_left hcond]
          rcases hcond with ⟨i, rfl | rfl⟩ | hnsq
          · rw [hJL i, Finset.card_singleton]
          · rw [hJB i, Finset.card_singleton]
          · by_contra hgt1
            have hJ2 : (J v).card = 2 := by omega
            obtain ⟨i1, i2, hi12, hJeq⟩ := Finset.card_eq_two.mp hJ2
            apply hnsq
            let mkW (p : Bool × Bool) : Word := fun i => if i = i1 then p.1 else if i = i2 then p.2 else false
            let e : Bool × Bool → Fin (d v) := fun p => pick (mkW p) v
            refine ⟨e, ?_, ?_⟩
            · intro p1 p2 heq
              have hagree := ((hJprop v).2.2 (mkW p1) (mkW p2)).mp heq
              have h1 := hagree i1 (hJeq ▸ Finset.mem_insert_self _ _)
              have h2 := hagree i2 (hJeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              simp only [mkW, ↓reduceIte, hi12.symm] at h1 h2
              exact Prod.ext h1 h2
            · intro a b c
              have hm := congrFun (hpick_med (mkW a) (mkW b) (mkW c)) v
              dsimp [e]
              rw [← hm, (hJprop v).2.2]
              intro i hiJ
              rw [hJeq] at hiJ; simp only [Finset.mem_insert, Finset.mem_singleton] at hiJ
              rcases hiJ with rfl | rfl
              · simp [mkW]
              · simp [mkW, hi12.symm]
        · rw [ite_eq_right hcond]; exact hle2
    · intro i
      refine ⟨by simp [T, hJL i], by simp [T, hJB i], ?_⟩
      intro U hLU hBU
      by_contra hno
      push Not at hno
      let g0 : Word := fun _ => false
      let g1 : Word := fun r => if r = i then true else false
      let h : H := fun v => if v ∈ U then pick g0 v else pick g1 v
      have hok_h : ok h := by
        refine ⟨?_, ?_⟩
        · intro v; dsimp [h]; split_ifs
          · exact (hpick_ok g0).1.1 v
          · exact (hpick_ok g1).1.1 v
        · intro u v huv
          dsimp [h]
          by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
          · rw [ite_eq_left hu, ite_eq_left hv]; exact (hpick_ok g0).1.2 u v huv
          · rw [ite_eq_left hu, ite_eq_right hv]
            by_cases huT : u ∈ T i
            · have hvT : v ∉ T i := fun hvT => hno u huT v hvT hu hv huv
              have hvJ : i ∉ J v := by simpa [T] using hvT
              have heq : pick g1 v = pick g0 v := by
                rw [(hJprop v).2.2]; intro r hrJ
                have hri : r ≠ i := fun h => hvJ (h ▸ hrJ)
                simp [g0, g1, hri]
              rw [heq]; exact (hpick_ok g0).1.2 u v huv
            · have huJ : i ∉ J u := by simpa [T] using huT
              have heq : pick g0 u = pick g1 u := by
                rw [(hJprop u).2.2]; intro r hrJ
                have hri : r ≠ i := fun h => huJ (h ▸ hrJ)
                simp [g0, g1, hri]
              rw [heq]; exact (hpick_ok g1).1.2 u v huv
          · rw [ite_eq_right hu, ite_eq_left hv]
            by_cases hvT : v ∈ T i
            · have huT : u ∉ T i := fun huT => hno v hvT u huT hv hu (SimpleGraph.Adj.symm huv)
              have huJ : i ∉ J u := by simpa [T] using huT
              have heq : pick g1 u = pick g0 u := by
                rw [(hJprop u).2.2]; intro r hrJ
                have hri : r ≠ i := fun h => huJ (h ▸ hrJ)
                simp [g0, g1, hri]
              rw [heq]; exact (hpick_ok g0).1.2 u v huv
            · have hvJ : i ∉ J v := by simpa [T] using hvT
              have heq : pick g0 v = pick g1 v := by
                rw [(hJprop v).2.2]; intro r hrJ
                have hri : r ≠ i := fun h => hvJ (h ▸ hrJ)
                simp [g0, g1, hri]
              rw [heq]; exact (hpick_ok g1).1.2 u v huv
          · rw [ite_eq_right hu, ite_eq_right hv]; exact (hpick_ok g1).1.2 u v huv
      have hBL := (hterm h hok_h i).2
      dsimp [h] at hBL
      rw [ite_eq_right hBU, ite_eq_left hLU] at hBL
      rw [(hterm (pick g1) (hpick_ok g1).1 i).2, (hpick_ok g1).2.2 i, (hpick_ok g0).2.2 i] at hBL
      simp [g0, g1] at hBL
  · rintro ⟨T, hbud, hT⟩
    let J : P → Finset I := fun v => Finset.univ.filter (fun i => v ∈ T i)
    have hJL : ∀ i : I, J (L i) = {i} ∧ 2 ≤ d (L i) := by
      intro i
      have hiJ : i ∈ J (L i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hT i).1⟩
      have hpos : 1 ≤ (J (L i)).card := Finset.card_pos.mpr ⟨i, hiJ⟩
      have hle : (J (L i)).card ≤ budget (L i) := hbud (L i)
      dsimp [budget] at hle
      have hd2 : 2 ≤ d (L i) := by
        by_contra hlt; push Not at hlt; rw [ite_eq_left hlt] at hle; omega
      have hterm_i : (∃ j, L j = L i ∨ B j = L i) ∨ ¬ square (L i) := Or.inl ⟨i, Or.inl rfl⟩
      rw [ite_eq_right (by omega : ¬ d (L i) < 2), ite_eq_left hterm_i] at hle
      have hcard1 : (J (L i)).card = 1 := by omega
      have hsub : ({i} : Finset I) ⊆ J (L i) := Finset.singleton_subset_iff.mpr hiJ
      exact ⟨(Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; omega)).symm, hd2⟩
    have hJB : ∀ i : I, J (B i) = {i} ∧ 2 ≤ d (B i) := by
      intro i
      have hiJ : i ∈ J (B i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hT i).2.1⟩
      have hpos : 1 ≤ (J (B i)).card := Finset.card_pos.mpr ⟨i, hiJ⟩
      have hle : (J (B i)).card ≤ budget (B i) := hbud (B i)
      dsimp [budget] at hle
      have hd2 : 2 ≤ d (B i) := by
        by_contra hlt; push Not at hlt; rw [ite_eq_left hlt] at hle; omega
      have hterm_i : (∃ j, L j = B i ∨ B j = B i) ∨ ¬ square (B i) := Or.inl ⟨i, Or.inr rfl⟩
      rw [ite_eq_right (by omega : ¬ d (B i) < 2), ite_eq_left hterm_i] at hle
      have hcard1 : (J (B i)).card = 1 := by omega
      have hsub : ({i} : Finset I) ⊆ J (B i) := Finset.singleton_subset_iff.mpr hiJ
      exact ⟨(Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; omega)).symm, hd2⟩
    have hex_emb : ∀ v : P, ∃ emb : (J v → Bool) → Fin (d v),
        Function.Injective emb ∧
        (∀ f1 f2 f3, op v (emb f1) (emb f2) (emb f3) = emb (fun i => med (f1 i) (f2 i) (f3 i))) ∧
        (∀ i (hi : i ∈ J v), (J v).card = 1 → ∀ f, (emb f).val = (f ⟨i, hi⟩).toNat) := by
      intro v
      have hle : (J v).card ≤ budget v := hbud v
      dsimp [budget] at hle
      by_cases h0 : (J v).card = 0
      · refine ⟨fun _ => ⟨0, hd v⟩, ?_, ?_, ?_⟩
        · intro f1 f2 _; funext ⟨i, hi⟩
          have : J v = ∅ := Finset.card_eq_zero.mp h0
          rw [this] at hi; exact absurd hi (Finset.notMem_empty _)
        · intro _ _ _; exact (hmaj v ⟨0, hd v⟩ ⟨0, hd v⟩).1
        · intro _ _ h1; omega
      · have hd2 : 2 ≤ d v := by
          by_contra hlt; push Not at hlt; rw [ite_eq_left hlt] at hle; omega
        by_cases h1 : (J v).card = 1
        · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp h1
          have hi0J : i0 ∈ J v := hi0 ▸ Finset.mem_singleton_self i0
          let emb : (J v → Bool) → Fin (d v) := fun f =>
            ⟨(f ⟨i0, hi0J⟩).toNat, by cases f ⟨i0, hi0J⟩ <;> simp <;> omega⟩
          refine ⟨emb, ?_, ?_, ?_⟩
          · intro f1 f2 heq
            have hv := congrArg Fin.val heq
            dsimp [emb] at hv
            have hbe : f1 ⟨i0, hi0J⟩ = f2 ⟨i0, hi0J⟩ := by
              cases ha : f1 ⟨i0, hi0J⟩ <;> cases hb : f2 ⟨i0, hi0J⟩ <;> simp_all
            funext ⟨j, hj⟩
            have hji0 : j = i0 := Finset.mem_singleton.mp (hi0 ▸ hj)
            subst hji0; exact hbe
          · intro f1 f2 f3
            apply Fin.ext
            exact op_val_med (op v) (hmaj v) rfl rfl rfl
          · intro i hi _ f
            have hii0 : i = i0 := Finset.mem_singleton.mp (hi0 ▸ hi)
            subst hii0; rfl
        · have hcond_false : ¬ ((∃ i, L i = v ∨ B i = v) ∨ ¬ square v) := by
            intro hc; rw [ite_eq_right (by omega : ¬ d v < 2), ite_eq_left hc] at hle; omega
          have hsq : square v := by tauto
          have h2 : (J v).card = 2 := by
            rw [ite_eq_right (by omega : ¬ d v < 2), ite_eq_right hcond_false] at hle; omega
          obtain ⟨i1, i2, hi12, hJeq⟩ := Finset.card_eq_two.mp h2
          obtain ⟨e, he_inj, he_op⟩ := hsq
          have hi1J : i1 ∈ J v := hJeq ▸ Finset.mem_insert_self _ _
          have hi2J : i2 ∈ J v := hJeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          let emb : (J v → Bool) → Fin (d v) := fun f => e (f ⟨i1, hi1J⟩, f ⟨i2, hi2J⟩)
          refine ⟨emb, ?_, ?_, fun _ _ h1' => by omega⟩
          · intro f1 f2 heq
            have hpeq := he_inj heq
            funext ⟨j, hj⟩
            rw [hJeq] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact congrArg Prod.fst hpeq
            · exact congrArg Prod.snd hpeq
          · intro f1 f2 f3
            exact he_op _ _ _
    let emb (v : P) : (J v → Bool) → Fin (d v) := (hex_emb v).choose
    have hemb_inj : ∀ v, Function.Injective (emb v) := fun v => (hex_emb v).choose_spec.1
    have hemb_op : ∀ v f1 f2 f3, op v (emb v f1) (emb v f2) (emb v f3) =
        emb v (fun i => med (f1 i) (f2 i) (f3 i)) := fun v => (hex_emb v).choose_spec.2.1
    have hemb_val1 : ∀ v i (hi : i ∈ J v), (J v).card = 1 → ∀ f, (emb v f).val = (f ⟨i, hi⟩).toNat :=
      fun v => (hex_emb v).choose_spec.2.2
    let A : (v : P) → Fin (d v) → Prop := fun v a => ∃ f : J v → Bool, emb v f = a
    let R : (u v : P) → Fin (d u) → Fin (d v) → Prop := fun u v a b =>
      ∃ (f : J u → Bool) (g : J v → Bool), emb u f = a ∧ emb v g = b ∧
        ∀ i (hu : i ∈ J u) (hv : i ∈ J v), f ⟨i, hu⟩ = g ⟨i, hv⟩
    let ok : H → Prop := fun x => (∀ v, A v (x v)) ∧ (∀ u v, G.Adj u v → R u v (x u) (x v))
    have hmk_ok : ∀ w : Word, ok (fun v => emb v (fun i => w i.1)) ∧
        ∀ i, (emb (L i) (fun r => w r.1)).val = (w i).toNat := by
      intro w
      refine ⟨⟨fun v => ⟨fun i => w i.1, rfl⟩, fun u v _ =>
        ⟨fun i => w i.1, fun i => w i.1, rfl, rfl, fun _ _ _ => rfl⟩⟩, ?_⟩
      intro i
      have hiJ : i ∈ J (L i) := by rw [(hJL i).1]; exact Finset.mem_singleton_self _
      have hc1 : (J (L i)).card = 1 := by rw [(hJL i).1, Finset.card_singleton]
      exact hemb_val1 (L i) i hiJ hc1 _
    refine ⟨A, R, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z hx hy hz
      refine ⟨?_, ?_⟩
      · intro v
        obtain ⟨fx, hfx⟩ := hx.1 v
        obtain ⟨fy, hfy⟩ := hy.1 v
        obtain ⟨fz, hfz⟩ := hz.1 v
        refine ⟨fun i => med (fx i) (fy i) (fz i), ?_⟩
        rw [← hemb_op, hfx, hfy, hfz]
      · intro u v huv
        obtain ⟨fxu, fxv, hxu, hxv, hxeq⟩ := hx.2 u v huv
        obtain ⟨fyu, fyv, hyu, hyv, hyeq⟩ := hy.2 u v huv
        obtain ⟨fzu, fzv, hzu, hzv, hzeq⟩ := hz.2 u v huv
        refine ⟨fun i => med (fxu i) (fyu i) (fzu i), fun i => med (fxv i) (fyv i) (fzv i), ?_, ?_, ?_⟩
        · rw [← hemb_op, hxu, hyu, hzu]
        · rw [← hemb_op, hxv, hyv, hzv]
        · intro i hu hv; dsimp only; rw [hxeq i hu hv, hyeq i hu hv, hzeq i hu hv]
    · exact ⟨_, (hmk_ok (fun _ => false)).1⟩
    · intro x hx i
      let fv (v : P) : J v → Bool := (hx.1 v).choose
      have hfv : ∀ v, emb v (fv v) = x v := fun v => (hx.1 v).choose_spec
      have hiL : i ∈ J (L i) := by rw [(hJL i).1]; exact Finset.mem_singleton_self _
      have hiB : i ∈ J (B i) := by rw [(hJB i).1]; exact Finset.mem_singleton_self _
      have hcL : (J (L i)).card = 1 := by rw [(hJL i).1, Finset.card_singleton]
      have hcB : (J (B i)).card = 1 := by rw [(hJB i).1, Finset.card_singleton]
      have hxL : (x (L i)).val = (fv (L i) ⟨i, hiL⟩).toNat := by
        rw [← hfv (L i)]; exact hemb_val1 (L i) i hiL hcL _
      have hxB : (x (B i)).val = (fv (B i) ⟨i, hiB⟩).toNat := by
        rw [← hfv (B i)]; exact hemb_val1 (B i) i hiB hcB _
      refine ⟨by rw [hxL]; cases fv (L i) ⟨i, hiL⟩ <;> decide, ?_⟩
      rw [hxB, hxL]
      congr 1
      by_contra hne_val
      let U : Finset P := (T i).filter (fun v => ∃ hv : i ∈ J v, fv v ⟨i, hv⟩ = fv (L i) ⟨i, hiL⟩)
      have hLU : L i ∈ U := Finset.mem_filter.mpr ⟨(hT i).1, hiL, rfl⟩
      have hBU : B i ∉ U := by
        intro hmem
        obtain ⟨hv, heq⟩ := (Finset.mem_filter.mp hmem).2
        exact hne_val heq
      obtain ⟨u, huT, v, hvT, huU, hvU, huv⟩ := (hT i).2.2 U hLU hBU
      obtain ⟨gu, gv, hgu, hgv, hgeq⟩ := hx.2 u v huv
      have hgu_eq : gu = fv u := hemb_inj u (hgu.trans (hfv u).symm)
      have hgv_eq : gv = fv v := hemb_inj v (hgv.trans (hfv v).symm)
      have huJ : i ∈ J u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huT⟩
      have hvJ : i ∈ J v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩
      have hagree : fv u ⟨i, huJ⟩ = fv v ⟨i, hvJ⟩ := by
        rw [← hgu_eq, ← hgv_eq]; exact hgeq i huJ hvJ
      obtain ⟨_, hu_val⟩ := (Finset.mem_filter.mp huU).2
      apply hvU
      exact Finset.mem_filter.mpr ⟨hvT, hvJ, hagree.symm.trans hu_val⟩
    · intro i a
      let w : Word := fun _ => a
      exact ⟨_, (hmk_ok w).1, (hmk_ok w).2 i⟩
    · intro i j hij a b
      let w : Word := fun r => if r = i then a else b
      refine ⟨_, (hmk_ok w).1, ?_, ?_⟩
      · simpa [w] using (hmk_ok w).2 i
      · simpa [w, hij.symm] using (hmk_ok w).2 j

end PEqualNP.Outside.L_meta_61184

theorem PEqualNP.Outside.L_meta_61184 :
(
letI : ∀ X : Prop, Decidable X := Classical.propDecidable
∀ n k : Nat, let P := Fin n
  let I := Fin k
  ∀ (G : SimpleGraph P) (d : P → Nat) (L B : I → P)
    (op : (v : P) → Fin (d v) → Fin (d v) → Fin (d v) → Fin (d v)),
    (∀ v, 0 < d v) → Function.Injective (Sum.elim L B) →
    (∀ v a b, op v a a b = a ∧ op v a b a = a ∧ op v b a a = a) →
    (∀ v a b c, op v a b c = a ∨ op v a b c = b ∨ op v a b c = c) →
    let H := (v : P) → Fin (d v)
    let med := fun (a b c : Bool) => (a && b) || (b && c) || (c && a)
    let square := fun v => ∃ e : Bool × Bool → Fin (d v), Function.Injective e ∧
      ∀ a b c, op v (e a) (e b) (e c) =
        e (med a.1 b.1 c.1, med a.2 b.2 c.2)
    let budget := fun v => if d v < 2 then 0 else
      if (∃ i, L i = v ∨ B i = v) ∨ ¬ square v then 1 else 2
    (∃ (A : (v : P) → Fin (d v) → Prop)
      (R : (u v : P) → Fin (d u) → Fin (d v) → Prop),
      let ok := fun x : H => (∀ v, A v (x v)) ∧ (∀ u v, G.Adj u v → R u v (x u) (x v))
      (∀ x y z, ok x → ok y → ok z → ok (fun v => op v (x v) (y v) (z v))) ∧
      (∃ x, ok x) ∧
      (∀ x, ok x → ∀ i, (x (L i)).val < 2 ∧ (x (B i)).val = (x (L i)).val) ∧
      (∀ i (a : Bool), ∃ x, ok x ∧ (x (L i)).val = a.toNat) ∧
      (∀ i j, i ≠ j → ∀ a b : Bool, ∃ x, ok x ∧ (x (L i)).val = a.toNat ∧
        (x (L j)).val = b.toNat)) ↔
    ∃ T : I → Finset P,
      (∀ v, (Finset.univ.filter (fun i => v ∈ T i)).card ≤ budget v) ∧
      ∀ i, L i ∈ T i ∧ B i ∈ T i ∧ ∀ U : Finset P, L i ∈ U → B i ∉ U →
        ∃ u ∈ T i, ∃ v ∈ T i, u ∈ U ∧ v ∉ U ∧ G.Adj u v
) := by
  intro n k P I G d L B op hd hinjLB hmaj hcons H med square budget
  have hiff := PEqualNP.Outside.L_meta_61184.main_proof_61184 n k G d L B op hd hinjLB hmaj hcons
  refine hiff.trans ?_
  have hite : ∀ {p q : Prop} (dp : Decidable p) (dq : Decidable q) {a1 a2 b1 b2 : ℕ},
      (p ↔ q) → a1 = a2 → b1 = b2 → (@ite ℕ p dp a1 b1) = (@ite ℕ q dq a2 b2) := by
    intro p q dp dq a1 a2 b1 b2 h ha hb
    by_cases hp : p
    · rw [ite_eq_left hp, ite_eq_left (h.mp hp), ha]
    · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq)), hb]
  constructor
  · rintro ⟨T, h1, h2⟩
    refine ⟨T, fun v => ?_, h2⟩
    have hv := h1 v
    convert hv using 1
    · congr 1; ext i; simp
    · dsimp only [budget]
      exact hite _ _ Iff.rfl rfl (hite _ _ Iff.rfl rfl rfl)
  · rintro ⟨T, h1, h2⟩
    refine ⟨T, fun v => ?_, h2⟩
    have hv := h1 v
    convert hv using 1
    · congr 1; ext i; simp
    · dsimp only [budget]
      exact hite _ _ Iff.rfl rfl (hite _ _ Iff.rfl rfl rfl)
