import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_2876_aux

open Classical in
lemma exists_half_private {n q : ℕ} (u v : Fin q → Fin n)
    (inside : Fin q → Prop) (S : Finset (Fin n))
    (hS : ∀ x ∈ S, ∃ e : Fin q, inside e ∧ (x = u e ∨ x = v e)) :
    ∃ I : Finset (Fin n), I ⊆ S ∧ S.card ≤ 2 * I.card ∧
      ∀ x ∈ I, ∃ e : Fin q, inside e ∧ (x = u e ∨ x = v e) ∧
        ∀ y ∈ I, (y = u e ∨ y = v e) ↔ y = x := by
  let adj : Fin n → Fin n → Prop := fun x y =>
    x ≠ y ∧ ∃ e : Fin q, inside e ∧ ((u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x))
  have hadj_symm : ∀ x y, adj x y → adj y x := by
    intro x y ⟨hne, e, hin, h⟩
    exact ⟨hne.symm, e, hin, h.symm⟩
  let Sn := S.filter (fun x => ∃ y ∈ S, adj x y)
  let Si := S.filter (fun x => ¬ ∃ y ∈ S, adj x y)
  have hSsplit : S.card = Sn.card + Si.card := by
    have hdisj : Disjoint Sn Si := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Sn, Si, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext x; simp only [Sn, Si, Finset.mem_union, Finset.mem_filter]
    by_cases h : ∃ y ∈ S, adj x y <;> simp [h]
  let cut : Finset (Fin n) → ℕ := fun A =>
    ((A ×ˢ (Sn \ A)).filter (fun p => adj p.1 p.2)).card
  have hne_pow : Sn.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset Sn⟩
  obtain ⟨A, hA_pow, hA_max⟩ := Finset.exists_max_image Sn.powerset cut hne_pow
  have hA_sub : A ⊆ Sn := Finset.mem_powerset.mp hA_pow
  let B := Sn \ A
  have hSn_split : Sn.card = A.card + B.card :=
    (Finset.card_sdiff_add_card_eq_card hA_sub).symm.trans (Nat.add_comm _ _)
  have hA_opp : ∀ x ∈ A, ∃ y ∈ B, adj x y := by
    intro x hxA
    by_contra hno
    push Not at hno
    have hxSn : x ∈ Sn := hA_sub hxA
    simp only [Sn, Finset.mem_filter] at hxSn
    obtain ⟨y, hyS, hxy⟩ := hxSn.2
    have hySn : y ∈ Sn := by
      simp only [Sn, Finset.mem_filter]
      exact ⟨hyS, x, hxSn.1, hadj_symm x y hxy⟩
    have hyA : y ∈ A := by
      by_contra hyB
      exact hno y (Finset.mem_sdiff.mpr ⟨hySn, hyB⟩) hxy
    let A' := A.erase x
    have hA'_pow : A' ∈ Sn.powerset :=
      Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset x A) hA_sub)
    have hsub_cut : (A ×ˢ B).filter (fun p => adj p.1 p.2) ⊆
        (A' ×ˢ (Sn \ A')).filter (fun p => adj p.1 p.2) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, B, A', Finset.mem_erase, Finset.mem_sdiff] at hp ⊢
      refine ⟨⟨⟨?_, hp.1.1⟩, ⟨hp.1.2.1, fun h => hp.1.2.2 h.2⟩⟩, hp.2⟩
      intro hpx; subst hpx
      exact hno p.2 (Finset.mem_sdiff.mpr hp.1.2) hp.2
    have hnew : (y, x) ∈ (A' ×ˢ (Sn \ A')).filter (fun p => adj p.1 p.2) := by
      simp only [Finset.mem_filter, Finset.mem_product, A', Finset.mem_erase, Finset.mem_sdiff]
      exact ⟨⟨⟨hxy.1.symm, hyA⟩, ⟨hA_sub hxA, fun h => h.1 rfl⟩⟩, hadj_symm x y hxy⟩
    have hnot : (y, x) ∉ (A ×ˢ B).filter (fun p => adj p.1 p.2) := by
      simp only [Finset.mem_filter, Finset.mem_product, B, Finset.mem_sdiff]
      intro h; exact h.1.2.2 hxA
    have hlt : cut A < cut A' := by
      dsimp [cut, B]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_cut, fun heq => hnot (heq ▸ hnew)⟩)
    have hge := hA_max A' hA'_pow
    omega
  have hB_opp : ∀ x ∈ B, ∃ y ∈ A, adj x y := by
    intro x hxB
    by_contra hno
    push Not at hno
    have hxSn : x ∈ Sn := (Finset.mem_sdiff.mp hxB).1
    have hxA : x ∉ A := (Finset.mem_sdiff.mp hxB).2
    simp only [Sn, Finset.mem_filter] at hxSn
    obtain ⟨y, hyS, hxy⟩ := hxSn.2
    have hySn : y ∈ Sn := by
      simp only [Sn, Finset.mem_filter]
      exact ⟨hyS, x, hxSn.1, hadj_symm x y hxy⟩
    have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨hySn, fun hyA => hno y hyA hxy⟩
    let A' := insert x A
    have hA'_pow : A' ∈ Sn.powerset :=
      Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hxB).1, hA_sub⟩)
    have hsub_cut : (A ×ˢ B).filter (fun p => adj p.1 p.2) ⊆
        (A' ×ˢ (Sn \ A')).filter (fun p => adj p.1 p.2) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, B, A', Finset.mem_insert, Finset.mem_sdiff] at hp ⊢
      refine ⟨⟨Or.inr hp.1.1, ⟨hp.1.2.1, ?_⟩⟩, hp.2⟩
      rintro (rfl | hpA)
      · exact hno p.1 hp.1.1 (hadj_symm p.1 p.2 hp.2)
      · exact hp.1.2.2 hpA
    have hnew : (x, y) ∈ (A' ×ˢ (Sn \ A')).filter (fun p => adj p.1 p.2) := by
      simp only [Finset.mem_filter, Finset.mem_product, A', Finset.mem_insert, Finset.mem_sdiff]
      refine ⟨⟨Or.inl trivial, ⟨hySn, ?_⟩⟩, hxy⟩
      rintro (rfl | hyA)
      · exact hxy.1 rfl
      · exact (Finset.mem_sdiff.mp hyB).2 hyA
    have hnot : (x, y) ∉ (A ×ˢ B).filter (fun p => adj p.1 p.2) := by
      simp only [Finset.mem_filter, Finset.mem_product, B, Finset.mem_sdiff]
      intro h; exact hxA h.1.1
    have hlt : cut A < cut A' := by
      dsimp [cut, B]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_cut, fun heq => hnot (heq ▸ hnew)⟩)
    have hge := hA_max A' hA'_pow
    omega
  have hbuild : ∀ (P Q : Finset (Fin n)), P ⊆ Sn → Q ⊆ Sn → Disjoint P Q →
      (∀ x ∈ P, ∃ y ∈ Q, adj x y) → Q.card ≤ P.card → P.card + Q.card = Sn.card →
      ∃ I : Finset (Fin n), I ⊆ S ∧ S.card ≤ 2 * I.card ∧
        ∀ x ∈ I, ∃ e : Fin q, inside e ∧ (x = u e ∨ x = v e) ∧
          ∀ y ∈ I, (y = u e ∨ y = v e) ↔ y = x := by
    intro P Q hPsub hQsub hPQdisj hPopp hQP hPQsum
    let I := P ∪ Si
    have hSn_sub : Sn ⊆ S := Finset.filter_subset _ S
    have hSi_sub : Si ⊆ S := Finset.filter_subset _ S
    have hP_Si_disj : Disjoint P Si := by
      rw [Finset.disjoint_left]; intro x hxP hxSi
      have hxSn := hPsub hxP
      simp only [Sn, Si, Finset.mem_filter] at hxSn hxSi
      exact hxSi.2 hxSn.2
    have hIcard : I.card = P.card + Si.card := Finset.card_union_of_disjoint hP_Si_disj
    refine ⟨I, Finset.union_subset (Finset.Subset.trans hPsub hSn_sub) hSi_sub, by omega, ?_⟩
    intro x hxI
    rcases Finset.mem_union.mp hxI with hxP | hxSi
    · obtain ⟨z, hzQ, hxz⟩ := hPopp x hxP
      obtain ⟨hne, e, hin, hend⟩ := hxz
      refine ⟨e, hin, ?_, ?_⟩
      · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · intro y hyI
        constructor
        · intro hyuv
          have hy_cases : y = x ∨ y = z := by
            rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyuv with rfl | rfl <;> tauto
          rcases hy_cases with rfl | rfl
          · rfl
          · exfalso
            rcases Finset.mem_union.mp hyI with hzP | hzSi
            · exact Finset.disjoint_left.mp hPQdisj hzP hzQ
            · have hzSn := hQsub hzQ
              simp only [Sn, Si, Finset.mem_filter] at hzSn hzSi
              exact hzSi.2 hzSn.2
        · rintro rfl
          rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · have hxS : x ∈ S := hSi_sub hxSi
      obtain ⟨e, hin, hxuv⟩ := hS x hxS
      refine ⟨e, hin, hxuv, ?_⟩
      intro y hyI
      constructor
      · intro hyuv
        by_contra hyx
        have hyS : y ∈ S := (Finset.union_subset (Finset.Subset.trans hPsub hSn_sub) hSi_sub) hyI
        have hadj : adj x y := by
          refine ⟨Ne.symm hyx, e, hin, ?_⟩
          rcases hxuv with rfl | rfl <;> rcases hyuv with rfl | rfl
          · exact absurd rfl hyx
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hyx
        simp only [Si, Finset.mem_filter] at hxSi
        exact hxSi.2 ⟨y, hyS, hadj⟩
      · rintro rfl; exact hxuv
  by_cases hBA : B.card ≤ A.card
  · exact hbuild A B hA_sub Finset.sdiff_subset Finset.disjoint_sdiff hA_opp hBA hSn_split.symm
  · exact hbuild B A Finset.sdiff_subset hA_sub Finset.disjoint_sdiff.symm hB_opp (by omega)
      (by omega)

open Classical in
lemma region_bound {n q w N : ℕ} (hN : 0 < N) (u v : Fin q → Fin n)
    (op : Fin N → (Fin n ⊕ Fin q) ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val)
    (readBit : Fin N → Bool → Fin (2 ^ w))
    (merge : Fin N → Fin (2 ^ w) → Fin (2 ^ w) → Fin (2 ^ w))
    (out : Fin (2 ^ w) → Bool)
    (heval : ∀ bits : Fin n ⊕ Fin q → Bool, ∃ val : Fin N → Fin (2 ^ w),
      (∀ j, val j = (op j).elim (fun z => readBit j (bits z))
        (fun p => merge j (val p.1) (val p.2))) ∧
      ∀ j, j.val + 1 = N → (out (val j) = true ↔ ∀ e : Fin q, bits (Sum.inr e) = true →
        bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false))
    (A : Finset (Fin N)) :
    let boundary := Finset.univ.filter (fun i : Fin N => ∃ j a b,
      op j = Sum.inr (a, b) ∧ (i = a ∨ i = b) ∧ (i ∈ A ↔ j ∉ A))
    let inside := fun e : Fin q => ∀ i, op i = Sum.inl (Sum.inr e) → i ∈ A
    let outside := fun x : Fin n => ∀ i, op i = Sum.inl (Sum.inl x) → i ∉ A
    (Finset.univ.filter (fun x : Fin n => outside x ∧
      ∃ e : Fin q, inside e ∧ (x = u e ∨ x = v e))).card ≤ 2 * w * boundary.card := by
  intro boundary inside outside
  let V := Fin n
  let E := Fin q
  let K := V ⊕ E
  let Z := Fin (2 ^ w)
  let S : Finset V := Finset.univ.filter (fun x : V => outside x ∧ ∃ e : E, inside e ∧ (x = u e ∨ x = v e))
  obtain ⟨I, hIS, hS_le, hIpriv⟩ := exists_half_private u v inside S (by
    intro x hx; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx.2)
  let priv : ∀ x : V, x ∈ I → E := fun x hx => (hIpriv x hx).choose
  have hpriv_spec : ∀ x (hx : x ∈ I),
      inside (priv x hx) ∧ (x = u (priv x hx) ∨ x = v (priv x hx)) ∧
      ∀ y ∈ I, (y = u (priv x hx) ∨ y = v (priv x hx)) ↔ y = x :=
    fun x hx => (hIpriv x hx).choose_spec
  let eval : (K → Bool) → (Fin N → Z) := fun bits => (heval bits).choose
  have heval_rec : ∀ bits j, eval bits j = (op j).elim (fun z => readBit j (bits z))
      (fun p => merge j (eval bits p.1) (eval bits p.2)) :=
    fun bits => (heval bits).choose_spec.1
  have heval_out : ∀ bits j, j.val + 1 = N →
      (out (eval bits j) = true ↔ ∀ e : E, bits (Sum.inr e) = true →
        bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false) :=
    fun bits => (heval bits).choose_spec.2
  have heval_uniq : ∀ (bits : K → Bool) (val : Fin N → Z),
      (∀ j, val j = (op j).elim (fun z => readBit j (bits z))
        (fun p => merge j (val p.1) (val p.2))) →
      ∀ j, val j = eval bits j := by
    intro bits val hval
    have hind : ∀ m : ℕ, ∀ j : Fin N, j.val = m → val j = eval bits j := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro j hjm
        rw [hval j, heval_rec bits j]
        cases hop : op j with
        | inl z => rfl
        | inr p =>
          have hlt := hdag j p.1 p.2 hop
          dsimp
          rw [ih p.1.val (by omega) p.1 rfl, ih p.2.val (by omega) p.2 rfl]
    intro j; exact hind j.val j rfl
  let bitsOf : Finset V → Finset V → K → Bool := fun U1 U2 z =>
    match z with
    | Sum.inl x => decide (x ∈ U1)
    | Sum.inr e => decide (∃ x : V, ∃ hx : x ∈ I, x ∉ U2 ∧ e = priv x hx)
  have hacc : ∀ U : Finset V, U ⊆ I →
      ∀ e : E, bitsOf U U (Sum.inr e) = true →
        bitsOf U U (Sum.inl (u e)) = false ∧ bitsOf U U (Sum.inl (v e)) = false := by
    intro U hUI e he
    simp only [bitsOf, decide_eq_true_eq] at he
    obtain ⟨x, hxI, hxU, rfl⟩ := he
    have hsp := (hpriv_spec x hxI).2.2
    constructor
    · simp only [bitsOf, decide_eq_false_iff_not]
      intro huU
      have : u (priv x hxI) = x := (hsp _ (hUI huU)).mp (Or.inl rfl)
      rw [this] at huU; exact hxU huU
    · simp only [bitsOf, decide_eq_false_iff_not]
      intro hvU
      have : v (priv x hxI) = x := (hsp _ (hUI hvU)).mp (Or.inr rfl)
      rw [this] at hvU; exact hxU hvU
  have hsplice : ∀ U1 U2 : Finset V, U1 ⊆ I → U2 ⊆ I →
      (∀ i ∈ boundary, eval (bitsOf U1 U1) i = eval (bitsOf U2 U2) i) →
      U1 ⊆ U2 := by
    intro U1 U2 hU1 hU2 hbd
    let valS : Fin N → Z := fun j =>
      if j ∈ A then eval (bitsOf U2 U2) j else eval (bitsOf U1 U1) j
    have hvalS : ∀ j, valS j = (op j).elim (fun z => readBit j (bitsOf U1 U2 z))
        (fun p => merge j (valS p.1) (valS p.2)) := by
      intro j
      by_cases hjA : j ∈ A
      · simp only [valS, hjA, ↓reduceIte]
        rw [heval_rec (bitsOf U2 U2) j]
        cases hop : op j with
        | inl z =>
          dsimp
          cases z with
          | inl x =>
            have hxU1 : x ∉ U1 := by
              intro hx1
              have hxS : x ∈ S := hIS (hU1 hx1)
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
              exact hxS.1 j hop hjA
            have hxU2 : x ∉ U2 := by
              intro hx2
              have hxS : x ∈ S := hIS (hU2 hx2)
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
              exact hxS.1 j hop hjA
            simp [bitsOf, hxU1, hxU2]
          | inr e => rfl
        | inr p =>
          dsimp
          have ha : valS p.1 = eval (bitsOf U2 U2) p.1 := by
            by_cases haA : p.1 ∈ A
            · simp [valS, haA]
            · simp only [valS, haA, ↓reduceIte]
              apply hbd p.1
              simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨j, p.1, p.2, hop, Or.inl rfl, by simp [haA, hjA]⟩
          have hb : valS p.2 = eval (bitsOf U2 U2) p.2 := by
            by_cases hbA : p.2 ∈ A
            · simp [valS, hbA]
            · simp only [valS, hbA, ↓reduceIte]
              apply hbd p.2
              simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨j, p.1, p.2, hop, Or.inr rfl, by simp [hbA, hjA]⟩
          dsimp [valS] at ha hb
          rw [ha, hb]
      · simp only [valS, hjA, ↓reduceIte]
        rw [heval_rec (bitsOf U1 U1) j]
        cases hop : op j with
        | inl z =>
          dsimp
          cases z with
          | inl x => rfl
          | inr e =>
            have hnot1 : ¬ (∃ x : V, ∃ hx : x ∈ I, x ∉ U1 ∧ e = priv x hx) := by
              rintro ⟨x, hxI, _, rfl⟩
              exact hjA ((hpriv_spec x hxI).1 j hop)
            have hnot2 : ¬ (∃ x : V, ∃ hx : x ∈ I, x ∉ U2 ∧ e = priv x hx) := by
              rintro ⟨x, hxI, _, rfl⟩
              exact hjA ((hpriv_spec x hxI).1 j hop)
            dsimp [bitsOf]
            rw [decide_eq_false hnot1, decide_eq_false hnot2]
        | inr p =>
          dsimp
          have ha : valS p.1 = eval (bitsOf U1 U1) p.1 := by
            by_cases haA : p.1 ∈ A
            · simp only [valS, haA, ↓reduceIte]
              symm
              apply hbd p.1
              simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨j, p.1, p.2, hop, Or.inl rfl, by simp [haA, hjA]⟩
            · simp [valS, haA]
          have hb : valS p.2 = eval (bitsOf U1 U1) p.2 := by
            by_cases hbA : p.2 ∈ A
            · simp only [valS, hbA, ↓reduceIte]
              symm
              apply hbd p.2
              simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨j, p.1, p.2, hop, Or.inr rfl, by simp [hbA, hjA]⟩
            · simp [valS, hbA]
          dsimp [valS] at ha hb
          rw [ha, hb]
    let last : Fin N := ⟨N - 1, by omega⟩
    have hlast : last.val + 1 = N := by dsimp [last]; omega
    have hout1 : out (eval (bitsOf U1 U1) last) = true := (heval_out _ last hlast).mpr (hacc U1 hU1)
    have hout2 : out (eval (bitsOf U2 U2) last) = true := (heval_out _ last hlast).mpr (hacc U2 hU2)
    have houtS : out (eval (bitsOf U1 U2) last) = true := by
      rw [← heval_uniq (bitsOf U1 U2) valS hvalS last]
      dsimp [valS]
      split_ifs <;> assumption
    have hokS := (heval_out (bitsOf U1 U2) last hlast).mp houtS
    intro x hx1
    by_contra hx2
    have hxI : x ∈ I := hU1 hx1
    have he_true : bitsOf U1 U2 (Sum.inr (priv x hxI)) = true := by
      simp only [bitsOf, decide_eq_true_eq]
      exact ⟨x, hxI, hx2, rfl⟩
    have ⟨hu_f, hv_f⟩ := hokS (priv x hxI) he_true
    rcases (hpriv_spec x hxI).2.1 with hxu | hxv
    · rw [← hxu] at hu_f
      simp [bitsOf, hx1] at hu_f
    · rw [← hxv] at hv_f
      simp [bitsOf, hx1] at hv_f
  let trans : Finset V → (boundary → Z) := fun U i => eval (bitsOf U U) i.1
  have hinj : Set.InjOn trans (I.powerset : Set (Finset V)) := by
    intro U1 hU1 U2 hU2 heq
    have hU1' : U1 ⊆ I := Finset.mem_powerset.mp (Finset.mem_coe.mp hU1)
    have hU2' : U2 ⊆ I := Finset.mem_powerset.mp (Finset.mem_coe.mp hU2)
    have hbd : ∀ i ∈ boundary, eval (bitsOf U1 U1) i = eval (bitsOf U2 U2) i :=
      fun i hi => congrFun heq ⟨i, hi⟩
    exact Finset.Subset.antisymm (hsplice U1 U2 hU1' hU2' hbd)
      (hsplice U2 U1 hU2' hU1' (fun i hi => (hbd i hi).symm))
  have hcard_le : I.powerset.card ≤ (Finset.univ : Finset (boundary → Z)).card := by
    apply Finset.card_le_card_of_injOn trans
    · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · exact hinj
  rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hcard_le
  rw [← Nat.pow_mul] at hcard_le
  have hI_le : I.card ≤ w * boundary.card := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard_le
  have hS_final : S.card ≤ 2 * w * boundary.card := by nlinarith
  exact hS_final

def subAt {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val)
    (j : Fin N) : Finset (Fin N) :=
  match hop : op j with
  | Sum.inl _ => {j}
  | Sum.inr (a, b) =>
    have ha : a.val < j.val := (hdag j a b hop).1
    have hb : b.val < j.val := (hdag j a b hop).2
    insert j (subAt op hdag a ∪ subAt op hdag b)
termination_by j.val

lemma subAt_inl {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val)
    (j : Fin N) (z : K) (h : op j = Sum.inl z) :
    subAt op hdag j = {j} := by
  rw [subAt]; split <;> simp_all

lemma subAt_inr {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val)
    (j a b : Fin N) (h : op j = Sum.inr (a, b)) :
    subAt op hdag j = insert j (subAt op hdag a ∪ subAt op hdag b) := by
  rw [subAt]; split <;> simp_all

lemma subAt_self {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val)
    (j : Fin N) : j ∈ subAt op hdag j := by
  cases hop : op j with
  | inl z => rw [subAt_inl op hdag j z hop]; simp
  | inr p => rw [subAt_inr op hdag j p.1 p.2 hop]; simp

lemma subAt_le {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val) :
    ∀ m : ℕ, ∀ j : Fin N, j.val = m → ∀ k ∈ subAt op hdag j, k.val ≤ j.val := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hjm k hk
    cases hop : op j with
    | inl z =>
      rw [subAt_inl op hdag j z hop, Finset.mem_singleton] at hk
      subst hk; exact le_rfl
    | inr p =>
      rw [subAt_inr op hdag j p.1 p.2 hop, Finset.mem_insert, Finset.mem_union] at hk
      have hlt := hdag j p.1 p.2 hop
      rcases hk with rfl | hka | hkb
      · exact le_rfl
      · have := ih p.1.val (by omega) p.1 rfl k hka; omega
      · have := ih p.2.val (by omega) p.2 rfl k hkb; omega

lemma subAt_down {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val) :
    ∀ m : ℕ, ∀ j : Fin N, j.val = m → ∀ p ∈ subAt op hdag j,
      ∀ a b, op p = Sum.inr (a, b) → a ∈ subAt op hdag j ∧ b ∈ subAt op hdag j := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hjm p hp a b hop_p
    cases hop : op j with
    | inl z =>
      rw [subAt_inl op hdag j z hop, Finset.mem_singleton] at hp
      subst hp; rw [hop] at hop_p; cases hop_p
    | inr pr =>
      rw [subAt_inr op hdag j pr.1 pr.2 hop] at hp ⊢
      have hlt := hdag j pr.1 pr.2 hop
      simp only [Finset.mem_insert, Finset.mem_union] at hp ⊢
      rcases hp with rfl | hpa | hpb
      · rw [hop] at hop_p; cases hop_p
        exact ⟨Or.inr (Or.inl (subAt_self op hdag a)), Or.inr (Or.inr (subAt_self op hdag b))⟩
      · have ⟨ha, hb⟩ := ih pr.1.val (by omega) pr.1 rfl p hpa a b hop_p
        exact ⟨Or.inr (Or.inl ha), Or.inr (Or.inl hb)⟩
      · have ⟨ha, hb⟩ := ih pr.2.val (by omega) pr.2 rfl p hpb a b hop_p
        exact ⟨Or.inr (Or.inr ha), Or.inr (Or.inr hb)⟩

lemma subAt_trans {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val) :
    ∀ m : ℕ, ∀ x : Fin N, x.val = m → ∀ y : Fin N, x ∈ subAt op hdag y →
      subAt op hdag x ⊆ subAt op hdag y := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hxm y hxy k hk
    cases hop : op x with
    | inl z =>
      rw [subAt_inl op hdag x z hop, Finset.mem_singleton] at hk
      subst hk; exact hxy
    | inr p =>
      rw [subAt_inr op hdag x p.1 p.2 hop, Finset.mem_insert, Finset.mem_union] at hk
      have hlt := hdag x p.1 p.2 hop
      have ⟨ha, hb⟩ := subAt_down op hdag y.val y rfl x hxy p.1 p.2 hop
      rcases hk with rfl | hka | hkb
      · exact hxy
      · exact ih p.1.val (by omega) p.1 rfl y ha hka
      · exact ih p.2.val (by omega) p.2 rfl y hb hkb

lemma subAt_parent_in {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val) :
    ∀ m : ℕ, ∀ j : Fin N, j.val = m → ∀ i ∈ subAt op hdag j, i ≠ j →
      ∃ p ∈ subAt op hdag j, ∃ a b, op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hjm i hi hij
    cases hop : op j with
    | inl z =>
      rw [subAt_inl op hdag j z hop, Finset.mem_singleton] at hi
      exact absurd hi hij
    | inr pr =>
      rw [subAt_inr op hdag j pr.1 pr.2 hop] at hi ⊢
      have hlt := hdag j pr.1 pr.2 hop
      simp only [Finset.mem_insert, Finset.mem_union] at hi
      rcases hi with rfl | hia | hib
      · exact absurd rfl hij
      · by_cases hia' : i = pr.1
        · exact ⟨j, by simp, pr.1, pr.2, hop, Or.inl hia'⟩
        · obtain ⟨p, hp, a, b, hop_p, hab⟩ := ih pr.1.val (by omega) pr.1 rfl i hia hia'
          exact ⟨p, by simp [hp], a, b, hop_p, hab⟩
      · by_cases hib' : i = pr.2
        · exact ⟨j, by simp, pr.1, pr.2, hop, Or.inr hib'⟩
        · obtain ⟨p, hp, a, b, hop_p, hab⟩ := ih pr.2.val (by omega) pr.2 rfl i hib hib'
          exact ⟨p, by simp [hp], a, b, hop_p, hab⟩

open Classical in
lemma tree_props {K : Type*} {N : ℕ} (hN : 0 < N) (op : Fin N → K ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (hpar : ∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
      (if i.val + 1 = N then 0 else 1)) :
    let hdag2 := fun j a b h => ⟨(hdag j a b h).1, (hdag j a b h).2.1⟩
    let sub := subAt op hdag2
    (∀ j : Fin N, (Finset.univ.filter (fun i : Fin N => ∃ p a b,
      op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) ∧ (i ∈ sub j ↔ p ∉ sub j))).card ≤ 1) ∧
    (∀ i j : Fin N, sub i ⊆ sub j ∨ sub j ⊆ sub i ∨ Disjoint (sub i) (sub j)) ∧
    (∀ j a b : Fin N, op j = Sum.inr (a, b) → Disjoint (sub a) (sub b)) ∧
    (sub ⟨N - 1, by omega⟩ = Finset.univ) := by
  intro hdag2 sub
  have hpar_uniq : ∀ i p1 p2 : Fin N,
      (∃ a b, op p1 = Sum.inr (a, b) ∧ (i = a ∨ i = b)) →
      (∃ a b, op p2 = Sum.inr (a, b) ∧ (i = a ∨ i = b)) → p1 = p2 := by
    intro i p1 p2 h1 h2
    have hc := hpar i
    have hle1 : (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card ≤ 1 := by
      split_ifs at hc <;> omega
    exact Finset.card_le_one.mp hle1
      p1 (Finset.mem_filter.mpr ⟨Finset.mem_univ p1, h1⟩)
      p2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p2, h2⟩)
  have hpar_ex : ∀ i : Fin N, i.val + 1 < N → ∃ p : Fin N, ∃ a b, op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) := by
    intro i hi
    have hc := hpar i
    rw [if_neg (by omega)] at hc
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card by omega)
    exact ⟨p, (Finset.mem_filter.mp hp).2⟩
  have hbd_le : ∀ j : Fin N, (Finset.univ.filter (fun i : Fin N => ∃ p a b,
      op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) ∧ (i ∈ sub j ↔ p ∉ sub j))).card ≤ 1 := by
    intro j
    have hsub1 : Finset.univ.filter (fun i : Fin N => ∃ p a b,
        op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) ∧ (i ∈ sub j ↔ p ∉ sub j)) ⊆ {j} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
      obtain ⟨p, a, b, hop_p, hiab, hiff⟩ := hi
      have hi_in : i ∈ sub j := by
        by_contra hi_out
        have hp_in : p ∈ sub j := by
          by_contra hp_out; exact hi_out (hiff.mpr hp_out)
        have ⟨ha, hb⟩ := subAt_down op hdag2 j.val j rfl p hp_in a b hop_p
        rcases hiab with rfl | rfl
        · exact hi_out ha
        · exact hi_out hb
      have hp_out : p ∉ sub j := hiff.mp hi_in
      by_contra hij
      obtain ⟨q, hq_in, a', b', hop_q, hiab'⟩ := subAt_parent_in op hdag2 j.val j rfl i hi_in hij
      have hpq : p = q := hpar_uniq i p q ⟨a, b, hop_p, hiab⟩ ⟨a', b', hop_q, hiab'⟩
      exact hp_out (hpq ▸ hq_in)
    exact le_trans (Finset.card_le_card hsub1) (by simp)
  have hlam : ∀ i j : Fin N, sub i ⊆ sub j ∨ sub j ⊆ sub i ∨ Disjoint (sub i) (sub j) := by
    intro i j
    by_cases hne : (sub i ∩ sub j).Nonempty
    · obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image (sub i ∩ sub j) Fin.val hne
      have hki : k ∈ sub i := (Finset.mem_inter.mp hk_mem).1
      have hkj : k ∈ sub j := (Finset.mem_inter.mp hk_mem).2
      by_cases h1 : k = i
      · subst h1; exact Or.inl (subAt_trans op hdag2 k.val k rfl j hkj)
      · by_cases h2 : k = j
        · subst h2; exact Or.inr (Or.inl (subAt_trans op hdag2 k.val k rfl i hki))
        · exfalso
          obtain ⟨p1, hp1, a1, b1, hop1, hab1⟩ := subAt_parent_in op hdag2 i.val i rfl k hki h1
          obtain ⟨p2, hp2, a2, b2, hop2, hab2⟩ := subAt_parent_in op hdag2 j.val j rfl k hkj h2
          have hp12 : p1 = p2 := hpar_uniq k p1 p2 ⟨a1, b1, hop1, hab1⟩ ⟨a2, b2, hop2, hab2⟩
          have hp1_in : p1 ∈ sub i ∩ sub j := Finset.mem_inter.mpr ⟨hp1, hp12 ▸ hp2⟩
          have hle := hk_max p1 hp1_in
          have hlt := hdag p1 a1 b1 hop1
          rcases hab1 with rfl | rfl <;> omega
    · exact Or.inr (Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)))
  have hdisj : ∀ j a b : Fin N, op j = Sum.inr (a, b) → Disjoint (sub a) (sub b) := by
    intro j a b hop
    have hlt := hdag j a b hop
    rcases hlam a b with hab | hba | hd
    · exfalso
      have ha_in : a ∈ sub b := hab (subAt_self op hdag2 a)
      obtain ⟨p, hp, a', b', hop_p, hiab'⟩ := subAt_parent_in op hdag2 b.val b rfl a ha_in hlt.2.2
      have hpj : p = j := hpar_uniq a p j ⟨a', b', hop_p, hiab'⟩ ⟨a, b, hop, Or.inl rfl⟩
      have hple := subAt_le op hdag2 b.val b rfl p hp
      rw [hpj] at hple; omega
    · exfalso
      have hb_in : b ∈ sub a := hba (subAt_self op hdag2 b)
      obtain ⟨p, hp, a', b', hop_p, hiab'⟩ := subAt_parent_in op hdag2 a.val a rfl b hb_in hlt.2.2.symm
      have hpj : p = j := hpar_uniq b p j ⟨a', b', hop_p, hiab'⟩ ⟨a, b, hop, Or.inr rfl⟩
      have hple := subAt_le op hdag2 a.val a rfl p hp
      rw [hpj] at hple; omega
    · exact hd
  have hroot : sub ⟨N - 1, by omega⟩ = Finset.univ := by
    have hup : ∀ d : ℕ, ∀ i : Fin N, N - 1 - i.val = d → i ∈ sub ⟨N - 1, by omega⟩ := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i hid
        by_cases hlast : i.val + 1 = N
        · have heq : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact subAt_self op hdag2 _
        · obtain ⟨p, a, b, hop_p, hiab⟩ := hpar_ex i (by omega)
          have hlt := hdag p a b hop_p
          have hip : i.val < p.val := by rcases hiab with rfl | rfl <;> omega
          have hp_in : p ∈ sub ⟨N - 1, by omega⟩ := ih (N - 1 - p.val) (by omega) p rfl
          have ⟨ha, hb⟩ := subAt_down op hdag2 (N - 1) ⟨N - 1, by omega⟩ rfl p hp_in a b hop_p
          rcases hiab with rfl | rfl
          · exact ha
          · exact hb
    ext i; simp only [Finset.mem_univ, iff_true]
    exact hup (N - 1 - i.val) i rfl
  exact ⟨hbd_le, hlam, hdisj, hroot⟩

inductive EvalTree (K Z : Type*) where
  | leaf (z : K) (rd : Bool → Z)
  | node (l r : EvalTree K Z) (mg : Z → Z → Z)

def EvalTree.size {K Z : Type*} : EvalTree K Z → ℕ
  | .leaf _ _ => 1
  | .node l r _ => l.size + r.size + 1

lemma EvalTree.size_pos {K Z : Type*} (t : EvalTree K Z) : 0 < t.size := by
  cases t <;> simp [EvalTree.size]

def EvalTree.leafCount {K Z : Type*} [DecidableEq K] : EvalTree K Z → K → ℕ
  | .leaf z' _, z => if z' = z then 1 else 0
  | .node l r _, z => l.leafCount z + r.leafCount z

def EvalTree.eval {K Z : Type*} : EvalTree K Z → (K → Bool) → Z
  | .leaf z rd, bits => rd (bits z)
  | .node l r mg, bits => mg (l.eval bits) (r.eval bits)

def EvalTree.opOf {K Z : Type*} : (t : EvalTree K Z) → Fin t.size → K ⊕ (Fin t.size × Fin t.size)
  | .leaf z _, _ => Sum.inl z
  | .node l r _, i =>
    if h1 : i.val < l.size then
      (l.opOf ⟨i.val, h1⟩).map id (fun p =>
        (⟨p.1.val, by dsimp [EvalTree.size]; omega⟩, ⟨p.2.val, by dsimp [EvalTree.size]; omega⟩))
    else if h2 : i.val < l.size + r.size then
      (r.opOf ⟨i.val - l.size, by omega⟩).map id (fun p =>
        (⟨p.1.val + l.size, by dsimp [EvalTree.size]; omega⟩,
         ⟨p.2.val + l.size, by dsimp [EvalTree.size]; omega⟩))
    else
      Sum.inr (⟨l.size - 1, by have := l.size_pos; dsimp [EvalTree.size]; omega⟩,
               ⟨l.size + r.size - 1, by have := l.size_pos; have := r.size_pos; dsimp [EvalTree.size]; omega⟩)

def EvalTree.readBitOf {K Z : Type*} [Inhabited Z] : (t : EvalTree K Z) → Fin t.size → Bool → Z
  | .leaf _ rd, _ => rd
  | .node l r _, i =>
    if h1 : i.val < l.size then l.readBitOf ⟨i.val, h1⟩
    else if h2 : i.val < l.size + r.size then r.readBitOf ⟨i.val - l.size, by omega⟩
    else fun _ => default

def EvalTree.mergeOf {K Z : Type*} [Inhabited Z] : (t : EvalTree K Z) → Fin t.size → Z → Z → Z
  | .leaf _ _, _ => fun _ _ => default
  | .node l r mg, i =>
    if h1 : i.val < l.size then l.mergeOf ⟨i.val, h1⟩
    else if h2 : i.val < l.size + r.size then r.mergeOf ⟨i.val - l.size, by omega⟩
    else mg

def EvalTree.evalVec {K Z : Type*} : (t : EvalTree K Z) → (K → Bool) → Fin t.size → Z
  | .leaf z rd, bits, _ => rd (bits z)
  | .node l r mg, bits, i =>
    if h1 : i.val < l.size then l.evalVec bits ⟨i.val, h1⟩
    else if h2 : i.val < l.size + r.size then r.evalVec bits ⟨i.val - l.size, by omega⟩
    else mg (l.eval bits) (r.eval bits)

lemma EvalTree.evalVec_root {K Z : Type*} (t : EvalTree K Z) (bits : K → Bool) :
    ∀ j : Fin t.size, j.val + 1 = t.size → t.evalVec bits j = t.eval bits := by
  cases t with
  | leaf z rd => intro j _; rfl
  | node l r mg =>
    intro j hj
    dsimp [EvalTree.size] at hj
    dsimp [EvalTree.evalVec, EvalTree.eval]
    rw [dif_neg (by omega), dif_neg (by omega)]

lemma EvalTree.evalVec_spec {K Z : Type*} [Inhabited Z] (t : EvalTree K Z) (bits : K → Bool) :
    ∀ j : Fin t.size, t.evalVec bits j =
      (t.opOf j).elim (fun z => t.readBitOf j (bits z))
        (fun p => t.mergeOf j (t.evalVec bits p.1) (t.evalVec bits p.2)) := by
  induction t with
  | leaf z rd => intro j; rfl
  | node l r mg ihl ihr =>
    intro j
    by_cases h1 : j.val < l.size
    · simp only [EvalTree.evalVec, EvalTree.opOf, EvalTree.readBitOf, EvalTree.mergeOf, dif_pos h1]
      have hsub := ihl ⟨j.val, h1⟩
      cases hop : l.opOf ⟨j.val, h1⟩ with
      | inl z =>
        rw [hop] at hsub
        simpa using hsub
      | inr p =>
        rw [hop] at hsub
        simp only [Sum.map_inr, Sum.elim_inr, id_eq, dif_pos p.1.isLt, dif_pos p.2.isLt] at hsub ⊢
        exact hsub
    · by_cases h2 : j.val < l.size + r.size
      · simp only [EvalTree.evalVec, EvalTree.opOf, EvalTree.readBitOf, EvalTree.mergeOf, dif_neg h1, dif_pos h2]
        have hsub := ihr ⟨j.val - l.size, by omega⟩
        cases hop : r.opOf ⟨j.val - l.size, by omega⟩ with
        | inl z =>
          rw [hop] at hsub
          simpa using hsub
        | inr p =>
          rw [hop] at hsub
          simp only [Sum.map_inr, Sum.elim_inr, id_eq] at hsub ⊢
          have hp1a : ¬ (p.1.val + l.size < l.size) := by omega
          have hp1b : p.1.val + l.size < l.size + r.size := by omega
          have hp2a : ¬ (p.2.val + l.size < l.size) := by omega
          have hp2b : p.2.val + l.size < l.size + r.size := by omega
          rw [dif_neg hp1a, dif_pos hp1b, dif_neg hp2a, dif_pos hp2b]
          have e1 : (⟨p.1.val + l.size - l.size, by omega⟩ : Fin r.size) = p.1 := Fin.ext (by dsimp; omega)
          have e2 : (⟨p.2.val + l.size - l.size, by omega⟩ : Fin r.size) = p.2 := Fin.ext (by dsimp; omega)
          rw [e1, e2]; exact hsub
      · simp only [EvalTree.evalVec, EvalTree.opOf, EvalTree.readBitOf, EvalTree.mergeOf, dif_neg h1, dif_neg h2, Sum.elim_inr]
        have hlpos := l.size_pos
        have hrpos := r.size_pos
        have h1' : l.size - 1 < l.size := by omega
        have h2a : ¬ (l.size + r.size - 1 < l.size) := by omega
        have h2b : l.size + r.size - 1 < l.size + r.size := by omega
        rw [dif_pos h1', dif_neg h2a, dif_pos h2b]
        rw [l.evalVec_root bits ⟨l.size - 1, h1'⟩ (by dsimp; omega)]
        rw [r.evalVec_root bits ⟨l.size + r.size - 1 - l.size, by omega⟩ (by dsimp; omega)]

lemma EvalTree.opOf_dag {K Z : Type*} (t : EvalTree K Z) :
    ∀ j a b, t.opOf j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b := by
  induction t with
  | leaf z rd => intro j a b h; simp [EvalTree.opOf] at h
  | node l r mg ihl ihr =>
    intro j a b h
    dsimp [EvalTree.opOf] at h
    by_cases h1 : j.val < l.size
    · rw [dif_pos h1] at h
      cases hop : l.opOf ⟨j.val, h1⟩ with
      | inl z => rw [hop] at h; simp at h
      | inr p =>
        rw [hop] at h; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ⟨ha, hb, hne⟩ := ihl ⟨j.val, h1⟩ p.1 p.2 hop
        exact ⟨ha, hb, fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq))⟩
    · by_cases h2 : j.val < l.size + r.size
      · rw [dif_neg h1, dif_pos h2] at h
        cases hop : r.opOf ⟨j.val - l.size, by omega⟩ with
        | inl z => rw [hop] at h; simp at h
        | inr p =>
          rw [hop] at h; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have ⟨ha, hb, hne⟩ := ihr ⟨j.val - l.size, by omega⟩ p.1 p.2 hop
          dsimp at ha hb ⊢
          refine ⟨by omega, by omega, fun heq => hne (Fin.ext ?_)⟩
          have := congrArg Fin.val heq; dsimp at this; omega
      · rw [dif_neg h1, dif_neg h2] at h
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hlpos := l.size_pos
        have hrpos := r.size_pos
        refine ⟨by dsimp; omega, by dsimp; omega, fun heq => ?_⟩
        have := congrArg Fin.val heq; dsimp at this; omega

open Classical in
lemma EvalTree.opOf_parent {K Z : Type*} (t : EvalTree K Z) :
    ∀ i : Fin t.size,
      (Finset.univ.filter (fun j => ∃ a b, t.opOf j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
      (if i.val + 1 = t.size then 0 else 1) := by
  induction t with
  | leaf z rd =>
    intro i
    have hi : i.val = 0 := by have := i.isLt; dsimp [EvalTree.size] at this; omega
    have hemp : Finset.univ.filter (fun j : Fin (EvalTree.leaf z rd).size =>
        ∃ a b, (EvalTree.leaf z rd).opOf j = Sum.inr (a, b) ∧ (i = a ∨ i = b)) = ∅ := by
      ext j; simp [EvalTree.opOf]
    rw [hemp, Finset.card_empty]; dsimp [EvalTree.size]; simp [hi]
  | node l r mg ihl ihr =>
    intro i
    have hlpos := l.size_pos
    have hrpos := r.size_pos
    let root : Fin (EvalTree.node l r mg).size := ⟨l.size + r.size, by dsimp [EvalTree.size]; omega⟩
    have hroot_op : (EvalTree.node l r mg).opOf root =
        Sum.inr (⟨l.size - 1, by dsimp [EvalTree.size]; omega⟩,
                 ⟨l.size + r.size - 1, by dsimp [EvalTree.size]; omega⟩) := by
      dsimp [EvalTree.opOf, root]
      rw [dif_neg (by omega), dif_neg (by omega)]
    by_cases hiro : i.val + 1 = (EvalTree.node l r mg).size
    · rw [if_pos hiro]
      have hemp : Finset.univ.filter (fun j => ∃ a b, (EvalTree.node l r mg).opOf j = Sum.inr (a, b) ∧ (i = a ∨ i = b)) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨a, b, hop, hab⟩
        have hlt := (EvalTree.node l r mg).opOf_dag j a b hop
        have hjlt := j.isLt
        rcases hab with rfl | rfl <;> omega
      rw [hemp]; rfl
    · rw [if_neg hiro]
      by_cases h1 : i.val < l.size
      · by_cases h1r : i.val + 1 = l.size
        · have hsing : Finset.univ.filter (fun j => ∃ a b, (EvalTree.node l r mg).opOf j = Sum.inr (a, b) ∧ (i = a ∨ i = b)) = {root} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨a, b, hop, hab⟩
              by_cases hj1 : j.val < l.size
              · exfalso
                dsimp [EvalTree.opOf] at hop; rw [dif_pos hj1] at hop
                cases hopl : l.opOf ⟨j.val, hj1⟩ with
                | inl z => rw [hopl] at hop; simp at hop
                | inr p =>
                  rcases p with ⟨pa, pb⟩
                  rw [hopl] at hop; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hop
                  obtain ⟨rfl, rfl⟩ := hop
                  have hcard0 := ihl ⟨i.val, h1⟩
                  rw [if_pos h1r] at hcard0
                  have hmem : ⟨j.val, hj1⟩ ∈ Finset.univ.filter (fun j' => ∃ a' b', l.opOf j' = Sum.inr (a', b') ∧ (⟨i.val, h1⟩ = a' ∨ ⟨i.val, h1⟩ = b')) := by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    refine ⟨pa, pb, hopl, ?_⟩
                    rcases hab with h | h
                    · exact Or.inl (Fin.ext (by simpa using congrArg Fin.val h))
                    · exact Or.inr (Fin.ext (by simpa using congrArg Fin.val h))
                  have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
                  omega
              · by_cases hj2 : j.val < l.size + r.size
                · exfalso
                  dsimp [EvalTree.opOf] at hop; rw [dif_neg hj1, dif_pos hj2] at hop
                  cases hopr : r.opOf ⟨j.val - l.size, by omega⟩ with
                  | inl z => rw [hopr] at hop; simp at hop
                  | inr p =>
                    rw [hopr] at hop; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hop
                    obtain ⟨rfl, rfl⟩ := hop
                    rcases hab with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
                · apply Fin.ext; dsimp [root]; have := j.isLt; dsimp [EvalTree.size] at this; omega
            · rintro rfl
              refine ⟨⟨l.size - 1, by dsimp [EvalTree.size]; omega⟩, ⟨l.size + r.size - 1, by dsimp [EvalTree.size]; omega⟩, hroot_op, Or.inl (Fin.ext (by dsimp; omega))⟩
          rw [hsing, Finset.card_singleton]
        · have hsub := ihl ⟨i.val, h1⟩
          rw [if_neg h1r] at hsub
          rw [← hsub]
          apply Finset.card_bij (fun j hj => ⟨j.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            obtain ⟨a, b, hop, hab⟩ := hj
            by_contra hge
            by_cases hj2 : j.val < l.size + r.size
            · dsimp [EvalTree.opOf] at hop; rw [dif_neg hge, dif_pos hj2] at hop
              cases hopr : r.opOf ⟨j.val - l.size, by omega⟩ with
              | inl z => rw [hopr] at hop; simp at hop
              | inr p =>
                rw [hopr] at hop; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hop
                obtain ⟨rfl, rfl⟩ := hop
                rcases hab with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
            · dsimp [EvalTree.opOf] at hop; rw [dif_neg hge, dif_neg hj2] at hop
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              rcases hab with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)⟩)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            obtain ⟨a, b, hop, hab⟩ := hj
            have hj1 : j.val < l.size := by
              by_contra hge
              by_cases hj2 : j.val < l.size + r.size
              · dsimp [EvalTree.opOf] at hop; rw [dif_neg hge, dif_pos hj2] at hop
                cases hopr : r.opOf ⟨j.val - l.size, by omega⟩ with
                | inl z => rw [hopr] at hop; simp at hop
                | inr p =>
                  rw [hopr] at hop; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hop
                  obtain ⟨rfl, rfl⟩ := hop
                  rcases hab with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
              · dsimp [EvalTree.opOf] at hop; rw [dif_neg hge, dif_neg hj2] at hop
                simp only [Sum.inr.injEq, Prod.mk.injEq] at hop
                obtain ⟨rfl, rfl⟩ := hop
                rcases hab with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
            dsimp [EvalTree.opOf] at hop; rw [dif_pos hj1] at hop
            cases hopl : l.opOf ⟨j.val, hj1⟩ with
            | inl z => rw [hopl] at hop; simp at hop
            | inr p =>
              rcases p with ⟨pa, pb⟩
              rw [hopl] at hop; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              refine ⟨pa, pb, rfl, ?_⟩
              rcases hab with h | h
              · exact Or.inl (Fin.ext (by simpa using congrArg Fin.val h))
              · exact Or.inr (Fin.ext (by simpa using congrArg Fin.val h))
          · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j' hj'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
            obtain ⟨a', b', hopl, hab'⟩ := hj'
            refine ⟨⟨j'.val, by dsimp [EvalTree.size]; omega⟩, ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨a'.val, by dsimp [EvalTree.size]; omega⟩, ⟨b'.val, by dsimp [EvalTree.size]; omega⟩, ?_, ?_⟩
            · dsimp [EvalTree.opOf]; rw [dif_pos j'.isLt, hopl]; rfl
            · rcases hab' with h | h
              · exact Or.inl (Fin.ext (by simpa using congrArg Fin.val h))
              · exact Or.inr (Fin.ext (by simpa using congrArg Fin.val h))
      · have h2 : i.val < l.size + r.size := by have := i.isLt; dsimp [EvalTree.size] at this hiro; omega
        by_cases h2r : i.val + 1 = l.size + r.size
        · have hsing : Finset.univ.filter (fun j => ∃ a b, (EvalTree.node l r mg).opOf j = Sum.inr (a, b) ∧ (i = a ∨ i = b)) = {root} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨a, b, hop, hab⟩
              by_cases hj1 : j.val < l.size
              · exfalso
                have hlt := (EvalTree.node l r mg).opOf_dag j a b hop
                rcases hab with rfl | rfl <;> omega
              · by_cases hj2 : j.val < l.size + r.size
                · exfalso
                  dsimp [EvalTree.opOf] at hop; rw [dif_neg hj1, dif_pos hj2] at hop
                  cases hopr : r.opOf ⟨j.val - l.size, by omega⟩ with
                  | inl z => rw [hopr] at hop; simp at hop
                  | inr p =>
                    rcases p with ⟨pa, pb⟩
                    rw [hopr] at hop; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hop
                    obtain ⟨rfl, rfl⟩ := hop
                    have hcard0 := ihr ⟨i.val - l.size, by omega⟩
                    rw [if_pos (by dsimp; omega)] at hcard0
                    have hmem : ⟨j.val - l.size, by omega⟩ ∈ Finset.univ.filter (fun j' => ∃ a' b', r.opOf j' = Sum.inr (a', b') ∧ (⟨i.val - l.size, by omega⟩ = a' ∨ ⟨i.val - l.size, by omega⟩ = b')) := by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      refine ⟨pa, pb, hopr, ?_⟩
                      rcases hab with h | h
                      · exact Or.inl (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
                      · exact Or.inr (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
                    have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
                    omega
                · apply Fin.ext; dsimp [root]; have := j.isLt; dsimp [EvalTree.size] at this; omega
            · rintro rfl
              refine ⟨⟨l.size - 1, by dsimp [EvalTree.size]; omega⟩, ⟨l.size + r.size - 1, by dsimp [EvalTree.size]; omega⟩, hroot_op, Or.inr (Fin.ext (by dsimp; omega))⟩
          rw [hsing, Finset.card_singleton]
        · have hsub := ihr ⟨i.val - l.size, by omega⟩
          rw [if_neg (by dsimp; omega)] at hsub
          rw [← hsub]
          apply Finset.card_bij (fun j hj => ⟨j.val - l.size, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            obtain ⟨a, b, hop, hab⟩ := hj
            have hlt := (EvalTree.node l r mg).opOf_dag j a b hop
            have hjge : ¬ (j.val < l.size) := by rcases hab with rfl | rfl <;> omega
            by_cases hj2 : j.val < l.size + r.size
            · omega
            · exfalso
              dsimp [EvalTree.opOf] at hop; rw [dif_neg hjge, dif_neg hj2] at hop
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              rcases hab with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)⟩)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            obtain ⟨a, b, hop, hab⟩ := hj
            have hlt := (EvalTree.node l r mg).opOf_dag j a b hop
            have hjge : ¬ (j.val < l.size) := by rcases hab with rfl | rfl <;> omega
            have hj2 : j.val < l.size + r.size := by
              by_contra hge2
              dsimp [EvalTree.opOf] at hop; rw [dif_neg hjge, dif_neg hge2] at hop
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              rcases hab with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
            dsimp [EvalTree.opOf] at hop; rw [dif_neg hjge, dif_pos hj2] at hop
            cases hopr : r.opOf ⟨j.val - l.size, by omega⟩ with
            | inl z => rw [hopr] at hop; simp at hop
            | inr p =>
              rcases p with ⟨pa, pb⟩
              rw [hopr] at hop; simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              refine ⟨pa, pb, rfl, ?_⟩
              rcases hab with h | h
              · exact Or.inl (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
              · exact Or.inr (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
          · intro j1 hj1 j2 hj2 h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
            obtain ⟨a1, b1, hop1, hab1⟩ := hj1
            obtain ⟨a2, b2, hop2, hab2⟩ := hj2
            have hlt1 := (EvalTree.node l r mg).opOf_dag j1 a1 b1 hop1
            have hlt2 := (EvalTree.node l r mg).opOf_dag j2 a2 b2 hop2
            have hv1 : l.size ≤ j1.val := by rcases hab1 with rfl | rfl <;> omega
            have hv2 : l.size ≤ j2.val := by rcases hab2 with rfl | rfl <;> omega
            have hv := congrArg Fin.val h; dsimp at hv
            exact Fin.ext (by omega)
          · intro j' hj'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
            obtain ⟨a', b', hopr, hab'⟩ := hj'
            refine ⟨⟨j'.val + l.size, by dsimp [EvalTree.size]; omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨a'.val + l.size, by dsimp [EvalTree.size]; omega⟩, ⟨b'.val + l.size, by dsimp [EvalTree.size]; omega⟩, ?_, ?_⟩
            · dsimp [EvalTree.opOf]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have heq : (⟨j'.val + l.size - l.size, by omega⟩ : Fin r.size) = j' := Fin.ext (by dsimp; omega)
              rw [heq, hopr]; rfl
            · rcases hab' with h | h
              · exact Or.inl (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))
              · exact Or.inr (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))

open Classical in
lemma EvalTree.opOf_freq {K Z : Type*} [DecidableEq K] (t : EvalTree K Z) (z : K) :
    (Finset.univ.filter (fun j : Fin t.size => t.opOf j = Sum.inl z)).card = t.leafCount z := by
  induction t with
  | leaf z' rd =>
    dsimp [EvalTree.leafCount, EvalTree.opOf]
    by_cases h : z' = z
    · subst h
      have h1 : (Finset.univ.filter (fun _ : Fin (EvalTree.leaf z' rd).size => True)).card = 1 := by
        rw [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
      simpa using h1
    · simp [h]
  | node l r mg ihl ihr =>
    dsimp [EvalTree.leafCount]
    let S := Finset.univ.filter (fun j : Fin (EvalTree.node l r mg).size => (EvalTree.node l r mg).opOf j = Sum.inl z)
    let SL := S.filter (fun j => j.val < l.size)
    let SR := S.filter (fun j => ¬ (j.val < l.size))
    have hsplit : S.card = SL.card + SR.card := by
      have hd : Disjoint SL SR := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [SL, SR, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext j; simp only [SL, SR, Finset.mem_union, Finset.mem_filter]
      by_cases h : j.val < l.size <;> simp [h]
    rw [← ihl, ← ihr]
    change S.card = _
    rw [hsplit]
    congr 1
    · apply Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      · intro j hj
        simp only [SL, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        obtain ⟨hop, hj1⟩ := hj
        dsimp [EvalTree.opOf] at hop; rw [dif_pos hj1] at hop
        cases hopl : l.opOf ⟨j.val, hj1⟩ with
        | inl z' => rw [hopl] at hop; simpa using hop
        | inr p => rw [hopl] at hop; simp at hop
      · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j' hj'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        refine ⟨⟨j'.val, by dsimp [EvalTree.size]; omega⟩, ?_, Fin.ext rfl⟩
        simp only [SL, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by dsimp [EvalTree.opOf]; rw [dif_pos j'.isLt, hj']; rfl, j'.isLt⟩
    · apply Finset.card_bij (fun j hj => ⟨j.val - l.size, by
        simp only [SR, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨hop, hj1⟩ := hj
        by_cases hj2 : j.val < l.size + r.size
        · omega
        · dsimp [EvalTree.opOf] at hop; rw [dif_neg hj1, dif_neg hj2] at hop; cases hop⟩)
      · intro j hj
        simp only [SR, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        obtain ⟨hop, hj1⟩ := hj
        have hj2 : j.val < l.size + r.size := by
          by_contra h2; dsimp [EvalTree.opOf] at hop; rw [dif_neg hj1, dif_neg h2] at hop; cases hop
        dsimp [EvalTree.opOf] at hop; rw [dif_neg hj1, dif_pos hj2] at hop
        cases hopr : r.opOf ⟨j.val - l.size, by omega⟩ with
        | inl z' => rw [hopr] at hop; simpa using hop
        | inr p => rw [hopr] at hop; simp at hop
      · intro j1 hj1 j2 hj2 h
        have h1 := (Finset.mem_filter.mp hj1).2
        have h2 := (Finset.mem_filter.mp hj2).2
        have hv := congrArg Fin.val h; dsimp at hv
        exact Fin.ext (by omega)
      · intro j' hj'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        refine ⟨⟨j'.val + l.size, by dsimp [EvalTree.size]; omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp only [SR, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, by omega⟩
        dsimp [EvalTree.opOf]; rw [dif_neg (by omega), dif_pos (by omega)]
        have heq : (⟨j'.val + l.size - l.size, by omega⟩ : Fin r.size) = j' := Fin.ext (by dsimp; omega)
        rw [heq, hj']; rfl

lemma four_le_pow_add_two (b : ℕ) : 4 ≤ 2 ^ (b + 2) := by
  rw [pow_add]
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  omega

def orTree {V E : Type*} {b : ℕ} : (l : List E) → l ≠ [] → EvalTree (V ⊕ E) (Fin (2 ^ (b + 2)))
  | [], h => absurd rfl h
  | [e], _ =>
    EvalTree.leaf (Sum.inr e) (fun b0 =>
      if b0 then ⟨1, lt_of_lt_of_le (by omega) (four_le_pow_add_two b)⟩
      else ⟨0, lt_of_lt_of_le (by omega) (four_le_pow_add_two b)⟩)
  | e :: e2 :: rest, _ =>
    EvalTree.node
      (EvalTree.leaf (Sum.inr e) (fun b0 =>
        if b0 then ⟨1, lt_of_lt_of_le (by omega) (four_le_pow_add_two b)⟩
        else ⟨0, lt_of_lt_of_le (by omega) (four_le_pow_add_two b)⟩))
      (orTree (e2 :: rest) (by simp))
      (fun x y =>
        if x.val = 1 ∨ y.val = 1 then ⟨1, lt_of_lt_of_le (by omega) (four_le_pow_add_two b)⟩
        else ⟨0, lt_of_lt_of_le (by omega) (four_le_pow_add_two b)⟩)

lemma orTree_eval {V E : Type*} {b : ℕ} (l : List E) (hl : l ≠ []) (bits : V ⊕ E → Bool) :
    ((orTree (V := V) (b := b) l hl).eval bits).val = 1 ↔ ∃ e ∈ l, bits (Sum.inr e) = true := by
  induction l with
  | nil => exact absurd rfl hl
  | cons e rest ih =>
    cases rest with
    | nil =>
      dsimp [orTree, EvalTree.eval]
      cases hb : bits (Sum.inr e) <;> simp [hb]
    | cons e2 rest2 =>
      dsimp [orTree, EvalTree.eval]
      have hih := ih (by simp)
      by_cases h1 : bits (Sum.inr e) = true
      · simp only [h1, ↓reduceIte, true_or, List.mem_cons, true_iff]
        exact ⟨e, Or.inl rfl, h1⟩
      · have h1f : bits (Sum.inr e) = false := by cases h' : bits (Sum.inr e) <;> simp_all
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        by_cases hor : ((orTree (V := V) (b := b) (e2 :: rest2) (by simp)).eval bits).val = 1
        · rw [if_pos (Or.inr hor)]
          simp only [true_iff]
          obtain ⟨e', he', ht⟩ := hih.mp hor
          exact ⟨e', List.mem_cons_of_mem e he', ht⟩
        · have hnor : ¬ ((0 : Fin (2 ^ (b + 2))).val = 1 ∨
              ((orTree (V := V) (b := b) (e2 :: rest2) (by simp)).eval bits).val = 1) := by
            rintro (h | h)
            · simp at h
            · exact hor h
          rw [if_neg hnor]
          have h01 : ¬ ((0 : Fin (2 ^ (b + 2))).val = 1) := by simp
          simp only [h01, false_iff, not_exists, not_and]
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | hmem
          · simp [h1f]
          · intro ht; exact hor (hih.mpr ⟨e', hmem, ht⟩)

lemma orTree_leafCount {V E : Type*} [DecidableEq V] [DecidableEq E] {b : ℕ}
    (l : List E) (hl : l ≠ []) (z : V ⊕ E) :
    (orTree (V := V) (b := b) l hl).leafCount z =
      match z with
      | Sum.inl _ => 0
      | Sum.inr e => l.count e := by
  induction l with
  | nil => exact absurd rfl hl
  | cons e0 rest ih =>
    cases rest with
    | nil =>
      cases z with
      | inl x => simp [orTree, EvalTree.leafCount]
      | inr e =>
        dsimp [orTree, EvalTree.leafCount]
        rw [List.count_singleton]
        by_cases h : e0 = e
        · subst h; simp
        · have h' : e ≠ e0 := Ne.symm h
          simp [h, h']
    | cons e2 rest2 =>
      have hih := ih (by simp)
      cases z with
      | inl x => simp [orTree, EvalTree.leafCount, hih]
      | inr e =>
        dsimp [orTree, EvalTree.leafCount]
        rw [hih, List.count_cons]
        by_cases h : e0 = e
        · subst h; simp [Nat.add_comm]
        · have h' : e ≠ e0 := Ne.symm h
          simp [h, h']

open Classical in
lemma works_to_layout {n q : ℕ} (hn : 0 < n) (u v : Fin q → Fin n)
    (w : ℕ) (D : Finset (Fin q)) (repeated cap : ℕ)
    (N : ℕ) (hN : 0 < N)
    (op : Fin N → (Fin n ⊕ Fin q) ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (hpar : ∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
      (if i.val + 1 = N then 0 else 1))
    (hfreq1 : ∀ z : Fin n ⊕ Fin q, 1 ≤ (Finset.univ.filter (fun j => op j = Sum.inl z)).card)
    (hnotD : ∀ e : Fin q, e ∉ D → (Finset.univ.filter (fun j => op j = Sum.inl (Sum.inr e))).card = 1)
    (hrep : (Finset.univ.filter (fun i : Fin n => 1 < (Finset.univ.filter (fun j => op j = Sum.inl (Sum.inl i))).card)).card ≤ repeated)
    (readBit : Fin N → Bool → Fin (2 ^ w))
    (merge : Fin N → Fin (2 ^ w) → Fin (2 ^ w) → Fin (2 ^ w))
    (out : Fin (2 ^ w) → Bool)
    (heval : ∀ bits : Fin n ⊕ Fin q → Bool, ∃ val : Fin N → Fin (2 ^ w),
      (∀ j, val j = (op j).elim (fun z => readBit j (bits z))
        (fun p => merge j (val p.1) (val p.2))) ∧
      ∀ j, j.val + 1 = N → (out (val j) = true ↔ ∀ e : Fin q, bits (Sum.inr e) = true →
        bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)) :
    let R := Dᶜ
    let live := Finset.univ.filter (fun z : Fin n ⊕ Fin q => z.elim (fun _ => True) (fun e => e ∈ R))
    ∃ T : Finset (Finset (Fin n ⊕ Fin q)), live ∈ T ∧ (∀ z ∈ live, {z} ∈ T) ∧
      (∀ A ∈ T, A ⊆ live) ∧
      (∀ A ∈ T, ∀ B ∈ T, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧
      (∀ A ∈ T, 1 < A.card → ∃ B ∈ T, ∃ C ∈ T,
        B.Nonempty ∧ C.Nonempty ∧ Disjoint B C ∧ B ∪ C = A) ∧
      ∀ A ∈ T, (Finset.univ.filter (fun i : Fin n => ∃ e ∈ R, (i = u e ∨ i = v e) ∧
        (Sum.inl i ∈ A ↔ Sum.inr e ∉ A))).card ≤ 4 * w + repeated := by
  intro R live
  let V := Fin n
  let E := Fin q
  let K := V ⊕ E
  have hdag2 : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val :=
    fun j a b h => ⟨(hdag j a b h).1, (hdag j a b h).2.1⟩
  obtain ⟨hbd_le, hlam, hdisj, hroot⟩ := tree_props hN op hdag (by intro i; convert hpar i)
  let sub := subAt op hdag2
  have hex_leaf : ∀ z : K, ∃ j : Fin N, op j = Sum.inl z := by
    intro z
    have h1 : 0 < (Finset.univ.filter (fun j => op j = Sum.inl z)).card := by
      have := hfreq1 z; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h1
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  let leafOf : K → Fin N := fun z => (hex_leaf z).choose
  have hleaf_op : ∀ z : K, op (leafOf z) = Sum.inl z := fun z => (hex_leaf z).choose_spec
  have hleaf_inj : Function.Injective leafOf := by
    intro z1 z2 h
    have h1 := hleaf_op z1
    rw [h, hleaf_op z2] at h1
    exact Sum.inl.inj h1.symm
  let cover : Fin N → Finset K := fun j => live.filter (fun z => leafOf z ∈ sub j)
  let T : Finset (Finset K) := (Finset.univ.image cover).filter Finset.Nonempty
  have hlive_ne : live.Nonempty := ⟨Sum.inl ⟨0, hn⟩, by simp [live]⟩
  have hcover_root : cover ⟨N - 1, by omega⟩ = live := by
    ext z; simp only [cover, Finset.mem_filter, and_iff_left_iff_imp]
    intro _; rw [show sub ⟨N - 1, by omega⟩ = Finset.univ from hroot]; exact Finset.mem_univ _
  have hcover_leaf : ∀ z ∈ live, cover (leafOf z) = {z} := by
    intro z hz
    ext z'
    simp only [cover, Finset.mem_filter, Finset.mem_singleton]
    rw [show sub (leafOf z) = {leafOf z} from subAt_inl op hdag2 (leafOf z) z (hleaf_op z)]
    simp only [Finset.mem_singleton]
    constructor
    · intro ⟨_, h⟩; exact hleaf_inj h
    · rintro rfl; exact ⟨hz, rfl⟩
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨⟨N - 1, by omega⟩, hcover_root⟩, hlive_ne⟩
  · intro z hz
    simp only [T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨leafOf z, hcover_leaf z hz⟩, Finset.singleton_nonempty z⟩
  · intro A hA
    simp only [T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hA
    obtain ⟨⟨j, rfl⟩, _⟩ := hA
    exact Finset.filter_subset _ live
  · intro A hA B hB
    simp only [T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
    obtain ⟨⟨i, rfl⟩, _⟩ := hA
    obtain ⟨⟨j, rfl⟩, _⟩ := hB
    rcases hlam i j with h1 | h2 | h3
    · exact Or.inl (fun z hz => by
        simp only [cover, Finset.mem_filter] at hz ⊢; exact ⟨hz.1, h1 hz.2⟩)
    · exact Or.inr (Or.inl (fun z hz => by
        simp only [cover, Finset.mem_filter] at hz ⊢; exact ⟨hz.1, h2 hz.2⟩))
    · refine Or.inr (Or.inr ?_)
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [cover, Finset.mem_filter] at h1 h2
      exact Finset.disjoint_left.mp h3 h1.2 h2.2
  · intro A hA hAcard
    simp only [T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hA
    obtain ⟨⟨j0, hj0⟩, _⟩ := hA
    let J := Finset.univ.filter (fun j : Fin N => cover j = A)
    have hJne : J.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0⟩⟩
    obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image J Fin.val hJne
    have hj_eq : cover j = A := (Finset.mem_filter.mp hj_mem).2
    cases hop : op j with
    | inl z =>
      exfalso
      have hsub1 : sub j = {j} := subAt_inl op hdag2 j z hop
      have hcle : (cover j).card ≤ 1 := by
        have : cover j ⊆ {z} := by
          intro z' hz'
          simp only [cover, Finset.mem_filter, hsub1, Finset.mem_singleton] at hz'
          have h1 := hleaf_op z'; rw [hz'.2, hop] at h1
          exact Finset.mem_singleton.mpr (Sum.inl.inj h1.symm)
        exact le_trans (Finset.card_le_card this) (by simp)
      rw [hj_eq] at hcle; omega
    | inr p =>
      have hlt := hdag j p.1 p.2 hop
      have hsub_eq : sub j = insert j (sub p.1 ∪ sub p.2) :=
        subAt_inr op hdag2 j p.1 p.2 hop
      have hcup : cover p.1 ∪ cover p.2 = A := by
        rw [← hj_eq]
        ext z; simp only [cover, Finset.mem_union, Finset.mem_filter, hsub_eq, Finset.mem_insert]
        constructor
        · rintro (⟨hl, h1⟩ | ⟨hl, h2⟩)
          · exact ⟨hl, Or.inr (Or.inl h1)⟩
          · exact ⟨hl, Or.inr (Or.inr h2)⟩
        · rintro ⟨hl, hjeq | h1 | h2⟩
          · exfalso
            have h1 := hleaf_op z; rw [hjeq, hop] at h1; cases h1
          · exact Or.inl ⟨hl, h1⟩
          · exact Or.inr ⟨hl, h2⟩
      have hcd : Disjoint (cover p.1) (cover p.2) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        simp only [cover, Finset.mem_filter] at h1 h2
        exact Finset.disjoint_left.mp (hdisj j p.1 p.2 hop) h1.2 h2.2
      have hne1 : (cover p.1).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h2eq : cover p.2 = A := by rw [hemp, Finset.empty_union] at hcup; exact hcup
        have hp2J : p.2 ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, h2eq⟩
        have hle := hj_min p.2 hp2J
        omega
      have hne2 : (cover p.2).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h1eq : cover p.1 = A := by rw [hemp, Finset.union_empty] at hcup; exact hcup
        have hp1J : p.1 ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, h1eq⟩
        have hle := hj_min p.1 hp1J
        omega
      refine ⟨cover p.1, ?_, cover p.2, ?_, hne1, hne2, hcd, hcup⟩
      · simp only [T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨p.1, rfl⟩, hne1⟩
      · simp only [T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨p.2, rfl⟩, hne2⟩
  · intro A hA
    simp only [T, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hA
    obtain ⟨⟨j, rfl⟩, _⟩ := hA
    have huniq_node : ∀ z : K, (Finset.univ.filter (fun k : Fin N => op k = Sum.inl z)).card = 1 →
        ∀ i : Fin N, op i = Sum.inl z → i = leafOf z := by
      intro z hfz i hop_i
      have hle1 : (Finset.univ.filter (fun k : Fin N => op k = Sum.inl z)).card ≤ 1 := by omega
      exact Finset.card_le_one.mp hle1
        i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hop_i⟩)
        (leafOf z) (Finset.mem_filter.mpr ⟨Finset.mem_univ (leafOf z), hleaf_op z⟩)
    have hrb1 := region_bound hN u v op hdag2 readBit merge out heval (sub j)
    have hrb2 := region_bound hN u v op hdag2 readBit merge out heval (sub j)ᶜ
    have hbd1 : (Finset.univ.filter (fun i : Fin N => ∃ p a b,
        op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) ∧ (i ∈ sub j ↔ p ∉ sub j))).card ≤ 1 := by
      convert hbd_le j
    have hbd2 : (Finset.univ.filter (fun i : Fin N => ∃ p a b,
        op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) ∧ (i ∈ (sub j)ᶜ ↔ p ∉ (sub j)ᶜ))).card ≤ 1 := by
      convert hbd1 using 2
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      constructor <;> (rintro ⟨p, a, b, hop, hab, hiff⟩; exact ⟨p, a, b, hop, hab, by tauto⟩)
    let Rep : Finset V := Finset.univ.filter (fun i : V => 1 < (Finset.univ.filter (fun k => op k = Sum.inl (Sum.inl i))).card)
    let S1 : Finset V := Finset.univ.filter (fun x : V =>
      (∀ i, op i = Sum.inl (Sum.inl x) → i ∉ sub j) ∧
      ∃ e : E, (∀ i, op i = Sum.inl (Sum.inr e) → i ∈ sub j) ∧ (x = u e ∨ x = v e))
    let S2 : Finset V := Finset.univ.filter (fun x : V =>
      (∀ i, op i = Sum.inl (Sum.inl x) → i ∉ (sub j)ᶜ) ∧
      ∃ e : E, (∀ i, op i = Sum.inl (Sum.inr e) → i ∈ (sub j)ᶜ) ∧ (x = u e ∨ x = v e))
    have hS1_le : S1.card ≤ 2 * w := le_trans hrb1 (by nlinarith)
    have hS2_le : S2.card ≤ 2 * w := le_trans hrb2 (by nlinarith)
    let Cross : Finset V := Finset.univ.filter (fun i : V => ∃ e ∈ R, (i = u e ∨ i = v e) ∧
      (Sum.inl i ∈ cover j ↔ Sum.inr e ∉ cover j))
    have hsub_cross : Cross ⊆ Rep ∪ S1 ∪ S2 := by
      intro x hx
      simp only [Cross, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨e, heR, hxuv, hiff⟩ := hx
      have he_notD : e ∉ D := Finset.mem_compl.mp heR
      have hfe1 := hnotD e he_notD
      simp only [Finset.mem_union]
      by_cases hfx : 1 < (Finset.univ.filter (fun k => op k = Sum.inl (Sum.inl x))).card
      · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩))
      · have hfx1 : (Finset.univ.filter (fun k => op k = Sum.inl (Sum.inl x))).card = 1 := by
          have := hfreq1 (Sum.inl x); omega
        have hx_live : Sum.inl x ∈ live := by simp [live]
        have he_live : Sum.inr e ∈ live := by simp [live, heR]
        by_cases hx_in : Sum.inl x ∈ cover j
        · refine Or.inr ?_
          simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not]
          have hxl : leafOf (Sum.inl x) ∈ sub j := (Finset.mem_filter.mp hx_in).2
          have he_out : Sum.inr e ∉ cover j := hiff.mp hx_in
          have hel : leafOf (Sum.inr e) ∉ sub j := fun h => he_out (Finset.mem_filter.mpr ⟨he_live, h⟩)
          refine ⟨fun i hi => by rw [huniq_node (Sum.inl x) hfx1 i hi]; exact hxl,
            e, fun i hi => by rw [huniq_node (Sum.inr e) hfe1 i hi]; exact hel, hxuv⟩
        · refine Or.inl (Or.inr ?_)
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
          have hxl : leafOf (Sum.inl x) ∉ sub j := fun h => hx_in (Finset.mem_filter.mpr ⟨hx_live, h⟩)
          have he_in : Sum.inr e ∈ cover j := by
            by_contra he_out; exact hx_in (hiff.mpr he_out)
          have hel : leafOf (Sum.inr e) ∈ sub j := (Finset.mem_filter.mp he_in).2
          refine ⟨fun i hi => by rw [huniq_node (Sum.inl x) hfx1 i hi]; exact hxl,
            e, fun i hi => by rw [huniq_node (Sum.inr e) hfe1 i hi]; exact hel, hxuv⟩
    have hRep_le : Rep.card ≤ repeated := by convert hrep
    have h1 := Finset.card_le_card hsub_cross
    have h2 := Finset.card_union_le (Rep ∪ S1) S2
    have h3 := Finset.card_union_le Rep S1
    have hfin : Cross.card ≤ 4 * w + repeated := by linarith
    exact hfin

open Classical in
lemma layout_to_works {n q : ℕ} (hn : 0 < n) (u v : Fin q → Fin n)
    (D : Finset (Fin q)) (b : ℕ)
    (T : Finset (Finset (Fin n ⊕ Fin q)))
    (hliveT : Finset.univ.filter (fun z : Fin n ⊕ Fin q => z.elim (fun _ => True) (fun e => e ∈ Dᶜ)) ∈ T)
    (hsubT : ∀ A ∈ T, A ⊆ Finset.univ.filter (fun z : Fin n ⊕ Fin q => z.elim (fun _ => True) (fun e => e ∈ Dᶜ)))
    (hsplitT : ∀ A ∈ T, 1 < A.card → ∃ B ∈ T, ∃ C ∈ T,
      B.Nonempty ∧ C.Nonempty ∧ Disjoint B C ∧ B ∪ C = A)
    (hbdT : ∀ A ∈ T, (Finset.univ.filter (fun i : Fin n => ∃ e ∈ Dᶜ, (i = u e ∨ i = v e) ∧
      (Sum.inl i ∈ A ↔ Sum.inr e ∉ A))).card ≤ b) :
    let Z := Fin (2 ^ (b + 2))
    ∃ N : ℕ, 0 < N ∧ ∃ op : Fin N → (Fin n ⊕ Fin q) ⊕ (Fin N × Fin N),
      (∀ j a b', op j = Sum.inr (a, b') → a.val < j.val ∧ b'.val < j.val ∧ a ≠ b') ∧
      (∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b', op j = Sum.inr (a, b') ∧ (i = a ∨ i = b'))).card =
        (if i.val + 1 = N then 0 else 1)) ∧
      (∀ z : Fin n ⊕ Fin q, 1 ≤ (Finset.univ.filter (fun j => op j = Sum.inl z)).card) ∧
      (∀ e : Fin q, (Finset.univ.filter (fun j => op j = Sum.inl (Sum.inr e))).card ≤ 2) ∧
      (∀ e : Fin q, e ∉ D → (Finset.univ.filter (fun j => op j = Sum.inl (Sum.inr e))).card = 1) ∧
      (Finset.univ.filter (fun i : Fin n => 1 < (Finset.univ.filter (fun j => op j = Sum.inl (Sum.inl i))).card)).card ≤ 0 ∧
      ∃ (readBit : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z) (out : Z → Bool),
        ∀ bits : Fin n ⊕ Fin q → Bool, ∃ val : Fin N → Z,
          (∀ j, val j = (op j).elim (fun z => readBit j (bits z))
            (fun p => merge j (val p.1) (val p.2))) ∧
          ∀ j, j.val + 1 = N → (out (val j) = true ↔ ∀ e : Fin q, bits (Sum.inr e) = true →
            bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false) := by
  intro Z
  let V := Fin n
  let E := Fin q
  let K := V ⊕ E
  let R := Dᶜ
  let live : Finset K := Finset.univ.filter (fun z : K => z.elim (fun _ => True) (fun e => e ∈ R))
  have hZ4 : 4 ≤ 2 ^ (b + 2) := four_le_pow_add_two b
  haveI : Inhabited Z := ⟨⟨0, by omega⟩⟩
  let Bnd : Finset K → Finset V := fun A =>
    Finset.univ.filter (fun i : V => ∃ e ∈ R, (i = u e ∨ i = v e) ∧ (Sum.inl i ∈ A ↔ Sum.inr e ∉ A))
  let goodOn : Finset K → (K → Bool) → Prop := fun A bits =>
    (∀ e ∈ R, Sum.inr e ∈ A → bits (Sum.inr e) = true →
      (Sum.inl (u e) ∈ A → bits (Sum.inl (u e)) = false) ∧
      (Sum.inl (v e) ∈ A → bits (Sum.inl (v e)) = false)) ∧
    (∀ x : V, Sum.inl x ∈ A → ∀ e ∈ D, (u e = x ∨ v e = x) →
      bits (Sum.inr e) = true → bits (Sum.inl x) = false)
  let maskOn : (A : Finset K) → (K → Bool) → (Bnd A → Bool) := fun A bits i =>
    if Sum.inl i.1 ∈ A then bits (Sum.inl i.1)
    else decide (∃ e ∈ R, Sum.inr e ∈ A ∧ (u e = i.1 ∨ v e = i.1) ∧ bits (Sum.inr e) = true)
  let stateOf : (A : Finset K) → (K → Bool) → Option (Bnd A → Bool) := fun A bits =>
    if goodOn A bits then some (maskOn A bits) else none
  have hcard_opt : ∀ A ∈ T, Fintype.card (Option (Bnd A → Bool)) ≤ 2 ^ (b + 2) := by
    intro A hA
    have hle := hbdT A hA
    rw [Fintype.card_option, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
    have hpow : 2 ^ (Bnd A).card ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hle
    have hpow2 : 2 ^ b + 1 ≤ 2 ^ (b + 2) := by
      rw [pow_add]; have := Nat.one_le_two_pow (n := b); omega
    omega
  let enc : ∀ A : Finset K, A ∈ T → Option (Bnd A → Bool) → Z := fun A hA s =>
    Fin.castLE (hcard_opt A hA) ((Fintype.equivFin (Option (Bnd A → Bool))) s)
  let dec : ∀ A : Finset K, A ∈ T → Z → Option (Bnd A → Bool) := fun A hA z =>
    if h : z.val < Fintype.card (Option (Bnd A → Bool)) then
      (Fintype.equivFin (Option (Bnd A → Bool))).symm ⟨z.val, h⟩
    else none
  have hdec_enc : ∀ A hA s, dec A hA (enc A hA s) = s := by
    intro A hA s
    dsimp [dec, enc]
    rw [if_pos (Fin.is_lt _)]
    simp
  let delInc : V → Finset E := fun x => D.filter (fun e => u e = x ∨ v e = x)
  have hbuild : ∀ m : ℕ, ∀ A : Finset K, A.card = m → (hAT : A ∈ T) → A.Nonempty →
      ∃ t : EvalTree K Z,
        (∀ bits, t.eval bits = enc A hAT (stateOf A bits)) ∧
        (∀ x : V, t.leafCount (Sum.inl x) = if Sum.inl x ∈ A then 1 else 0) ∧
        (∀ e : E, e ∉ D → t.leafCount (Sum.inr e) = if Sum.inr e ∈ A then 1 else 0) ∧
        (∀ e : E, e ∈ D → t.leafCount (Sum.inr e) =
          (A.filter (fun z => ∃ x : V, z = Sum.inl x ∧ (u e = x ∨ v e = x))).card) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro A hAm hAT hAne
      by_cases hm1 : A.card = 1
      · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hm1
        cases z with
        | inr e =>
          have heR : e ∈ R := by
            have hz := hsubT {Sum.inr e} hAT (Finset.mem_singleton_self _)
            simp only [live, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inr] at hz
            exact hz
          have he_notD : e ∉ D := Finset.mem_compl.mp heR
          let t : EvalTree K Z :=
            EvalTree.leaf (Sum.inr e) (fun b0 => enc {Sum.inr e} hAT (some (fun _ => b0)))
          refine ⟨t, ?_, ?_, ?_, ?_⟩
          · intro bits
            dsimp [t, EvalTree.eval, stateOf]
            have hgood : goodOn {Sum.inr e} bits := by
              refine ⟨fun e' _ _ _ => ⟨fun h => by simp at h, fun h => by simp at h⟩,
                      fun x hx => by simp at hx⟩
            rw [if_pos hgood]
            congr 2; funext i
            dsimp [maskOn]
            have hi_not : Sum.inl i.1 ∉ ({Sum.inr e} : Finset K) := by simp
            have hiB := i.2
            simp only [Bnd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hiB
            obtain ⟨e', _, huv', hiff⟩ := hiB
            have heq : e' = e := by
              by_contra hne
              have h1 : ¬ ((Sum.inr e' : K) = Sum.inr e) := fun h => hne (Sum.inr.inj h)
              exact absurd (hiff.mpr h1) (by simp)
            subst e'
            cases hb : bits (Sum.inr e)
            · simp [hb]
            · symm; simp only [decide_eq_true_eq]
              exact ⟨e, heR, Finset.mem_singleton_self _, huv'.imp Eq.symm Eq.symm, hb⟩
          · intro x; simp [t, EvalTree.leafCount]
          · intro e' _
            dsimp [t, EvalTree.leafCount]
            by_cases h : e = e'
            · subst h; simp
            · have h' : e' ≠ e := Ne.symm h
              have h1 : ¬ ((Sum.inr e : K) = Sum.inr e') := fun hh => h (Sum.inr.inj hh)
              have h2 : ¬ ((Sum.inr e' : K) ∈ ({Sum.inr e} : Finset K)) := by simp [h']
              rw [if_neg h1, if_neg h2]
          · intro e' he'D
            have hne : (Sum.inr e : K) ≠ Sum.inr e' := fun h => he_notD (Sum.inr.inj h ▸ he'D)
            dsimp [t, EvalTree.leafCount]
            rw [if_neg hne]
            have hemp : ({Sum.inr e} : Finset K).filter (fun z => ∃ x : V, z = Sum.inl x ∧ (u e' = x ∨ v e' = x)) = ∅ := by
              ext z; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
              rintro ⟨rfl, x, hx, _⟩; cases hx
            rw [hemp, Finset.card_empty]
        | inl x =>
          by_cases hdel : (delInc x).toList = []
          · have hdel_emp : delInc x = ∅ := Finset.toList_eq_nil.mp hdel
            let t : EvalTree K Z :=
              EvalTree.leaf (Sum.inl x) (fun bx => enc {Sum.inl x} hAT (some (fun _ => bx)))
            refine ⟨t, ?_, ?_, ?_, ?_⟩
            · intro bits
              dsimp [t, EvalTree.eval, stateOf]
              have hgood : goodOn {Sum.inl x} bits := by
                refine ⟨fun e' _ hmem => by simp at hmem, ?_⟩
                intro x' hx' e' he'D huv' _
                simp only [Finset.mem_singleton, Sum.inl.injEq] at hx'
                subst x'
                have : e' ∈ delInc x := Finset.mem_filter.mpr ⟨he'D, huv'⟩
                rw [hdel_emp] at this; simp at this
              rw [if_pos hgood]
              congr 2; funext i
              dsimp [maskOn]
              have hiB := i.2
              simp only [Bnd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hiB
              obtain ⟨e', _, _, hiff⟩ := hiB
              have hi_in : Sum.inl i.1 ∈ ({Sum.inl x} : Finset K) := Finset.mem_singleton.mpr (hiff.mpr (by simp))
              rw [if_pos hi_in]
              have hix : i.1 = x := Sum.inl.inj (Finset.mem_singleton.mp hi_in)
              rw [hix]
            · intro x'
              dsimp [t, EvalTree.leafCount]
              by_cases h : x = x'
              · subst h; simp
              · have h' : x' ≠ x := Ne.symm h
                have h1 : ¬ ((Sum.inl x : K) = Sum.inl x') := fun hh => h (Sum.inl.inj hh)
                have h2 : ¬ ((Sum.inl x' : K) ∈ ({Sum.inl x} : Finset K)) := by simp [h']
                rw [if_neg h1, if_neg h2]
            · intro e' _; simp [t, EvalTree.leafCount]
            · intro e' he'D
              have hnot : ¬ (u e' = x ∨ v e' = x) := by
                intro huv
                have : e' ∈ delInc x := Finset.mem_filter.mpr ⟨he'D, huv⟩
                rw [hdel_emp] at this; simp at this
              dsimp [t, EvalTree.leafCount]
              have hemp : ({Sum.inl x} : Finset K).filter (fun z => ∃ x' : V, z = Sum.inl x' ∧ (u e' = x' ∨ v e' = x')) = ∅ := by
                ext z; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
                rintro ⟨rfl, x', hx', huv'⟩
                cases hx'; exact hnot huv'
              rw [hemp, Finset.card_empty]
          · let ot := orTree (V := V) (b := b) (delInc x).toList hdel
            let t : EvalTree K Z :=
              EvalTree.node
                (EvalTree.leaf (Sum.inl x) (fun bx => if bx then ⟨1, by omega⟩ else ⟨0, by omega⟩))
                ot
                (fun vx orv =>
                  if vx.val = 1 ∧ orv.val = 1 then enc {Sum.inl x} hAT none
                  else enc {Sum.inl x} hAT (some (fun _ => decide (vx.val = 1))))
            refine ⟨t, ?_, ?_, ?_, ?_⟩
            · intro bits
              dsimp [t, EvalTree.eval, stateOf]
              have hor : (ot.eval bits).val = 1 ↔ ∃ e ∈ delInc x, bits (Sum.inr e) = true := by
                rw [orTree_eval]
                simp only [Finset.mem_toList]
              have hgood_iff : goodOn {Sum.inl x} bits ↔
                  ¬ (bits (Sum.inl x) = true ∧ ∃ e ∈ delInc x, bits (Sum.inr e) = true) := by
                constructor
                · rintro ⟨_, h2⟩ ⟨hbx, e, he_del, hbe⟩
                  simp only [delInc, Finset.mem_filter] at he_del
                  have hbf := h2 x (Finset.mem_singleton_self _) e he_del.1 he_del.2 hbe
                  rw [hbx] at hbf; cases hbf
                · intro hnot
                  refine ⟨fun e _ hm => by simp at hm, ?_⟩
                  intro x' hx' e heD huv hbe
                  simp only [Finset.mem_singleton, Sum.inl.injEq] at hx'
                  subst x'
                  cases hbx : bits (Sum.inl x)
                  · rfl
                  · exfalso; exact hnot ⟨hbx, e, Finset.mem_filter.mpr ⟨heD, huv⟩, hbe⟩
              by_cases hbx : bits (Sum.inl x) = true
              · simp only [hbx, ↓reduceIte, true_and]
                by_cases h1 : (ot.eval bits).val = 1
                · rw [if_pos h1]
                  have hng : ¬ goodOn {Sum.inl x} bits := fun hg => (hgood_iff.mp hg) ⟨hbx, hor.mp h1⟩
                  rw [if_neg hng]
                · rw [if_neg h1]
                  have hg : goodOn {Sum.inl x} bits := hgood_iff.mpr (fun ⟨_, hex⟩ => h1 (hor.mpr hex))
                  rw [if_pos hg]
                  congr 2; funext i
                  dsimp [maskOn]
                  have hiB := i.2
                  simp only [Bnd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hiB
                  obtain ⟨e', _, _, hiff⟩ := hiB
                  have hi_in : Sum.inl i.1 ∈ ({Sum.inl x} : Finset K) := Finset.mem_singleton.mpr (hiff.mpr (by simp))
                  rw [if_pos hi_in]
                  have hix : i.1 = x := Sum.inl.inj (Finset.mem_singleton.mp hi_in)
                  rw [hix, hbx]; decide
              · have hbxf : bits (Sum.inl x) = false := by cases h' : bits (Sum.inl x) <;> simp_all
                simp only [hbxf, Bool.false_eq_true, ↓reduceIte]
                have hzero : ¬ ((0 : Z).val = 1 ∧ (ot.eval bits).val = 1) := by simp
                rw [if_neg hzero]
                have hg : goodOn {Sum.inl x} bits := hgood_iff.mpr (by simp [hbxf])
                rw [if_pos hg]
                congr 2; funext i
                dsimp [maskOn]
                have hiB := i.2
                simp only [Bnd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hiB
                obtain ⟨e', _, _, hiff⟩ := hiB
                have hi_in : Sum.inl i.1 ∈ ({Sum.inl x} : Finset K) := Finset.mem_singleton.mpr (hiff.mpr (by simp))
                rw [if_pos hi_in]
                have hix : i.1 = x := Sum.inl.inj (Finset.mem_singleton.mp hi_in)
                rw [hix, hbxf]; simp
            · intro x'
              dsimp [t, EvalTree.leafCount]
              rw [orTree_leafCount, add_zero]
              by_cases h : x = x'
              · subst h; simp
              · have h' : x' ≠ x := Ne.symm h
                have h1 : ¬ ((Sum.inl x : K) = Sum.inl x') := fun hh => h (Sum.inl.inj hh)
                have h2 : ¬ ((Sum.inl x' : K) ∈ ({Sum.inl x} : Finset K)) := by simp [h']
                rw [if_neg h1, if_neg h2]
            · intro e' he'notD
              dsimp [t, EvalTree.leafCount]
              rw [orTree_leafCount]
              simp only [Finset.mem_singleton, ↓reduceIte, zero_add]
              have hnot : e' ∉ (delInc x).toList := by simp [delInc, he'notD]
              exact List.count_eq_zero.mpr hnot
            · intro e' he'D
              dsimp [t, EvalTree.leafCount]
              rw [orTree_leafCount]
              simp only [↓reduceIte, zero_add]
              have hnd : (delInc x).toList.Nodup := Finset.nodup_toList _
              by_cases huv : u e' = x ∨ v e' = x
              · have hmem : e' ∈ (delInc x).toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨he'D, huv⟩)
                rw [List.Nodup.count hnd, if_pos hmem]
                have hfilt : ({Sum.inl x} : Finset K).filter (fun z => ∃ x' : V, z = Sum.inl x' ∧ (u e' = x' ∨ v e' = x')) = {Sum.inl x} := by
                  ext z; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
                  rintro rfl; exact ⟨x, rfl, huv⟩
                rw [hfilt, Finset.card_singleton]
              · have hmem : e' ∉ (delInc x).toList := by simp [delInc, huv]
                rw [List.count_eq_zero.mpr hmem]
                have hfilt : ({Sum.inl x} : Finset K).filter (fun z => ∃ x' : V, z = Sum.inl x' ∧ (u e' = x' ∨ v e' = x')) = ∅ := by
                  ext z; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
                  rintro ⟨rfl, x', hx', huv'⟩
                  cases hx'; exact huv huv'
                rw [hfilt, Finset.card_empty]
      · have hgt1 : 1 < A.card := by
          have := Finset.card_pos.mpr hAne; omega
        obtain ⟨B, hBT, C, hCT, hBne, hCne, hBCdisj, hBCeq⟩ := hsplitT A hAT hgt1
        have hcard_sum : B.card + C.card = A.card := by
          rw [← Finset.card_union_of_disjoint hBCdisj, hBCeq]
        have hBlt : B.card < m := by have := Finset.card_pos.mpr hCne; omega
        have hClt : C.card < m := by have := Finset.card_pos.mpr hBne; omega
        obtain ⟨tB, htB_ev, htB_v, htB_r, htB_d⟩ := ih B.card hBlt B rfl hBT hBne
        obtain ⟨tC, htC_ev, htC_v, htC_r, htC_d⟩ := ih C.card hClt C rfl hCT hCne
        let mg : Z → Z → Z := fun zB zC =>
          match dec B hBT zB, dec C hCT zC with
          | some mB, some mC =>
            if ∀ x : V, ∀ (hxB : x ∈ Bnd B) (hxC : x ∈ Bnd C),
                (Sum.inl x ∈ B ∨ Sum.inl x ∈ C) → ¬ (mB ⟨x, hxB⟩ = true ∧ mC ⟨x, hxC⟩ = true) then
              enc A hAT (some (fun i =>
                if Sum.inl i.1 ∈ B then
                  if hB : i.1 ∈ Bnd B then mB ⟨i.1, hB⟩ else false
                else if Sum.inl i.1 ∈ C then
                  if hC : i.1 ∈ Bnd C then mC ⟨i.1, hC⟩ else false
                else
                  (if hB : i.1 ∈ Bnd B then mB ⟨i.1, hB⟩ else false) ||
                  (if hC : i.1 ∈ Bnd C then mC ⟨i.1, hC⟩ else false)))
            else enc A hAT none
          | _, _ => enc A hAT none
        let t := EvalTree.node tB tC mg
        refine ⟨t, ?_, ?_, ?_, ?_⟩
        · intro bits
          dsimp [t, EvalTree.eval, mg]
          rw [htB_ev bits, htC_ev bits, hdec_enc B hBT, hdec_enc C hCT]
          have hgood_split : goodOn A bits ↔
              goodOn B bits ∧ goodOn C bits ∧
              (∀ x : V, ∀ (hxB : x ∈ Bnd B) (hxC : x ∈ Bnd C),
                (Sum.inl x ∈ B ∨ Sum.inl x ∈ C) →
                ¬ (maskOn B bits ⟨x, hxB⟩ = true ∧ maskOn C bits ⟨x, hxC⟩ = true)) := by
            constructor
            · intro ⟨h1A, h2A⟩
              have hB_sub : B ⊆ A := by rw [← hBCeq]; exact Finset.subset_union_left
              have hC_sub : C ⊆ A := by rw [← hBCeq]; exact Finset.subset_union_right
              have hgoodB : goodOn B bits :=
                ⟨fun e heR heB hbe =>
                  ⟨fun huB => (h1A e heR (hB_sub heB) hbe).1 (hB_sub huB),
                   fun hvB => (h1A e heR (hB_sub heB) hbe).2 (hB_sub hvB)⟩,
                 fun x hxB => h2A x (hB_sub hxB)⟩
              have hgoodC : goodOn C bits :=
                ⟨fun e heR heC hbe =>
                  ⟨fun huC => (h1A e heR (hC_sub heC) hbe).1 (hC_sub huC),
                   fun hvC => (h1A e heR (hC_sub heC) hbe).2 (hC_sub hvC)⟩,
                 fun x hxC => h2A x (hC_sub hxC)⟩
              refine ⟨hgoodB, hgoodC, ?_⟩
              intro x hxB hxC hxBC ⟨hmB, hmC⟩
              rcases hxBC with hx_inB | hx_inC
              · have hx_notC : Sum.inl x ∉ C := Finset.disjoint_left.mp hBCdisj hx_inB
                dsimp [maskOn] at hmB hmC
                rw [if_pos hx_inB] at hmB
                rw [if_neg hx_notC, decide_eq_true_eq] at hmC
                obtain ⟨e, heR, heC, huv, hbe⟩ := hmC
                have hpair := h1A e heR (hC_sub heC) hbe
                rcases huv with rfl | rfl
                · have hf := hpair.1 (hB_sub hx_inB); rw [hmB] at hf; cases hf
                · have hf := hpair.2 (hB_sub hx_inB); rw [hmB] at hf; cases hf
              · have hx_notB : Sum.inl x ∉ B := Finset.disjoint_right.mp hBCdisj hx_inC
                dsimp [maskOn] at hmB hmC
                rw [if_neg hx_notB, decide_eq_true_eq] at hmB
                rw [if_pos hx_inC] at hmC
                obtain ⟨e, heR, heB, huv, hbe⟩ := hmB
                have hpair := h1A e heR (hB_sub heB) hbe
                rcases huv with rfl | rfl
                · have hf := hpair.1 (hC_sub hx_inC); rw [hmC] at hf; cases hf
                · have hf := hpair.2 (hC_sub hx_inC); rw [hmC] at hf; cases hf
            · rintro ⟨⟨h1B, h2B⟩, ⟨h1C, h2C⟩, hcross⟩
              constructor
              · intro e heR heA hbe
                rw [← hBCeq, Finset.mem_union] at heA
                constructor
                · intro huA
                  rw [← hBCeq, Finset.mem_union] at huA
                  rcases heA with heB | heC <;> rcases huA with huB | huC
                  · exact (h1B e heR heB hbe).1 huB
                  · have hu_notB : Sum.inl (u e) ∉ B := Finset.disjoint_right.mp hBCdisj huC
                    have he_notC : Sum.inr e ∉ C := Finset.disjoint_left.mp hBCdisj heB
                    have hxB : u e ∈ Bnd B := Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, e, heR, Or.inl rfl, by simp [hu_notB, heB]⟩
                    have hxC : u e ∈ Bnd C := Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, e, heR, Or.inl rfl, by simp [huC, he_notC]⟩
                    cases hbu : bits (Sum.inl (u e))
                    · rfl
                    · exfalso
                      apply hcross (u e) hxB hxC (Or.inr huC)
                      refine ⟨?_, ?_⟩
                      · dsimp [maskOn]; rw [if_neg hu_notB, decide_eq_true_eq]
                        exact ⟨e, heR, heB, Or.inl rfl, hbe⟩
                      · dsimp [maskOn]; rw [if_pos huC]; exact hbu
                  · have hu_notC : Sum.inl (u e) ∉ C := Finset.disjoint_left.mp hBCdisj huB
                    have he_notB : Sum.inr e ∉ B := Finset.disjoint_right.mp hBCdisj heC
                    have hxB : u e ∈ Bnd B := Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, e, heR, Or.inl rfl, by simp [huB, he_notB]⟩
                    have hxC : u e ∈ Bnd C := Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, e, heR, Or.inl rfl, by simp [hu_notC, heC]⟩
                    cases hbu : bits (Sum.inl (u e))
                    · rfl
                    · exfalso
                      apply hcross (u e) hxB hxC (Or.inl huB)
                      refine ⟨?_, ?_⟩
                      · dsimp [maskOn]; rw [if_pos huB]; exact hbu
                      · dsimp [maskOn]; rw [if_neg hu_notC, decide_eq_true_eq]
                        exact ⟨e, heR, heC, Or.inl rfl, hbe⟩
                  · exact (h1C e heR heC hbe).1 huC
                · intro hvA
                  rw [← hBCeq, Finset.mem_union] at hvA
                  rcases heA with heB | heC <;> rcases hvA with hvB | hvC
                  · exact (h1B e heR heB hbe).2 hvB
                  · have hv_notB : Sum.inl (v e) ∉ B := Finset.disjoint_right.mp hBCdisj hvC
                    have he_notC : Sum.inr e ∉ C := Finset.disjoint_left.mp hBCdisj heB
                    have hxB : v e ∈ Bnd B := Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, e, heR, Or.inr rfl, by simp [hv_notB, heB]⟩
                    have hxC : v e ∈ Bnd C := Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, e, heR, Or.inr rfl, by simp [hvC, he_notC]⟩
                    cases hbv : bits (Sum.inl (v e))
                    · rfl
                    · exfalso
                      apply hcross (v e) hxB hxC (Or.inr hvC)
                      refine ⟨?_, ?_⟩
                      · dsimp [maskOn]; rw [if_neg hv_notB, decide_eq_true_eq]
                        exact ⟨e, heR, heB, Or.inr rfl, hbe⟩
                      · dsimp [maskOn]; rw [if_pos hvC]; exact hbv
                  · have hv_notC : Sum.inl (v e) ∉ C := Finset.disjoint_left.mp hBCdisj hvB
                    have he_notB : Sum.inr e ∉ B := Finset.disjoint_right.mp hBCdisj heC
                    have hxB : v e ∈ Bnd B := Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, e, heR, Or.inr rfl, by simp [hvB, he_notB]⟩
                    have hxC : v e ∈ Bnd C := Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, e, heR, Or.inr rfl, by simp [hv_notC, heC]⟩
                    cases hbv : bits (Sum.inl (v e))
                    · rfl
                    · exfalso
                      apply hcross (v e) hxB hxC (Or.inl hvB)
                      refine ⟨?_, ?_⟩
                      · dsimp [maskOn]; rw [if_pos hvB]; exact hbv
                      · dsimp [maskOn]; rw [if_neg hv_notC, decide_eq_true_eq]
                        exact ⟨e, heR, heC, Or.inr rfl, hbe⟩
                  · exact (h1C e heR heC hbe).2 hvC
              · intro x hxA
                rw [← hBCeq, Finset.mem_union] at hxA
                rcases hxA with hxB | hxC
                · exact h2B x hxB
                · exact h2C x hxC
          by_cases hgB : goodOn B bits
          · by_cases hgC : goodOn C bits
            · simp only [stateOf, hgB, hgC, ↓reduceIte]
              by_cases hcr : ∀ x : V, ∀ (hxB : x ∈ Bnd B) (hxC : x ∈ Bnd C),
                  (Sum.inl x ∈ B ∨ Sum.inl x ∈ C) →
                  ¬ (maskOn B bits ⟨x, hxB⟩ = true ∧ maskOn C bits ⟨x, hxC⟩ = true)
              · rw [if_pos hcr]
                have hgA : goodOn A bits := hgood_split.mpr ⟨hgB, hgC, hcr⟩
                rw [if_pos hgA]
                congr 2; funext i
                have hiA := i.2
                simp only [Bnd, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
                obtain ⟨e0, he0R, huv0, hiff0⟩ := hiA
                have hB_subA : B ⊆ A := hBCeq ▸ Finset.subset_union_left
                have hC_subA : C ⊆ A := hBCeq ▸ Finset.subset_union_right
                by_cases hiB : Sum.inl i.1 ∈ B
                · have hiA_in : Sum.inl i.1 ∈ A := hB_subA hiB
                  have he0_notA : Sum.inr e0 ∉ A := hiff0.mp hiA_in
                  have he0_notB : Sum.inr e0 ∉ B := fun h => he0_notA (hB_subA h)
                  have hBmem : i.1 ∈ Bnd B := Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, e0, he0R, huv0, by simp [hiB, he0_notB]⟩
                  dsimp [maskOn]
                  rw [if_pos hiB, dif_pos hBmem, if_pos hiB, if_pos hiA_in]
                · by_cases hiC : Sum.inl i.1 ∈ C
                  · have hiA_in : Sum.inl i.1 ∈ A := hC_subA hiC
                    have he0_notA : Sum.inr e0 ∉ A := hiff0.mp hiA_in
                    have he0_notC : Sum.inr e0 ∉ C := fun h => he0_notA (hC_subA h)
                    have hCmem : i.1 ∈ Bnd C := Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, e0, he0R, huv0, by simp [hiC, he0_notC]⟩
                    dsimp [maskOn]
                    rw [if_neg hiB, if_pos hiC, dif_pos hCmem, if_pos hiC, if_pos hiA_in]
                  · have hiA_not : Sum.inl i.1 ∉ A := by
                      intro hmem
                      have hmem' : Sum.inl i.1 ∈ B ∪ C := hBCeq.symm ▸ hmem
                      rcases Finset.mem_union.mp hmem' with h | h
                      · exact hiB h
                      · exact hiC h
                    dsimp [maskOn]
                    rw [if_neg hiB, if_neg hiC, if_neg hiA_not]
                    apply Bool.eq_iff_iff.mpr
                    simp only [Bool.or_eq_true, decide_eq_true_eq]
                    constructor
                    · rintro (h1 | h2)
                      · split_ifs at h1 with hBmem
                        rw [decide_eq_true_eq] at h1
                        obtain ⟨e, heR, heB, huv, hbe⟩ := h1
                        exact ⟨e, heR, hB_subA heB, huv, hbe⟩
                      · split_ifs at h2 with hCmem
                        rw [decide_eq_true_eq] at h2
                        obtain ⟨e, heR, heC, huv, hbe⟩ := h2
                        exact ⟨e, heR, hC_subA heC, huv, hbe⟩
                    · rintro ⟨e, heR, heA, huv, hbe⟩
                      have heA' : Sum.inr e ∈ B ∪ C := hBCeq.symm ▸ heA
                      rcases Finset.mem_union.mp heA' with heB | heC
                      · left
                        have hBmem : i.1 ∈ Bnd B := Finset.mem_filter.mpr
                          ⟨Finset.mem_univ _, e, heR, huv.imp Eq.symm Eq.symm, by simp [hiB, heB]⟩
                        rw [dif_pos hBmem, if_neg hiB, decide_eq_true_eq]
                        exact ⟨e, heR, heB, huv, hbe⟩
                      · right
                        have hCmem : i.1 ∈ Bnd C := Finset.mem_filter.mpr
                          ⟨Finset.mem_univ _, e, heR, huv.imp Eq.symm Eq.symm, by simp [hiC, heC]⟩
                        rw [dif_pos hCmem, if_neg hiC, decide_eq_true_eq]
                        exact ⟨e, heR, heC, huv, hbe⟩
              · rw [if_neg hcr]
                have hngA : ¬ goodOn A bits := fun hgA => hcr (hgood_split.mp hgA).2.2
                rw [if_neg hngA]
            · simp only [stateOf, hgB, hgC, ↓reduceIte]
              have hngA : ¬ goodOn A bits := fun hgA => hgC (hgood_split.mp hgA).2.1
              rw [if_neg hngA]
          · simp only [stateOf, hgB, ↓reduceIte]
            have hngA : ¬ goodOn A bits := fun hgA => hgB (hgood_split.mp hgA).1
            rw [if_neg hngA]
        · intro x
          dsimp [t, EvalTree.leafCount]
          rw [htB_v x, htC_v x]
          simp only [← hBCeq, Finset.mem_union]
          by_cases hB : Sum.inl x ∈ B
          · have hC : Sum.inl x ∉ C := Finset.disjoint_left.mp hBCdisj hB
            simp [hB, hC]
          · by_cases hC : Sum.inl x ∈ C <;> simp [hB, hC]
        · intro e he_notD
          dsimp [t, EvalTree.leafCount]
          rw [htB_r e he_notD, htC_r e he_notD]
          simp only [← hBCeq, Finset.mem_union]
          by_cases hB : Sum.inr e ∈ B
          · have hC : Sum.inr e ∉ C := Finset.disjoint_left.mp hBCdisj hB
            simp [hB, hC]
          · by_cases hC : Sum.inr e ∈ C <;> simp [hB, hC]
        · intro e heD
          dsimp [t, EvalTree.leafCount]
          rw [htB_d e heD, htC_d e heD, ← hBCeq, Finset.filter_union]
          rw [Finset.card_union_of_disjoint]
          exact Finset.disjoint_filter_filter hBCdisj
  have hlive_ne : live.Nonempty := ⟨Sum.inl ⟨0, hn⟩, by simp [live]⟩
  obtain ⟨t, ht_ev, ht_v, ht_r, ht_d⟩ := hbuild live.card live rfl hliveT hlive_ne
  refine ⟨t.size, t.size_pos, t.opOf, t.opOf_dag, (by intro i; convert t.opOf_parent i), ?_, ?_, ?_, ?_,
    t.readBitOf, t.mergeOf, fun z => (dec live hliveT z).isSome, ?_⟩
  · intro z
    rw [t.opOf_freq z]
    cases z with
    | inl x =>
      rw [ht_v x]; simp [live]
    | inr e =>
      by_cases heD : e ∈ D
      · rw [ht_d e heD]
        have hmem : Sum.inl (u e) ∈ live.filter (fun z => ∃ x : V, z = Sum.inl x ∧ (u e = x ∨ v e = x)) := by
          simp [live]
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      · rw [ht_r e heD]
        have heR : e ∈ R := Finset.mem_compl.mpr heD
        simp [live, heR]
  · intro e
    rw [t.opOf_freq (Sum.inr e)]
    by_cases heD : e ∈ D
    · rw [ht_d e heD]
      have hsub2 : live.filter (fun z => ∃ x : V, z = Sum.inl x ∧ (u e = x ∨ v e = x)) ⊆
          {Sum.inl (u e), Sum.inl (v e)} := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        obtain ⟨_, x, rfl, rfl | rfl⟩ := hz
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact le_trans (Finset.card_le_card hsub2) Finset.card_le_two
    · rw [ht_r e heD]; split_ifs <;> omega
  · intro e he_notD
    rw [t.opOf_freq (Sum.inr e), ht_r e he_notD]
    have heR : e ∈ R := Finset.mem_compl.mpr he_notD
    simp [live, heR]
  · have hemp : Finset.univ.filter (fun i : V => 1 < (Finset.univ.filter (fun j : Fin t.size => t.opOf j = Sum.inl (Sum.inl i))).card) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [t.opOf_freq (Sum.inl i), ht_v i]; simp [live]
    rw [hemp]; simp
  · intro bits
    refine ⟨t.evalVec bits, t.evalVec_spec bits, ?_⟩
    intro j hj
    dsimp only
    rw [t.evalVec_root bits j hj, ht_ev bits, hdec_enc live hliveT]
    dsimp [stateOf]
    have hgood_iff : goodOn live bits ↔
        ∀ e : E, bits (Sum.inr e) = true →
          bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false := by
      constructor
      · rintro ⟨h1, h2⟩ e hbe
        by_cases heD : e ∈ D
        · exact ⟨h2 (u e) (by simp [live]) e heD (Or.inl rfl) hbe,
                 h2 (v e) (by simp [live]) e heD (Or.inr rfl) hbe⟩
        · have heR : e ∈ R := Finset.mem_compl.mpr heD
          have ⟨hu, hv⟩ := h1 e heR (by simp [live, heR]) hbe
          exact ⟨hu (by simp [live]), hv (by simp [live])⟩
      · intro hall
        refine ⟨fun e _ _ hbe => ⟨fun _ => (hall e hbe).1, fun _ => (hall e hbe).2⟩, ?_⟩
        intro x _ e _ huv hbe
        rcases huv with rfl | rfl
        · exact (hall e hbe).1
        · exact (hall e hbe).2
    by_cases hg : goodOn live bits
    · rw [if_pos hg]
      simp only [Option.isSome_some, true_iff]
      exact hgood_iff.mp hg
    · rw [if_neg hg]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact hgood_iff.not.mp hg


open Classical in
lemma layout_edge_bound {n q b : ℕ} (hn : 2 ≤ n) (u v : Fin q → Fin n)
    (hlt : ∀ e : Fin q, u e < v e)
    (hsimp : ∀ e1 e2 : Fin q, u e1 = u e2 → v e1 = v e2 → e1 = e2)
    (D : Finset (Fin q))
    (T : Finset (Finset (Fin n ⊕ Fin q)))
    (hliveT : Finset.univ.filter (fun z : Fin n ⊕ Fin q => z.elim (fun _ => True) (fun e => e ∈ Dᶜ)) ∈ T)
    (hlamT : ∀ A ∈ T, ∀ B ∈ T, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (hsplitT : ∀ A ∈ T, 1 < A.card → ∃ B ∈ T, ∃ C ∈ T,
      B.Nonempty ∧ C.Nonempty ∧ Disjoint B C ∧ B ∪ C = A)
    (hbdT : ∀ A ∈ T, (Finset.univ.filter (fun i : Fin n => ∃ e ∈ Dᶜ, (i = u e ∨ i = v e) ∧
      (Sum.inl i ∈ A ↔ Sum.inr e ∉ A))).card ≤ b) :
    Dᶜ.card ≤ (3 * b + 2) * n := by
  let V := Fin n
  let E := Fin q
  let K := V ⊕ E
  let R : Finset E := Dᶜ
  let live : Finset K := Finset.univ.filter (fun z : K => z.elim (fun _ => True) (fun e => e ∈ R))
  let Bnd : Finset K → Finset V := fun A =>
    Finset.univ.filter (fun i : V => ∃ e ∈ R, (i = u e ∨ i = v e) ∧ (Sum.inl i ∈ A ↔ Sum.inr e ∉ A))
  let inc : V → Finset K := fun x =>
    insert (Sum.inl x) ((R.filter (fun e => u e = x ∨ v e = x)).image Sum.inr)
  have hinc_sub : ∀ x : V, inc x ⊆ live := by
    intro x z hz
    simp only [inc, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hz
    simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz with rfl | ⟨e, ⟨heR, _⟩, rfl⟩
    · trivial
    · exact heR
  have htop_ex : ∀ x : V, ∃ A ∈ T.filter (fun A => inc x ⊆ A),
      ∀ A' ∈ T.filter (fun A => inc x ⊆ A), A.card ≤ A'.card := by
    intro x
    apply Finset.exists_min_image (T.filter (fun A => inc x ⊆ A)) Finset.card
    exact ⟨live, Finset.mem_filter.mpr ⟨hliveT, hinc_sub x⟩⟩
  let top : V → Finset K := fun x => (htop_ex x).choose
  have htop_T : ∀ x : V, top x ∈ T := fun x => (Finset.mem_filter.mp (htop_ex x).choose_spec.1).1
  have htop_inc : ∀ x : V, inc x ⊆ top x := fun x => (Finset.mem_filter.mp (htop_ex x).choose_spec.1).2
  have htop_card_min : ∀ x : V, ∀ A ∈ T, inc x ⊆ A → (top x).card ≤ A.card :=
    fun x A hAT hinc => (htop_ex x).choose_spec.2 A (Finset.mem_filter.mpr ⟨hAT, hinc⟩)
  have htop_min : ∀ x : V, ∀ A ∈ T, inc x ⊆ A → top x ⊆ A := by
    intro x A hAT hinc
    have hx_in : Sum.inl x ∈ top x := htop_inc x (Finset.mem_insert_self _ _)
    have hx_A : Sum.inl x ∈ A := hinc (Finset.mem_insert_self _ _)
    rcases hlamT (top x) (htop_T x) A hAT with h1 | h2 | h3
    · exact h1
    · have hle := htop_card_min x A hAT hinc
      have heq := Finset.eq_of_subset_of_card_le h2 hle
      rw [heq]
    · exact absurd hx_A (Finset.disjoint_left.mp h3 hx_in)
  have hedge_comp : ∀ e ∈ R, top (u e) ⊆ top (v e) ∨ top (v e) ⊆ top (u e) := by
    intro e heR
    have he_u : Sum.inr e ∈ top (u e) := htop_inc (u e) (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨heR, Or.inl rfl⟩, rfl⟩))
    have he_v : Sum.inr e ∈ top (v e) := htop_inc (v e) (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨e, Finset.mem_filter.mpr ⟨heR, Or.inr rfl⟩, rfl⟩))
    rcases hlamT (top (u e)) (htop_T (u e)) (top (v e)) (htop_T (v e)) with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd he_v (Finset.disjoint_left.mp h3 he_u)
  let deep : E → V := fun e => if top (u e) ⊆ top (v e) then u e else v e
  let shal : E → V := fun e => if top (u e) ⊆ top (v e) then v e else u e
  have hcharge_le : ∀ x : V, (R.filter (fun e => deep e = x)).card ≤ 3 * b := by
    intro x
    let Ch := R.filter (fun e => deep e = x)
    change Ch.card ≤ 3 * b
    by_cases hne : Ch.Nonempty
    · obtain ⟨e0, he0⟩ := hne
      have he0R : e0 ∈ R := (Finset.mem_filter.mp he0).1
      have he0d : deep e0 = x := (Finset.mem_filter.mp he0).2
      have hx_uv0 : u e0 = x ∨ v e0 = x := by
        dsimp [deep] at he0d; split_ifs at he0d <;> simp [he0d]
      have hx_in : Sum.inl x ∈ top x := htop_inc x (Finset.mem_insert_self _ _)
      have he0_in : Sum.inr e0 ∈ top x := htop_inc x (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨e0, Finset.mem_filter.mpr ⟨he0R, hx_uv0⟩, rfl⟩))
      have hcard_gt1 : 1 < (top x).card := by
        have hsub2 : ({Sum.inl x, Sum.inr e0} : Finset K) ⊆ top x := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hx_in
          · exact he0_in
        have h2 : ({Sum.inl x, Sum.inr e0} : Finset K).card = 2 := by
          rw [Finset.card_pair]; intro h; cases h
        have := Finset.card_le_card hsub2
        omega
      obtain ⟨B, hBT, C, hCT, hBne, hCne, hBCdisj, hBCeq⟩ := hsplitT (top x) (htop_T x) hcard_gt1
      have hsub_img : Ch.image shal ⊆ Bnd (top x) ∪ Bnd B ∪ Bnd C := by
        intro y hy
        obtain ⟨e, heCh, rfl⟩ := Finset.mem_image.mp hy
        have heR : e ∈ R := (Finset.mem_filter.mp heCh).1
        have hed : deep e = x := (Finset.mem_filter.mp heCh).2
        have htop_xy : top x ⊆ top (shal e) := by
          rw [← hed]
          dsimp [deep, shal]
          by_cases hsub : top (u e) ⊆ top (v e)
          · rw [if_pos hsub, if_pos hsub]; exact hsub
          · rw [if_neg hsub, if_neg hsub]
            rcases hedge_comp e heR with h1 | h2
            · exact absurd h1 hsub
            · exact h2
        have huv_pair : (u e = x ∧ v e = shal e) ∨ (v e = x ∧ u e = shal e) := by
          dsimp [deep, shal] at hed ⊢
          by_cases hsub : top (u e) ⊆ top (v e)
          · rw [if_pos hsub] at hed ⊢; exact Or.inl ⟨hed, rfl⟩
          · rw [if_neg hsub] at hed ⊢; exact Or.inr ⟨hed, rfl⟩
        have he_inA : Sum.inr e ∈ top x := by
          have hx_uv : u e = x ∨ v e = x := by rcases huv_pair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
          exact htop_inc x (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨e, Finset.mem_filter.mpr ⟨heR, hx_uv⟩, rfl⟩))
        have hshal_uv : shal e = u e ∨ shal e = v e := by
          rcases huv_pair with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr h2.symm
          · exact Or.inl h2.symm
        simp only [Finset.mem_union]
        by_cases hincA : inc (shal e) ⊆ top x
        · have htop_eq : top (shal e) = top x := Finset.Subset.antisymm (htop_min (shal e) (top x) (htop_T x) hincA) htop_xy
          have hcard_sum : B.card + C.card = (top x).card := by
            rw [← Finset.card_union_of_disjoint hBCdisj, hBCeq]
          have hnotB : ¬ (inc (shal e) ⊆ B) := by
            intro hsub
            have hle := htop_card_min (shal e) B hBT hsub
            rw [htop_eq] at hle
            have := Finset.card_pos.mpr hCne; omega
          have hnotC : ¬ (inc (shal e) ⊆ C) := by
            intro hsub
            have hle := htop_card_min (shal e) C hCT hsub
            rw [htop_eq] at hle
            have := Finset.card_pos.mpr hBne; omega
          have hyA : Sum.inl (shal e) ∈ top x := hincA (Finset.mem_insert_self _ _)
          have hyBC : Sum.inl (shal e) ∈ B ∪ C := hBCeq.symm ▸ hyA
          rcases Finset.mem_union.mp hyBC with hyB | hyC
          · refine Or.inl (Or.inr ?_)
            simp only [Bnd, Finset.mem_filter, Finset.mem_univ, true_and]
            have hex_diff : ∃ z ∈ inc (shal e), z ∉ B := by
              by_contra hno; push Not at hno; exact hnotB hno
            obtain ⟨z, hz_inc, hz_notB⟩ := hex_diff
            simp only [inc, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hz_inc
            rcases hz_inc with rfl | ⟨e', ⟨he'R, huv'⟩, rfl⟩
            · exact absurd hyB hz_notB
            · exact ⟨e', he'R, huv'.imp Eq.symm Eq.symm, by simp [hyB, hz_notB]⟩
          · refine Or.inr ?_
            simp only [Bnd, Finset.mem_filter, Finset.mem_univ, true_and]
            have hex_diff : ∃ z ∈ inc (shal e), z ∉ C := by
              by_contra hno; push Not at hno; exact hnotC hno
            obtain ⟨z, hz_inc, hz_notC⟩ := hex_diff
            simp only [inc, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hz_inc
            rcases hz_inc with rfl | ⟨e', ⟨he'R, huv'⟩, rfl⟩
            · exact absurd hyC hz_notC
            · exact ⟨e', he'R, huv'.imp Eq.symm Eq.symm, by simp [hyC, hz_notC]⟩
        · refine Or.inl (Or.inl ?_)
          simp only [Bnd, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hyA : Sum.inl (shal e) ∈ top x
          · have hex_diff : ∃ z ∈ inc (shal e), z ∉ top x := by
              by_contra hno; push Not at hno; exact hincA hno
            obtain ⟨z, hz_inc, hz_notA⟩ := hex_diff
            simp only [inc, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hz_inc
            rcases hz_inc with rfl | ⟨e', ⟨he'R, huv'⟩, rfl⟩
            · exact absurd hyA hz_notA
            · exact ⟨e', he'R, huv'.imp Eq.symm Eq.symm, by simp [hyA, hz_notA]⟩
          · exact ⟨e, heR, hshal_uv, by simp [hyA, he_inA]⟩
      have hinj : Set.InjOn shal (Ch : Set E) := by
        intro e1 he1 e2 he2 hseq
        have hd1 : deep e1 = x := (Finset.mem_filter.mp (Finset.mem_coe.mp he1)).2
        have hd2 : deep e2 = x := (Finset.mem_filter.mp (Finset.mem_coe.mp he2)).2
        have hp1 : (u e1 = x ∧ v e1 = shal e1) ∨ (v e1 = x ∧ u e1 = shal e1) := by
          dsimp [deep, shal] at hd1 ⊢; split_ifs at hd1 ⊢
          · exact Or.inl ⟨hd1, rfl⟩
          · exact Or.inr ⟨hd1, rfl⟩
        have hp2 : (u e2 = x ∧ v e2 = shal e2) ∨ (v e2 = x ∧ u e2 = shal e2) := by
          dsimp [deep, shal] at hd2 ⊢; split_ifs at hd2 ⊢
          · exact Or.inl ⟨hd2, rfl⟩
          · exact Or.inr ⟨hd2, rfl⟩
        have hlt1 := hlt e1
        have hlt2 := hlt e2
        rcases hp1 with ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩ <;> rcases hp2 with ⟨hu2, hv2⟩ | ⟨hv2, hu2⟩
        · exact hsimp e1 e2 (hu1.trans hu2.symm) (hv1.trans (hseq.trans hv2.symm))
        · exfalso; rw [hu1, hv1] at hlt1; rw [hu2, hv2, ← hseq] at hlt2; exact lt_asymm hlt1 hlt2
        · exfalso; rw [hu1, hv1] at hlt1; rw [hu2, hv2, ← hseq] at hlt2; exact lt_asymm hlt1 hlt2
        · exact hsimp e1 e2 (hu1.trans (hseq.trans hu2.symm)) (hv1.trans hv2.symm)
      have hcard_eq : (Ch.image shal).card = Ch.card := Finset.card_image_of_injOn hinj
      have h1 := Finset.card_le_card hsub_img
      have h2 := Finset.card_union_le (Bnd (top x) ∪ Bnd B) (Bnd C)
      have h3 := Finset.card_union_le (Bnd (top x)) (Bnd B)
      have hbA : (Bnd (top x)).card ≤ b := hbdT (top x) (htop_T x)
      have hbB : (Bnd B).card ≤ b := hbdT B hBT
      have hbC : (Bnd C).card ≤ b := hbdT C hCT
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  have hRsum : R.card = ∑ x : V, (R.filter (fun e => deep e = x)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun he => ⟨deep e, he, rfl⟩, fun ⟨_, he, _⟩ => he⟩
    · intro x _ y _ hxy
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hxy (h1.2.symm.trans h2.2)
  have hsum_le : (∑ x : V, (R.filter (fun e => deep e = x)).card) ≤ ∑ _x : V, (3 * b) :=
    Finset.sum_le_sum (fun x _ => hcharge_le x)
  have hconst : (∑ _x : V, (3 * b)) = n * (3 * b) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
  rw [hRsum]
  have hmul : n * (3 * b) ≤ (3 * b + 2) * n := by nlinarith
  omega

open Classical in
lemma small_pairs_card {n L : ℕ} (hn : 2 ≤ n) (hL : L < n) :
    2 * (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < p.2.val ∧ p.2.val - p.1.val ≤ L)).card =
      L * (2 * n - L - 1) := by
  let S := Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < p.2.val ∧ p.2.val - p.1.val ≤ L)
  have hpart : S.card = ∑ d : Fin L, (Finset.univ.filter (fun i : Fin n => i.val + (d.val + 1) < n)).card := by
    have hbi : S = (Finset.univ : Finset (Fin L)).biUnion (fun d =>
        S.filter (fun p => p.2.val - p.1.val = d.val + 1)) := by
      ext p; simp only [S, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨⟨p.2.val - p.1.val - 1, by omega⟩, ⟨h1, h2⟩, by dsimp; omega⟩
      · rintro ⟨_, h, _⟩; exact h
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro d _
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have := p.2.isLt; omega
      · intro p1 hp1 p2 hp2 h1
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact Prod.ext h1 (Fin.ext (by have := congrArg Fin.val h1; omega))
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨(i, ⟨i.val + (d.val + 1), hi⟩), ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro d1 _ d2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (Fin.ext (by omega))
  have hfib : ∀ d : Fin L, (Finset.univ.filter (fun i : Fin n => i.val + (d.val + 1) < n)).card = n - (d.val + 1) := by
    intro d
    have hcard : (Finset.univ.filter (fun i : Fin n => i.val + (d.val + 1) < n)).card =
        (Finset.univ : Finset (Fin (n - (d.val + 1)))).card := by
      apply Finset.card_bij (fun i hi => ⟨i.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k _
        refine ⟨⟨k.val, by have := k.isLt; omega⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := k.isLt; omega
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  have hsum1 : S.card = ∑ d : Fin L, (n - (d.val + 1)) := by
    rw [hpart]; exact Finset.sum_congr rfl (fun d _ => hfib d)
  have hrev : (∑ d : Fin L, (n - (d.val + 1))) = ∑ d : Fin L, (n - (L - d.val)) := by
    let rev : Fin L ≃ Fin L :=
      { toFun := fun d => ⟨L - 1 - d.val, by have := d.isLt; omega⟩
        invFun := fun d => ⟨L - 1 - d.val, by have := d.isLt; omega⟩
        left_inv := fun d => Fin.ext (by have := d.isLt; dsimp; omega)
        right_inv := fun d => Fin.ext (by have := d.isLt; dsimp; omega) }
    rw [← Equiv.sum_comp rev (fun d : Fin L => n - (d.val + 1))]
    apply Finset.sum_congr rfl
    intro d _; dsimp [rev]; have := d.isLt; congr 1; omega
  have h2sum : 2 * S.card = ∑ d : Fin L, ((n - (d.val + 1)) + (n - (L - d.val))) := by
    rw [two_mul, hsum1, Finset.sum_add_distrib]
    conv_lhs => rhs; rw [hrev]
  have hconst_term : ∀ d : Fin L, (n - (d.val + 1)) + (n - (L - d.val)) = 2 * n - L - 1 := by
    intro d; have := d.isLt; omega
  rw [h2sum]
  calc (∑ d : Fin L, ((n - (d.val + 1)) + (n - (L - d.val))))
      = ∑ _d : Fin L, (2 * n - L - 1) := Finset.sum_congr rfl (fun d _ => hconst_term d)
    _ = L * (2 * n - L - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl

open Classical in
lemma caterpillar_layout {n q L : ℕ} (hn : 0 < n) (u v : Fin q → Fin n)
    (hlt : ∀ e : Fin q, u e < v e)
    (D : Finset (Fin q))
    (hdist : ∀ e ∈ Dᶜ, (v e).val - (u e).val ≤ L)
    (hLpos : Dᶜ.Nonempty → 1 ≤ L) :
    let R := Dᶜ
    let live := Finset.univ.filter (fun z : Fin n ⊕ Fin q => z.elim (fun _ => True) (fun e => e ∈ R))
    ∃ T : Finset (Finset (Fin n ⊕ Fin q)), live ∈ T ∧ (∀ z ∈ live, {z} ∈ T) ∧
      (∀ A ∈ T, A ⊆ live) ∧
      (∀ A ∈ T, ∀ B ∈ T, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧
      (∀ A ∈ T, 1 < A.card → ∃ B ∈ T, ∃ C ∈ T,
        B.Nonempty ∧ C.Nonempty ∧ Disjoint B C ∧ B ∪ C = A) ∧
      ∀ A ∈ T, (Finset.univ.filter (fun i : Fin n => ∃ e ∈ R, (i = u e ∨ i = v e) ∧
        (Sum.inl i ∈ A ↔ Sum.inr e ∉ A))).card ≤ L + 1 := by
  intro R live
  let V := Fin n
  let E := Fin q
  let K := V ⊕ E
  let key : K → ℕ := fun z => z.elim Fin.val (fun e => (u e).val)
  let blk : V → List K := fun x => Sum.inl x :: (R.filter (fun e => u e = x)).toList.map Sum.inr
  let ls : List K := (List.finRange n).flatMap blk
  have hblk_key : ∀ x : V, ∀ z ∈ blk x, key z = x.val := by
    intro x z hz
    simp only [blk, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_filter] at hz
    rcases hz with rfl | ⟨e, ⟨_, hux⟩, rfl⟩
    · rfl
    · simp [key, hux]
  have hblk_nodup : ∀ x : V, (blk x).Nodup := by
    intro x
    rw [List.nodup_cons]
    constructor
    · simp only [List.mem_map, not_exists, not_and]; intro e _ h; cases h
    · exact List.Nodup.map (fun _ _ h => Sum.inr.inj h) (Finset.nodup_toList _)
  have hls_nodup : ls.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => hblk_nodup x, ?_⟩
    exact List.Pairwise.imp (fun {x y} hxy z hzx hzy => by
      have kx := hblk_key x z hzx
      have ky := hblk_key y z hzy
      exact hxy (Fin.ext (kx.symm.trans ky))) (List.nodup_finRange n)
  have hls_mem : ∀ z : K, z ∈ ls ↔ z ∈ live := by
    intro z
    simp only [ls, List.mem_flatMap, blk, List.mem_cons, List.mem_map,
      Finset.mem_toList, Finset.mem_filter, live, Finset.mem_univ, true_and]
    cases z with
    | inl x =>
      simp only [Sum.inl.injEq, Sum.elim_inl, iff_true]
      exact ⟨x, List.mem_finRange x, Or.inl rfl⟩
    | inr e =>
      simp only [Sum.inr.injEq, Sum.elim_inr]
      constructor
      · rintro ⟨x, _, h | ⟨e', ⟨he'R, _⟩, heq⟩⟩
        · cases h
        · cases heq; exact he'R
      · intro heR
        exact ⟨u e, List.mem_finRange (u e), Or.inr ⟨e, ⟨heR, rfl⟩, rfl⟩⟩
  have hls_mono : List.Pairwise (fun a b => key a ≤ key b) ls := by
    have hfr_mono : List.Pairwise (fun a b : Fin n => a.val < b.val) (List.finRange n) := by
      rw [List.pairwise_iff_get]
      intro i j hij; simpa using hij
    have hpw : ∀ (xs : List V), xs.Pairwise (fun a b : V => a.val < b.val) →
        (xs.flatMap blk).Pairwise (fun a b => key a ≤ key b) := by
      intro xs
      induction xs with
      | nil => intro _; exact List.Pairwise.nil
      | cons x rest ih =>
        intro hxs
        rw [List.pairwise_cons] at hxs
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨?_, ih hxs.2, ?_⟩
        · have : ∀ l : List K, (∀ z ∈ l, key z = x.val) → l.Pairwise (fun a b => key a ≤ key b) := by
            intro l
            induction l with
            | nil => intro _; exact List.Pairwise.nil
            | cons a t iht =>
              intro hall
              rw [List.pairwise_cons]
              refine ⟨fun b hb => ?_, iht (fun z hz => hall z (List.mem_cons_of_mem a hz))⟩
              rw [hall a List.mem_cons_self, hall b (List.mem_cons_of_mem a hb)]
          exact this (blk x) (hblk_key x)
        · intro a ha b hb
          rw [List.mem_flatMap] at hb
          obtain ⟨y, hy, hby⟩ := hb
          rw [hblk_key x a ha, hblk_key y b hby]
          exact le_of_lt (hxs.1 y hy)
    exact hpw (List.finRange n) hfr_mono
  have hls_pos : 0 < ls.length := by
    have hmem : Sum.inl ⟨0, hn⟩ ∈ ls := (hls_mem _).mpr (by simp [live])
    exact List.length_pos_of_mem hmem
  let pref : ℕ → Finset K := fun k => (ls.take k).toFinset
  have hpref_sub_live : ∀ k, pref k ⊆ live := by
    intro k z hz
    rw [List.mem_toFinset] at hz
    exact (hls_mem z).mp (List.mem_of_mem_take hz)
  have hpref_card : ∀ k ≤ ls.length, (pref k).card = k := by
    intro k hk
    dsimp [pref]
    rw [List.toFinset_card_of_nodup (hls_nodup.take), List.length_take, Nat.min_eq_left hk]
  have hpref_full : pref ls.length = live := by
    ext z; simp only [pref, List.take_length, List.mem_toFinset]; exact hls_mem z
  have hpref_mono : ∀ {a b}, a ≤ b → pref a ⊆ pref b := by
    intro a b hab z hz
    simp only [pref, List.mem_toFinset] at hz ⊢
    exact List.mem_take_iff_getElem.mpr (by
      obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp hz
      exact ⟨i, by omega, rfl⟩)
  let T : Finset (Finset K) :=
    (live.image (fun z => ({z} : Finset K))) ∪
    ((Finset.range ls.length).image (fun k => pref (k + 1)))
  have hT_mem : ∀ A : Finset K, A ∈ T ↔ (∃ z ∈ live, A = {z}) ∨ (∃ k < ls.length, A = pref (k + 1)) := by
    intro A; simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (⟨z, hz, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr ⟨k, hk, rfl⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr ⟨k, hk, rfl⟩
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT_mem]; right
    refine ⟨ls.length - 1, by omega, ?_⟩
    have : ls.length - 1 + 1 = ls.length := by omega
    rw [this, hpref_full]
  · intro z hz; rw [hT_mem]; exact Or.inl ⟨z, hz, rfl⟩
  · intro A hA
    rcases (hT_mem A).mp hA with ⟨z, hz, rfl⟩ | ⟨k, _, rfl⟩
    · exact Finset.singleton_subset_iff.mpr hz
    · exact hpref_sub_live (k + 1)
  · intro A hA B hB
    rcases (hT_mem A).mp hA with ⟨z1, _, rfl⟩ | ⟨k1, _, rfl⟩ <;>
    rcases (hT_mem B).mp hB with ⟨z2, _, rfl⟩ | ⟨k2, _, rfl⟩
    · by_cases h : z1 = z2
      · subst h; exact Or.inl Finset.Subset.rfl
      · exact Or.inr (Or.inr (Finset.disjoint_singleton.mpr h))
    · by_cases h : z1 ∈ pref (k2 + 1)
      · exact Or.inl (Finset.singleton_subset_iff.mpr h)
      · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr h))
    · by_cases h : z2 ∈ pref (k1 + 1)
      · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr h))
      · exact Or.inr (Or.inr (Finset.disjoint_singleton_right.mpr h))
    · by_cases h : k1 ≤ k2
      · exact Or.inl (hpref_mono (by omega))
      · exact Or.inr (Or.inl (hpref_mono (by omega)))
  · intro A hA hgt1
    rcases (hT_mem A).mp hA with ⟨z, _, rfl⟩ | ⟨k, hk, rfl⟩
    · simp at hgt1
    · have hkpos : 0 < k := by
        have hc := hpref_card (k + 1) (by omega); omega
      let z_last : K := ls[k]'hk
      have hz_live : z_last ∈ live := (hls_mem z_last).mp (List.getElem_mem hk)
      refine ⟨pref k, ?_, {z_last}, ?_, ?_, Finset.singleton_nonempty _, ?_, ?_⟩
      · rw [hT_mem]; right; refine ⟨k - 1, by omega, ?_⟩
        congr 1; omega
      · rw [hT_mem]; left; exact ⟨z_last, hz_live, rfl⟩
      · exact Finset.card_pos.mp (by rw [hpref_card k (by omega)]; omega)
      · rw [Finset.disjoint_singleton_right]
        intro hmem
        simp only [pref, List.mem_toFinset] at hmem
        obtain ⟨i, hi, heq⟩ := List.mem_take_iff_getElem.mp hmem
        have hi' : i < ls.length := by omega
        have hij := (List.Nodup.getElem_inj_iff hls_nodup).mp (heq : ls[i]'hi' = ls[k]'hk)
        omega
      · ext z; simp only [pref, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset]
        rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append, List.mem_singleton]
  · intro A hA
    by_cases hRemp : R = ∅
    · have hemp : Finset.univ.filter (fun i : V => ∃ e ∈ R, (i = u e ∨ i = v e) ∧
          (Sum.inl i ∈ A ↔ Sum.inr e ∉ A)) = ∅ := by
        ext i; simp [hRemp]
      rw [hemp, Finset.card_empty]; omega
    · have hL1 : 1 ≤ L := hLpos (Finset.nonempty_iff_ne_empty.mpr hRemp)
      rcases (hT_mem A).mp hA with ⟨z, _, rfl⟩ | ⟨k, hk, rfl⟩
      · cases z with
        | inl x =>
          have hsub : Finset.univ.filter (fun i : V => ∃ e ∈ R, (i = u e ∨ i = v e) ∧
              (Sum.inl i ∈ ({Sum.inl x} : Finset K) ↔ Sum.inr e ∉ ({Sum.inl x} : Finset K))) ⊆ {x} := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
            obtain ⟨e, _, _, hiff⟩ := hi
            exact Sum.inl.inj (hiff.mpr (by intro h; cases h))
          exact le_trans (Finset.card_le_card hsub) (by simp)
        | inr e0 =>
          have hsub : Finset.univ.filter (fun i : V => ∃ e ∈ R, (i = u e ∨ i = v e) ∧
              (Sum.inl i ∈ ({Sum.inr e0} : Finset K) ↔ Sum.inr e ∉ ({Sum.inr e0} : Finset K))) ⊆ {u e0, v e0} := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
            obtain ⟨e, _, huv, hiff⟩ := hi
            have heq : e = e0 := by
              by_contra hne
              have h1 : ¬ ((Sum.inr e : K) = Sum.inr e0) := fun h => hne (Sum.inr.inj h)
              have h2 := hiff.mpr h1; cases h2
            subst heq; exact huv
          have hle2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
          exact le_trans hle2 (by omega)
      · let x0 : ℕ := key (ls[k]'hk)
        have hlt_in : ∀ z ∈ live, key z < x0 → z ∈ pref (k + 1) := by
          intro z hz hkz
          have hzls := (hls_mem z).mpr hz
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzls
          simp only [pref, List.mem_toFinset]
          refine List.mem_take_iff_getElem.mpr ⟨i, ?_, rfl⟩
          have : i ≤ k := by
            by_contra hgt
            have hle := List.pairwise_iff_getElem.mp hls_mono k i hk hi (by omega)
            dsimp [x0] at hkz; omega
          omega
        have hgt_out : ∀ z ∈ live, x0 < key z → z ∉ pref (k + 1) := by
          intro z _ hkz hmem
          simp only [pref, List.mem_toFinset] at hmem
          obtain ⟨i, hi, hget⟩ := List.mem_take_iff_getElem.mp hmem
          by_cases hik : i = k
          · subst hik; rw [← hget] at hkz; exact lt_irrefl _ hkz
          · have hi_lt : i < ls.length := by omega
            have hle := List.pairwise_iff_getElem.mp hls_mono i k hi_lt hk (by omega)
            rw [hget] at hle; dsimp [x0] at hkz; omega
        have hsub : Finset.univ.filter (fun i : V => ∃ e ∈ R, (i = u e ∨ i = v e) ∧
            (Sum.inl i ∈ pref (k + 1) ↔ Sum.inr e ∉ pref (k + 1))) ⊆
            Finset.univ.filter (fun i : V => x0 ≤ i.val ∧ i.val ≤ x0 + L) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          obtain ⟨e, heR, huv, hiff⟩ := hi
          have hi_live : Sum.inl i ∈ live := by simp [live]
          have he_live : Sum.inr e ∈ live := by simp [live, heR]
          have hd := hdist e heR
          have hlt_e := hlt e
          rcases huv with rfl | rfl
          · constructor
            · by_contra hlt0
              have h1 := hlt_in (Sum.inl (u e)) hi_live (by dsimp [key]; omega)
              have h2 := hlt_in (Sum.inr e) he_live (by dsimp [key]; omega)
              exact (hiff.mp h1) h2
            · by_contra hgt0
              have h1 := hgt_out (Sum.inl (u e)) hi_live (by dsimp [key]; omega)
              have h2 := hgt_out (Sum.inr e) he_live (by dsimp [key]; omega)
              exact h1 (hiff.mpr h2)
          · constructor
            · by_contra hlt0
              have h1 := hlt_in (Sum.inl (v e)) hi_live (by dsimp [key]; omega)
              have h2 := hlt_in (Sum.inr e) he_live (by dsimp [key]; have : (u e).val < (v e).val := hlt_e; omega)
              exact (hiff.mp h1) h2
            · by_contra hgt0
              have h1 := hgt_out (Sum.inl (v e)) hi_live (by dsimp [key]; omega)
              have h2 := hgt_out (Sum.inr e) he_live (by dsimp [key]; omega)
              exact h1 (hiff.mpr h2)
        have hband : (Finset.univ.filter (fun i : V => x0 ≤ i.val ∧ i.val ≤ x0 + L)).card ≤ L + 1 := by
          let f : V → Fin (L + 1) := fun i => ⟨if h : i.val - x0 < L + 1 then i.val - x0 else 0, by split_ifs <;> omega⟩
          have hinj : Set.InjOn f ((Finset.univ.filter (fun i : V => x0 ≤ i.val ∧ i.val ≤ x0 + L)) : Set V) := by
            intro i1 hi1 i2 hi2 heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
            have hv := congrArg Fin.val heq
            dsimp [f] at hv
            rw [if_pos (by omega), if_pos (by omega)] at hv
            exact Fin.ext (by omega)
          have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
          simpa using hle
        exact le_trans (Finset.card_le_card hsub) hband

end PEqualNP.Outside.L_lib_2876_aux

theorem PEqualNP.Outside.L_lib_2876 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ, 2 ≤ n →
  let V := Fin n
  let E := {ij : V × V // ij.1 < ij.2}
  let K := V ⊕ E
  let u := fun e : E => e.val.1
  let v := fun e : E => e.val.2
  let q := Fintype.card E
  let works := fun (w extra repeated cap : ℕ) =>
    let Z := Fin (2^w)
    ∃ N : ℕ, 0 < N ∧ ∃ op : Fin N → K ⊕ (Fin N × Fin N),
      (∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) ∧
      (∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a,b) ∧ (i=a ∨ i=b))).card =
        (if i.val+1=N then 0 else 1)) ∧
      let freq := fun z : K => (Finset.univ.filter (fun j => op j = Sum.inl z)).card
      (∀ z, 1 ≤ freq z) ∧ (∀ e : E, freq (Sum.inr e) ≤ cap) ∧
      (Finset.univ.filter (fun e : E => 1 < freq (Sum.inr e))).card ≤ extra ∧
      (Finset.univ.filter (fun i : V => 1 < freq (Sum.inl i))).card ≤ repeated ∧
      ∃ (readBit : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z) (out : Z → Bool),
        ∀ bits : K → Bool, ∃ val : Fin N → Z,
          (∀ j, val j = (op j).elim (fun z => readBit j (bits z))
            (fun p => merge j (val p.1) (val p.2))) ∧
          ∀ j, j.val+1=N → (out (val j) = true ↔ ∀ e : E, bits (Sum.inr e) = true →
            bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)
  (∀ w extra repeated cap, works w extra repeated cap →
    q ≤ extra+(12*w+3*repeated+2)*n) ∧
    ∀ extra : ℕ, works (3+(2*(q-extra)+n-1)/n) extra 0 2) := by
  classical
  intro n hn V E K u v q works
  have hn0 : 0 < n := by omega
  have hq_eq : Fintype.card E = q := by dsimp only [q]; congr 1; exact Subsingleton.elim _ _
  let eE : E ≃ Fin q := (Fintype.equivFin E).trans (Fin.castOrderIso hq_eq).toEquiv
  let eK : K ≃ (V ⊕ Fin q) := Equiv.sumCongr (Equiv.refl V) eE
  have heK_inl : ∀ x : V, eK (Sum.inl x) = Sum.inl x := fun _ => rfl
  have heK_inr : ∀ e : E, eK (Sum.inr e) = Sum.inr (eE e) := fun _ => rfl
  have heK_symm_inl : ∀ x : V, eK.symm (Sum.inl x) = Sum.inl x := fun _ => rfl
  have heK_symm_inr : ∀ e : Fin q, eK.symm (Sum.inr e) = Sum.inr (eE.symm e) := fun _ => rfl
  let u' : Fin q → V := fun e => u (eE.symm e)
  let v' : Fin q → V := fun e => v (eE.symm e)
  have hlt' : ∀ e : Fin q, u' e < v' e := fun e => (eE.symm e).property
  have hsimp' : ∀ e1 e2 : Fin q, u' e1 = u' e2 → v' e1 = v' e2 → e1 = e2 := by
    intro e1 e2 hu hv
    have heq : eE.symm e1 = eE.symm e2 := Subtype.ext (Prod.ext hu hv)
    exact eE.symm.injective heq
  constructor
  · intro w extra repeated cap hw
    rcases hw with ⟨N, hN, op, hdag, hpar, hfreq1, hcap, hextra, hrep, readBit, merge, out, heval⟩
    let op' : Fin N → (V ⊕ Fin q) ⊕ (Fin N × Fin N) := fun j => (op j).map eK id
    have hop'_inl : ∀ j z', op' j = Sum.inl z' ↔ op j = Sum.inl (eK.symm z') := by
      intro j z'
      dsimp [op']
      cases h : op j with
      | inl z => simp [eK.apply_eq_iff_eq_symm_apply]
      | inr p => simp
    have hop'_inr : ∀ j p, op' j = Sum.inr p ↔ op j = Sum.inr p := by
      intro j p
      dsimp [op']
      cases h : op j <;> simp
    have hfreq_eq : ∀ z' : V ⊕ Fin q,
        (Finset.univ.filter (fun j : Fin N => op' j = Sum.inl z')).card =
        (Finset.univ.filter (fun j : Fin N => op j = Sum.inl (eK.symm z'))).card := by
      intro z'; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hop'_inl j z'
    let D : Finset (Fin q) := Finset.univ.filter (fun e : Fin q =>
      1 < (Finset.univ.filter (fun j : Fin N => op' j = Sum.inl (Sum.inr e))).card)
    have hD_le : D.card ≤ extra := by
      have hcard_eq : D.card = (Finset.univ.filter (fun e : E =>
          1 < (Finset.univ.filter (fun j : Fin N => op j = Sum.inl (Sum.inr e))).card)).card := by
        apply Finset.card_bij (fun e _ => eE.symm e)
        · intro e he
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          rw [hfreq_eq] at he; exact he
        · intro e1 _ e2 _ h; exact eE.symm.injective h
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          refine ⟨eE e, ?_, eE.symm_apply_apply e⟩
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hfreq_eq, heK_symm_inr, Equiv.symm_apply_apply]
          exact he
      rw [hcard_eq]; convert hextra
    have hdag' : ∀ j a b, op' j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b :=
      fun j a b h => hdag j a b ((hop'_inr j (a, b)).mp h)
    have hpar' : ∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op' j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
        (if i.val + 1 = N then 0 else 1) := by
      intro i
      have heq : (Finset.univ.filter (fun j => ∃ a b, op' j = Sum.inr (a, b) ∧ (i = a ∨ i = b))) =
          (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hop'_inr]
      rw [heq]; convert hpar i
    have hfreq1' : ∀ z' : V ⊕ Fin q, 1 ≤ (Finset.univ.filter (fun j => op' j = Sum.inl z')).card := by
      intro z'; rw [hfreq_eq]; convert hfreq1 (eK.symm z')
    have hnotD' : ∀ e : Fin q, e ∉ D → (Finset.univ.filter (fun j => op' j = Sum.inl (Sum.inr e))).card = 1 := by
      intro e he
      have hge := hfreq1' (Sum.inr e)
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at he
      omega
    have hrep' : (Finset.univ.filter (fun i : V => 1 < (Finset.univ.filter (fun j => op' j = Sum.inl (Sum.inl i))).card)).card ≤ repeated := by
      have heq : (Finset.univ.filter (fun i : V => 1 < (Finset.univ.filter (fun j => op' j = Sum.inl (Sum.inl i))).card)) =
          (Finset.univ.filter (fun i : V => 1 < (Finset.univ.filter (fun j => op j = Sum.inl (Sum.inl i))).card)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfreq_eq]; rfl
      rw [heq]; convert hrep
    have heval' : ∀ bits' : V ⊕ Fin q → Bool, ∃ val : Fin N → Fin (2 ^ w),
        (∀ j, val j = (op' j).elim (fun z => readBit j (bits' z))
          (fun p => merge j (val p.1) (val p.2))) ∧
        ∀ j, j.val + 1 = N → (out (val j) = true ↔ ∀ e : Fin q, bits' (Sum.inr e) = true →
          bits' (Sum.inl (u' e)) = false ∧ bits' (Sum.inl (v' e)) = false) := by
      intro bits'
      obtain ⟨val, hval, hout⟩ := heval (fun z => bits' (eK z))
      refine ⟨val, ?_, ?_⟩
      · intro j; rw [hval j]; dsimp [op']; cases op j <;> rfl
      · intro j hj
        rw [hout j hj]
        constructor
        · intro h e hbe
          have := h (eE.symm e) (by rw [heK_inr, Equiv.apply_symm_apply]; exact hbe)
          simpa only [heK_inl, u', v'] using this
        · intro h e hbe
          have := h (eE e) (by rw [heK_inr] at hbe; exact hbe)
          simpa only [heK_inl, u', v', Equiv.symm_apply_apply] using this
    obtain ⟨T, hliveT, _, _, hlamT, hsplitT, hbdT⟩ :=
      PEqualNP.Outside.L_lib_2876_aux.works_to_layout hn0 u' v' w D repeated cap N hN op' hdag' hpar' hfreq1' hnotD' hrep' readBit merge out heval'
    have hRle := PEqualNP.Outside.L_lib_2876_aux.layout_edge_bound hn u' v' hlt' hsimp' D T hliveT hlamT hsplitT hbdT
    have hDR : D.card + Dᶜ.card = q := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have hlin : (3 * (4 * w + repeated) + 2) * n = (12 * w + 3 * repeated + 2) * n := by ring
    omega
  · intro extra
    let L := (2 * (q - extra) + n - 1) / n
    let Small : Finset (Fin q) := Finset.univ.filter (fun e : Fin q => (v' e).val - (u' e).val ≤ L)
    have hSmall_ge : q - extra ≤ Small.card := by
      by_cases hLn : L < n
      · have hbij : Small.card = (Finset.univ.filter (fun p : V × V => p.1.val < p.2.val ∧ p.2.val - p.1.val ≤ L)).card := by
          apply Finset.card_bij (fun e _ => (eE.symm e).val)
          · intro e he
            simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact ⟨(eE.symm e).property, he⟩
          · intro e1 _ e2 _ h; exact eE.symm.injective (Subtype.ext h)
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            refine ⟨eE ⟨p, hp.1⟩, ?_, by simp⟩
            simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [u', v'] using hp.2
        have h2c := PEqualNP.Outside.L_lib_2876_aux.small_pairs_card hn hLn
        rw [← hbij] at h2c
        have hLn_ge : 2 * (q - extra) ≤ L * n := by
          have hLdef : L = (2 * (q - extra) + n - 1) / n := rfl
          have hdm := Nat.div_add_mod (2 * (q - extra) + n - 1) n
          have hmod := Nat.mod_lt (2 * (q - extra) + n - 1) hn0
          rw [← hLdef, Nat.mul_comm n L] at hdm
          omega
        have h2n_ge : n ≤ 2 * n - L - 1 := by omega
        have hmul : L * n ≤ L * (2 * n - L - 1) := Nat.mul_le_mul_left L h2n_ge
        omega
      · have hall : Small = Finset.univ := by
          ext e; simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := (v' e).isLt; omega
        rw [hall, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hSmall_ge
    let D : Finset (Fin q) := Rᶜ
    have hDc : Dᶜ = R := compl_compl R
    have hDcard : D.card ≤ extra := by
      have hsum : D.card + R.card = q := by
        rw [← hDc, Finset.card_add_card_compl, Fintype.card_fin]
      omega
    have hdist : ∀ e ∈ Dᶜ, (v' e).val - (u' e).val ≤ L := by
      intro e he; rw [hDc] at he
      exact (Finset.mem_filter.mp (hRsub he)).2
    have hLpos : Dᶜ.Nonempty → 1 ≤ L := by
      intro hne; rw [hDc] at hne
      have hpos : 0 < q - extra := by rw [← hRcard]; exact Finset.card_pos.mpr hne
      dsimp [L]
      exact Nat.div_pos (by omega) hn0
    obtain ⟨T, hliveT, _, hsubT, _, hsplitT, hbdT⟩ :=
      PEqualNP.Outside.L_lib_2876_aux.caterpillar_layout hn0 u' v' hlt' D hdist hLpos
    obtain ⟨N, hN, op', hdag', hpar', hfreq1', hcap', hnotD', hrep', readBit, merge, out, heval'⟩ :=
      PEqualNP.Outside.L_lib_2876_aux.layout_to_works hn0 u' v' D (L + 1) T hliveT hsubT hsplitT hbdT
    have hw_eq : L + 1 + 2 = 3 + L := by omega
    let op : Fin N → K ⊕ (Fin N × Fin N) := fun j => (op' j).map eK.symm id
    have hop_inl : ∀ j z, op j = Sum.inl z ↔ op' j = Sum.inl (eK z) := by
      intro j z; dsimp [op]
      cases h : op' j with
      | inl z' => simp [eK.symm_apply_eq]
      | inr p => simp
    have hop_inr : ∀ j p, op j = Sum.inr p ↔ op' j = Sum.inr p := by
      intro j p; dsimp [op]
      cases h : op' j <;> simp
    have hfreq_eq : ∀ z : K,
        (Finset.univ.filter (fun j : Fin N => op j = Sum.inl z)).card =
        (Finset.univ.filter (fun j : Fin N => op' j = Sum.inl (eK z))).card := by
      intro z; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hop_inl j z
    let Zcast : Fin (2 ^ (L + 1 + 2)) ≃ Fin (2 ^ (3 + L)) := Fin.castOrderIso (by rw [hw_eq]) |>.toEquiv
    refine ⟨N, hN, op, fun j a b h => hdag' j a b ((hop_inr j (a, b)).mp h), ?_, ?_, ?_, ?_, ?_,
      fun j b => Zcast (readBit j b),
      fun j x y => Zcast (merge j (Zcast.symm x) (Zcast.symm y)),
      fun x => out (Zcast.symm x), ?_⟩
    · intro i
      have heq : (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))) =
          (Finset.univ.filter (fun j => ∃ a b, op' j = Sum.inr (a, b) ∧ (i = a ∨ i = b))) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hop_inr]
      have h1 : (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
          (if i.val + 1 = N then 0 else 1) := by rw [heq]; exact hpar' i
      convert h1
    · intro z
      have h1 : 1 ≤ (Finset.univ.filter (fun j => op j = Sum.inl z)).card := by
        rw [hfreq_eq]; exact hfreq1' (eK z)
      convert h1
    · intro e
      have h1 : (Finset.univ.filter (fun j => op j = Sum.inl (Sum.inr e))).card ≤ 2 := by
        rw [hfreq_eq]; exact hcap' (eE e)
      convert h1
    · have hsubD : (Finset.univ.filter (fun e : E =>
          1 < (Finset.univ.filter (fun j : Fin N => op j = Sum.inl (Sum.inr e))).card)).card ≤ D.card := by
        have hsub : (Finset.univ.filter (fun e : E =>
            1 < (Finset.univ.filter (fun j : Fin N => op j = Sum.inl (Sum.inr e))).card)).image eE ⊆ D := by
          intro e' he'
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          rw [hfreq_eq, heK_inr] at he
          by_contra hnotD
          have h1 := hnotD' (eE e) hnotD
          omega
        rw [← Finset.card_image_of_injective _ eE.injective]
        exact Finset.card_le_card hsub
      have hfin : (Finset.univ.filter (fun e : E =>
          1 < (Finset.univ.filter (fun j : Fin N => op j = Sum.inl (Sum.inr e))).card)).card ≤ extra :=
        le_trans hsubD hDcard
      convert hfin
    · have h0 : (Finset.univ.filter (fun i : V =>
          1 < (Finset.univ.filter (fun j : Fin N => op j = Sum.inl (Sum.inl i))).card)).card ≤ 0 := by
        have heq : (Finset.univ.filter (fun i : V =>
            1 < (Finset.univ.filter (fun j : Fin N => op j = Sum.inl (Sum.inl i))).card)) =
            (Finset.univ.filter (fun i : V =>
            1 < (Finset.univ.filter (fun j : Fin N => op' j = Sum.inl (Sum.inl i))).card)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfreq_eq]; rfl
        rw [heq]; exact hrep'
      convert h0
    · intro bits
      obtain ⟨val, hval, hout⟩ := heval' (fun z' => bits (eK.symm z'))
      refine ⟨fun j => Zcast (val j), ?_, ?_⟩
      · intro j
        dsimp only
        rw [hval j]
        dsimp [op]
        cases hop' : op' j with
        | inl z' => simp
        | inr p => simp
      · intro j hj
        dsimp only
        simp only [Equiv.symm_apply_apply]
        rw [hout j hj]
        constructor
        · intro h e hbe
          have := h (eE e) (by rw [heK_symm_inr, Equiv.symm_apply_apply]; exact hbe)
          simpa only [heK_symm_inl, u', v', Equiv.symm_apply_apply] using this
        · intro h e hbe
          rw [heK_symm_inr] at hbe
          have := h (eE.symm e) hbe
          simpa only [heK_symm_inl, u', v'] using this
