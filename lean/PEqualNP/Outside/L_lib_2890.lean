import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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

namespace PEqualNP.Outside.L_lib_2890_aux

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
lemma bd_sdiff_sub {K : Type*} {N : ℕ} (op : Fin N → K ⊕ (Fin N × Fin N)) (A B : Finset (Fin N)) :
    Finset.univ.filter (fun i : Fin N => ∃ p a b, op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) ∧ (i ∈ A \ B ↔ p ∉ A \ B)) ⊆
    Finset.univ.filter (fun i : Fin N => ∃ p a b, op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) ∧ (i ∈ A ↔ p ∉ A)) ∪
    Finset.univ.filter (fun i : Fin N => ∃ p a b, op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) ∧ (i ∈ B ↔ p ∉ B)) := by
  intro i hi
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hi ⊢
  obtain ⟨p, a, b, hop, hab, hiff⟩ := hi
  by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> by_cases hpA : p ∈ A <;> by_cases hpB : p ∈ B
  all_goals first
    | (left; exact ⟨p, a, b, hop, hab, by tauto⟩)
    | (right; exact ⟨p, a, b, hop, hab, by tauto⟩)
    | (exfalso; tauto)

open Classical in
lemma works_to_cover {n q : ℕ} (hn : 0 < n) (u v : Fin q → Fin n)
    (w T cap : ℕ) (D : Finset (Fin q))
    (N : ℕ) (hN : 0 < N)
    (op : Fin N → (Fin n ⊕ Fin q) ⊕ (Fin N × Fin N))
    (hdag : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b)
    (hpar : ∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
      (if i.val + 1 = N then 0 else 1))
    (hfreq1 : ∀ z : Fin n ⊕ Fin q, 1 ≤ (Finset.univ.filter (fun j => op j = Sum.inl z)).card)
    (hsumV : (∑ x : Fin n, (Finset.univ.filter (fun j => op j = Sum.inl (Sum.inl x))).card) ≤ T)
    (hnotD : ∀ e : Fin q, e ∉ D → (Finset.univ.filter (fun j => op j = Sum.inl (Sum.inr e))).card = 1)
    (readBit : Fin N → Bool → Fin (2 ^ w))
    (merge : Fin N → Fin (2 ^ w) → Fin (2 ^ w) → Fin (2 ^ w))
    (out : Fin (2 ^ w) → Bool)
    (heval : ∀ bits : Fin n ⊕ Fin q → Bool, ∃ val : Fin N → Fin (2 ^ w),
      (∀ j, val j = (op j).elim (fun z => readBit j (bits z))
        (fun p => merge j (val p.1) (val p.2))) ∧
      ∀ j, j.val + 1 = N → (out (val j) = true ↔ ∀ e : Fin q, bits (Sum.inr e) = true →
        bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)) :
    ∃ bags : Finset (Finset (Fin n)),
      (∀ B ∈ bags, B.card ≤ 8 * (w + 1)) ∧ (∑ B ∈ bags, B.card) ≤ 112 * T ∧
      (∀ x : Fin n, ∃ B ∈ bags, x ∈ B) ∧
      ∀ e ∉ D, ∃ B ∈ bags, u e ∈ B ∧ v e ∈ B := by
  let V := Fin n
  let E := Fin q
  let K := V ⊕ E
  let s : ℕ := w + 1
  have hs_pos : 1 ≤ s := by dsimp [s]; omega
  have hn_le_T : n ≤ T := by
    have h1 : n ≤ ∑ x : V, (Finset.univ.filter (fun j : Fin N => op j = Sum.inl (Sum.inl x))).card := by
      have hge : (∑ _x : V, (1 : ℕ)) ≤ ∑ x : V, (Finset.univ.filter (fun j : Fin N => op j = Sum.inl (Sum.inl x))).card :=
        Finset.sum_le_sum (fun x _ => hfreq1 (Sum.inl x))
      have hc : (∑ _x : V, (1 : ℕ)) = n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
      omega
    exact le_trans h1 hsumV
  by_cases hTs : T < s
  · refine ⟨{Finset.univ}, ?_, ?_, ?_, ?_⟩
    · intro B hB; rw [Finset.mem_singleton.mp hB, Finset.card_univ, Fintype.card_fin]; dsimp [s] at hTs; omega
    · rw [Finset.sum_singleton, Finset.card_univ, Fintype.card_fin]; omega
    · intro x; exact ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ x⟩
    · intro e _; exact ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ _, Finset.mem_univ _⟩
  · have hs_le_T : s ≤ T := by omega
    have hdag2 : ∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val :=
      fun j a b h => ⟨(hdag j a b h).1, (hdag j a b h).2.1⟩
    obtain ⟨hbd_le, _, hdisj, hroot⟩ := tree_props hN op hdag (by intro i; convert hpar i)
    let sub := subAt op hdag2
    let bd : Finset (Fin N) → Finset (Fin N) := fun A =>
      Finset.univ.filter (fun i : Fin N => ∃ p a b, op p = Sum.inr (a, b) ∧ (i = a ∨ i = b) ∧ (i ∈ A ↔ p ∉ A))
    have hbd_sub : ∀ j : Fin N, (bd (sub j)).card ≤ 1 := by
      intro j
      dsimp only [bd]
      convert hbd_le j using 2
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    have hbd_sdiff : ∀ A B : Finset (Fin N), (bd (A \ B)).card ≤ (bd A).card + (bd B).card := by
      intro A B
      dsimp only [bd]
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro i hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hi ⊢
      obtain ⟨p, a, b, hop, hab, hiff⟩ := hi
      by_cases hiA : i ∈ A
      · by_cases hpA : p ∈ A
        · refine Or.inr ⟨p, a, b, hop, hab, ?_⟩
          exact ⟨fun hiB hpB => (hiff.mpr (fun h => h.2 hpB)).2 hiB,
                 fun hpB => Classical.byContradiction fun hiB => (hiff.mp ⟨hiA, hiB⟩) ⟨hpA, hpB⟩⟩
        · exact Or.inl ⟨p, a, b, hop, hab, ⟨fun _ => hpA, fun _ => hiA⟩⟩
      · by_cases hpA : p ∈ A
        · exact Or.inl ⟨p, a, b, hop, hab, ⟨fun h => (hiA h).elim, fun h => (h hpA).elim⟩⟩
        · exfalso; exact hiA (hiff.mpr (fun h => hpA h.1)).1
    let marks : Finset (Fin N) → ℕ := fun A =>
      (A.filter (fun i => ∃ x : V, op i = Sum.inl (Sum.inl x))).card
    have hmarks_union_disj : ∀ A B : Finset (Fin N), Disjoint A B →
        marks (A ∪ B) = marks A + marks B := by
      intro A B hd
      dsimp [marks]
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
    have hmarks_insert_inr : ∀ (j : Fin N) (a b : Fin N) (A : Finset (Fin N)),
        op j = Sum.inr (a, b) → j ∉ A → marks (insert j A) = marks A := by
      intro j a b A hop hjA
      dsimp [marks]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hiA, x, hx⟩
        · rw [hop] at hx; cases hx
        · exact ⟨hiA, x, hx⟩
      · rintro ⟨hiA, x, hx⟩; exact ⟨Or.inr hiA, x, hx⟩
    have hmarks_sdiff_le : ∀ A B : Finset (Fin N), marks (A \ B) ≤ marks A := by
      intro A B
      exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
    let topOf : Fin N → Option (Fin N) → Finset (Fin N) := fun j h =>
      match h with
      | none => sub j
      | some d => sub j \ sub d
    have htop_sub : ∀ j h, topOf j h ⊆ sub j := by
      intro j h; cases h with
      | none => exact Finset.Subset.rfl
      | some d => exact Finset.sdiff_subset
    have htop_bd : ∀ j h, (bd (topOf j h)).card ≤ 2 := by
      intro j h; cases h with
      | none => exact le_trans (hbd_sub j) (by omega)
      | some d =>
        dsimp only [topOf]
        have h1 := hbd_sdiff (sub j) (sub d)
        have h2 := hbd_sub j
        have h3 := hbd_sub d
        omega
    have hdecomp : ∀ m : ℕ, ∀ j : Fin N, j.val = m →
        ∃ (Closed : List (Finset (Fin N))) (hole : Option (Fin N)),
          (∀ d, hole = some d → d ∈ sub j) ∧
          (∀ P ∈ Closed, marks P ≤ 2 * s ∧ (bd P).card ≤ 3) ∧
          marks (topOf j hole) ≤ s ∧
          (∀ k ∈ sub j, k ∈ topOf j hole ∨ ∃ P ∈ Closed, k ∈ P) ∧
          (Closed.length + (if hole.isSome then 1 else 0)) * s ≤ 2 * (marks (sub j) - marks (topOf j hole)) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro j hjm
        cases hop : op j with
        | inl z =>
          have hsub1 : sub j = {j} := subAt_inl op hdag2 j z hop
          refine ⟨[], none, (fun _ h => by cases h), (fun _ h => by cases h), ?_, ?_, ?_⟩
          · dsimp [topOf, marks]; rw [hsub1]
            have hle1 : ({j} : Finset (Fin N)).filter (fun i => ∃ x : V, op i = Sum.inl (Sum.inl x)) ⊆ {j} :=
              Finset.filter_subset _ _
            have := Finset.card_le_card hle1; simp at this; omega
          · intro k hk; exact Or.inl hk
          · dsimp [topOf]; simp
        | inr pr =>
          rcases pr with ⟨a, b⟩
          have hlt := hdag j a b hop
          obtain ⟨Ca, ha, ha_in, ha_cl, ha_top, ha_cov, ha_pot⟩ := ih a.val (by omega) a rfl
          obtain ⟨Cb, hb, hb_in, hb_cl, hb_top, hb_cov, hb_pot⟩ := ih b.val (by omega) b rfl
          have hsub_eq : sub j = insert j (sub a ∪ sub b) := subAt_inr op hdag2 j a b hop
          have hab_disj : Disjoint (sub a) (sub b) := hdisj j a b hop
          have hja : j ∉ sub a := fun h => by have := subAt_le op hdag2 a.val a rfl j h; omega
          have hjb : j ∉ sub b := fun h => by have := subAt_le op hdag2 b.val b rfl j h; omega
          have hmarks_j : marks (sub j) = marks (sub a) + marks (sub b) := by
            rw [hsub_eq, hmarks_insert_inr j a b (sub a ∪ sub b) hop (by simp [hja, hjb]),
              hmarks_union_disj _ _ hab_disj]
          let Ta := topOf a ha
          let Tb := topOf b hb
          have hTa_sub : Ta ⊆ sub a := htop_sub a ha
          have hTb_sub : Tb ⊆ sub b := htop_sub b hb
          have hTab_disj : Disjoint Ta Tb := Disjoint.mono hTa_sub hTb_sub hab_disj
          let Comb : Finset (Fin N) := insert j (Ta ∪ Tb)
          have hmarks_Comb : marks Comb = marks Ta + marks Tb := by
            have hj_not : j ∉ Ta ∪ Tb := by
              intro h; rcases Finset.mem_union.mp h with h1 | h2
              · exact hja (hTa_sub h1)
              · exact hjb (hTb_sub h2)
            rw [hmarks_insert_inr j a b (Ta ∪ Tb) hop hj_not, hmarks_union_disj _ _ hTab_disj]
          have hComb_cov : ∀ k ∈ sub j, k ∈ Comb ∨ ∃ P ∈ Ca ++ Cb, k ∈ P := by
            intro k hk
            rw [hsub_eq, Finset.mem_insert, Finset.mem_union] at hk
            rcases hk with rfl | hka | hkb
            · exact Or.inl (Finset.mem_insert_self _ _)
            · rcases ha_cov k hka with h1 | ⟨P, hP, hkP⟩
              · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left Tb h1))
              · exact Or.inr ⟨P, List.mem_append_left Cb hP, hkP⟩
            · rcases hb_cov k hkb with h1 | ⟨P, hP, hkP⟩
              · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right Ta h1))
              · exact Or.inr ⟨P, List.mem_append_right Ca hP, hkP⟩
          have hComb_bd : (bd Comb).card ≤ 3 := by
            cases ha with
            | none =>
              cases hb with
              | none =>
                have heq : Comb = sub j := by dsimp [Comb, Ta, Tb, topOf]; exact hsub_eq.symm
                rw [heq]; exact le_trans (hbd_sub j) (by omega)
              | some db =>
                have hdb_sub : sub db ⊆ sub b := subAt_trans op hdag2 db.val db rfl b (hb_in db rfl)
                have heq : Comb = sub j \ sub db := by
                  ext k; simp only [Comb, Ta, Tb, topOf, hsub_eq, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
                  constructor
                  · rintro (rfl | hka | ⟨hkb, hkdb⟩)
                    · exact ⟨Or.inl rfl, fun h => hjb (hdb_sub h)⟩
                    · exact ⟨Or.inr (Or.inl hka), fun h => Finset.disjoint_left.mp hab_disj hka (hdb_sub h)⟩
                    · exact ⟨Or.inr (Or.inr hkb), hkdb⟩
                  · rintro ⟨rfl | hka | hkb, hkdb⟩
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl hka)
                    · exact Or.inr (Or.inr ⟨hkb, hkdb⟩)
                rw [heq]
                have h1 := hbd_sdiff (sub j) (sub db)
                have h2 := hbd_sub j; have h3 := hbd_sub db; omega
            | some da =>
              have hda_sub : sub da ⊆ sub a := subAt_trans op hdag2 da.val da rfl a (ha_in da rfl)
              cases hb with
              | none =>
                have heq : Comb = sub j \ sub da := by
                  ext k; simp only [Comb, Ta, Tb, topOf, hsub_eq, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
                  constructor
                  · rintro (rfl | ⟨hka, hkda⟩ | hkb)
                    · exact ⟨Or.inl rfl, fun h => hja (hda_sub h)⟩
                    · exact ⟨Or.inr (Or.inl hka), hkda⟩
                    · exact ⟨Or.inr (Or.inr hkb), fun h => Finset.disjoint_right.mp hab_disj hkb (hda_sub h)⟩
                  · rintro ⟨rfl | hka | hkb, hkda⟩
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl ⟨hka, hkda⟩)
                    · exact Or.inr (Or.inr hkb)
                rw [heq]
                have h1 := hbd_sdiff (sub j) (sub da)
                have h2 := hbd_sub j; have h3 := hbd_sub da; omega
              | some db =>
                have hdb_sub : sub db ⊆ sub b := subAt_trans op hdag2 db.val db rfl b (hb_in db rfl)
                have heq : Comb = (sub j \ sub da) \ sub db := by
                  ext k; simp only [Comb, Ta, Tb, topOf, hsub_eq, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
                  constructor
                  · rintro (rfl | ⟨hka, hkda⟩ | ⟨hkb, hkdb⟩)
                    · exact ⟨⟨Or.inl rfl, fun h => hja (hda_sub h)⟩, fun h => hjb (hdb_sub h)⟩
                    · exact ⟨⟨Or.inr (Or.inl hka), hkda⟩, fun h => Finset.disjoint_left.mp hab_disj hka (hdb_sub h)⟩
                    · exact ⟨⟨Or.inr (Or.inr hkb), fun h => Finset.disjoint_right.mp hab_disj hkb (hda_sub h)⟩, hkdb⟩
                  · rintro ⟨⟨rfl | hka | hkb, hkda⟩, hkdb⟩
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl ⟨hka, hkda⟩)
                    · exact Or.inr (Or.inr ⟨hkb, hkdb⟩)
                rw [heq]
                have h1 := hbd_sdiff (sub j \ sub da) (sub db)
                have h2 := hbd_sdiff (sub j) (sub da)
                have h3 := hbd_sub j; have h4 := hbd_sub da; have h5 := hbd_sub db; omega
          have hTa_le : marks Ta ≤ marks (sub a) := Finset.card_le_card (Finset.filter_subset_filter _ hTa_sub)
          have hTb_le : marks Tb ≤ marks (sub b) := Finset.card_le_card (Finset.filter_subset_filter _ hTb_sub)
          have hclose_comb : marks Comb ≤ 2 * s →
              ((Ca.length + Cb.length + 2) * s ≤ 2 * marks (sub j)) →
              ∃ (Closed : List (Finset (Fin N))) (hole : Option (Fin N)),
                (∀ d, hole = some d → d ∈ sub j) ∧
                (∀ P ∈ Closed, marks P ≤ 2 * s ∧ (bd P).card ≤ 3) ∧
                marks (topOf j hole) ≤ s ∧
                (∀ k ∈ sub j, k ∈ topOf j hole ∨ ∃ P ∈ Closed, k ∈ P) ∧
                (Closed.length + (if hole.isSome then 1 else 0)) * s ≤ 2 * (marks (sub j) - marks (topOf j hole)) := by
            intro hmC hpotC
            refine ⟨Comb :: (Ca ++ Cb), some j, ?_, ?_, ?_, ?_, ?_⟩
            · intro d hd; cases hd; exact subAt_self op hdag2 j
            · intro P hP
              rcases List.mem_cons.mp hP with rfl | hPab
              · exact ⟨hmC, hComb_bd⟩
              · rcases List.mem_append.mp hPab with hPa | hPb
                · exact ha_cl P hPa
                · exact hb_cl P hPb
            · dsimp [topOf]; rw [Finset.sdiff_self]; simp [marks]
            · intro k hk
              rcases hComb_cov k hk with h1 | ⟨P, hP, hkP⟩
              · exact Or.inr ⟨Comb, List.mem_cons_self, h1⟩
              · exact Or.inr ⟨P, List.mem_cons_of_mem Comb hP, hkP⟩
            · dsimp [topOf]; rw [Finset.sdiff_self]
              have hm0 : marks ∅ = 0 := by simp [marks]
              rw [hm0, Nat.sub_zero]
              simp only [List.length_cons, List.length_append, Option.isSome_some, ↓reduceIte]
              have : Ca.length + Cb.length + 1 + 1 = Ca.length + Cb.length + 2 := by omega
              rw [this]; exact hpotC
          by_cases hm_gt : s < marks Ta + marks Tb
          · apply hclose_comb (by rw [hmarks_Comb]; dsimp only [Ta, Tb]; omega)
            have hsum_pot : (Ca.length + Cb.length) * s ≤ 2 * (marks (sub a) - marks Ta) + 2 * (marks (sub b) - marks Tb) := by
              have h1 : Ca.length * s ≤ (Ca.length + if ha.isSome then 1 else 0) * s :=
                Nat.mul_le_mul_right s (by omega)
              have h2 : Cb.length * s ≤ (Cb.length + if hb.isSome then 1 else 0) * s :=
                Nat.mul_le_mul_right s (by omega)
              have : (Ca.length + Cb.length) * s = Ca.length * s + Cb.length * s := Nat.add_mul _ _ _
              dsimp only [Ta, Tb] at ha_pot hb_pot ⊢
              omega
            have hadd : (Ca.length + Cb.length + 2) * s = (Ca.length + Cb.length) * s + 2 * s := Nat.add_mul _ _ _
            omega
          · have hm_le : marks Ta + marks Tb ≤ s := by omega
            cases ha with
            | none =>
              cases hb with
              | none =>
                refine ⟨Ca ++ Cb, none, (fun _ h => by cases h), ?_, ?_, ?_, ?_⟩
                · intro P hP; rcases List.mem_append.mp hP with h | h
                  · exact ha_cl P h
                  · exact hb_cl P h
                · dsimp [topOf]; rw [hmarks_j]
                  dsimp [Ta, Tb, topOf] at hm_le; exact hm_le
                · intro k hk
                  have heq : Comb = sub j := by dsimp [Comb, Ta, Tb, topOf]; exact hsub_eq.symm
                  rw [heq] at hComb_cov; exact hComb_cov k hk
                · dsimp [topOf]
                  simp only [List.length_append, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] at ha_pot hb_pot ⊢
                  rw [Nat.add_mul, hmarks_j]
                  dsimp [Ta, Tb, topOf] at ha_pot hb_pot hTa_le hTb_le
                  omega
              | some db =>
                have hdb_sub : sub db ⊆ sub b := subAt_trans op hdag2 db.val db rfl b (hb_in db rfl)
                have hComb_eq : Comb = sub j \ sub db := by
                  ext k; simp only [Comb, Ta, Tb, topOf, hsub_eq, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
                  constructor
                  · rintro (rfl | hka | ⟨hkb, hkdb⟩)
                    · exact ⟨Or.inl rfl, fun h => hjb (hdb_sub h)⟩
                    · exact ⟨Or.inr (Or.inl hka), fun h => Finset.disjoint_left.mp hab_disj hka (hdb_sub h)⟩
                    · exact ⟨Or.inr (Or.inr hkb), hkdb⟩
                  · rintro ⟨rfl | hka | hkb, hkdb⟩
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl hka)
                    · exact Or.inr (Or.inr ⟨hkb, hkdb⟩)
                refine ⟨Ca ++ Cb, some db, ?_, ?_, ?_, ?_, ?_⟩
                · intro d hd; cases hd; rw [hsub_eq]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hb_in db rfl))
                · intro P hP; rcases List.mem_append.mp hP with h | h
                  · exact ha_cl P h
                  · exact hb_cl P h
                · dsimp [topOf]; rw [← hComb_eq, hmarks_Comb]; exact hm_le
                · intro k hk; dsimp [topOf]; rw [← hComb_eq]; exact hComb_cov k hk
                · dsimp [topOf]; rw [← hComb_eq, hmarks_Comb, hmarks_j]
                  simp only [List.length_append, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, add_zero] at ha_pot hb_pot ⊢
                  have hmul1 : (Ca.length + Cb.length + 1) * s = Ca.length * s + (Cb.length + 1) * s := by ring
                  rw [hmul1]
                  dsimp [Ta, Tb, topOf] at ha_pot hb_pot hTa_le hTb_le ⊢
                  omega
            | some da =>
              have hda_sub : sub da ⊆ sub a := subAt_trans op hdag2 da.val da rfl a (ha_in da rfl)
              cases hb with
              | none =>
                have hComb_eq : Comb = sub j \ sub da := by
                  ext k; simp only [Comb, Ta, Tb, topOf, hsub_eq, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff]
                  constructor
                  · rintro (rfl | ⟨hka, hkda⟩ | hkb)
                    · exact ⟨Or.inl rfl, fun h => hja (hda_sub h)⟩
                    · exact ⟨Or.inr (Or.inl hka), hkda⟩
                    · exact ⟨Or.inr (Or.inr hkb), fun h => Finset.disjoint_right.mp hab_disj hkb (hda_sub h)⟩
                  · rintro ⟨rfl | hka | hkb, hkda⟩
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl ⟨hka, hkda⟩)
                    · exact Or.inr (Or.inr hkb)
                refine ⟨Ca ++ Cb, some da, ?_, ?_, ?_, ?_, ?_⟩
                · intro d hd; cases hd; rw [hsub_eq]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ha_in da rfl))
                · intro P hP; rcases List.mem_append.mp hP with h | h
                  · exact ha_cl P h
                  · exact hb_cl P h
                · dsimp [topOf]; rw [← hComb_eq, hmarks_Comb]; exact hm_le
                · intro k hk; dsimp [topOf]; rw [← hComb_eq]; exact hComb_cov k hk
                · dsimp [topOf]; rw [← hComb_eq, hmarks_Comb, hmarks_j]
                  simp only [List.length_append, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, add_zero] at ha_pot hb_pot ⊢
                  have hmul1 : (Ca.length + Cb.length + 1) * s = (Ca.length + 1) * s + Cb.length * s := by ring
                  rw [hmul1]
                  dsimp [Ta, Tb, topOf] at ha_pot hb_pot hTa_le hTb_le ⊢
                  omega
              | some db =>
                apply hclose_comb (by omega)
                simp only [Option.isSome_some, ↓reduceIte] at ha_pot hb_pot
                have hmul1 : (Ca.length + Cb.length + 2) * s = (Ca.length + 1) * s + (Cb.length + 1) * s := by ring
                rw [hmul1, hmarks_j]
                dsimp [Ta, Tb, topOf] at ha_pot hb_pot hTa_le hTb_le
                omega
    let last : Fin N := ⟨N - 1, by omega⟩
    obtain ⟨Closed, hole, _, hCl_spec, hTop_m, hCov, hPot⟩ := hdecomp last.val last rfl
    let Ps : List (Finset (Fin N)) := topOf last hole :: Closed
    have hPs_spec : ∀ P ∈ Ps, marks P ≤ 2 * s ∧ (bd P).card ≤ 3 := by
      intro P hP
      rcases List.mem_cons.mp hP with rfl | hPc
      · exact ⟨by omega, le_trans (htop_bd last hole) (by omega)⟩
      · exact hCl_spec P hPc
    have hPs_cov : ∀ k : Fin N, ∃ P ∈ Ps, k ∈ P := by
      intro k
      have hk : k ∈ sub last := by rw [show sub last = Finset.univ from hroot]; exact Finset.mem_univ k
      rcases hCov k hk with h1 | ⟨P, hP, hkP⟩
      · exact ⟨topOf last hole, List.mem_cons_self, h1⟩
      · exact ⟨P, List.mem_cons_of_mem _ hP, hkP⟩
    have hmarks_univ : marks (sub last) ≤ T := by
      rw [show sub last = Finset.univ from hroot]
      dsimp [marks]
      have hbi : Finset.univ.filter (fun i : Fin N => ∃ x : V, op i = Sum.inl (Sum.inl x)) =
          (Finset.univ : Finset V).biUnion (fun x => Finset.univ.filter (fun i : Fin N => op i = Sum.inl (Sum.inl x))) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      rw [hbi, Finset.card_biUnion]
      · exact hsumV
      · intro x _ y _ hxy
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hxy (Sum.inl.inj (Sum.inl.inj (h1.2.symm.trans h2.2)))
    have hPs_len : Ps.length * s ≤ 3 * T := by
      have h1 : Closed.length * s ≤ (Closed.length + if hole.isSome then 1 else 0) * s :=
        Nat.mul_le_mul_right s (by omega)
      have h2 : Closed.length * s ≤ 2 * T := by omega
      have hlen : Ps.length = Closed.length + 1 := rfl
      rw [hlen, Nat.add_mul, one_mul]
      omega
    let locV : Finset (Fin N) → Finset V := fun P =>
      Finset.univ.filter (fun x : V => ∃ i ∈ P, op i = Sum.inl (Sum.inl x))
    let extV : Finset (Fin N) → Finset V := fun P =>
      Finset.univ.filter (fun x : V => (∀ i, op i = Sum.inl (Sum.inl x) → i ∉ P) ∧
        ∃ e : E, (∀ i, op i = Sum.inl (Sum.inr e) → i ∈ P) ∧ (x = u e ∨ x = v e))
    let bagOf : Finset (Fin N) → Finset V := fun P => locV P ∪ extV P
    have hlocV_le : ∀ P : Finset (Fin N), (locV P).card ≤ marks P := by
      intro P
      let f : V → Fin N := fun x =>
        if h : ∃ i ∈ P, op i = Sum.inl (Sum.inl x) then h.choose else ⟨0, hN⟩
      apply Finset.card_le_card_of_injOn f
      · intro x hx
        simp only [Finset.mem_coe, locV, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        dsimp [f]; rw [dif_pos hx]
        exact ⟨hx.choose_spec.1, x, hx.choose_spec.2⟩
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_coe, locV, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        dsimp [f] at heq; rw [dif_pos hx1, dif_pos hx2] at heq
        have h1 := hx1.choose_spec.2
        rw [heq, hx2.choose_spec.2] at h1
        exact Sum.inl.inj (Sum.inl.inj h1.symm)
    have hbag_le : ∀ P ∈ Ps, (bagOf P).card ≤ 8 * (w + 1) := by
      intro P hP
      have ⟨hmP, hbdP⟩ := hPs_spec P hP
      have hrb := region_bound hN u v op hdag2 readBit merge out heval P
      have hext : (extV P).card ≤ 6 * w := by
        dsimp only at hrb
        have hbd_eq : (Finset.univ.filter (fun i : Fin N => ∃ j a b,
            op j = Sum.inr (a, b) ∧ (i = a ∨ i = b) ∧ (i ∈ P ↔ j ∉ P))).card = (bd P).card := by congr
        rw [hbd_eq] at hrb
        have : 2 * w * (bd P).card ≤ 6 * w := by nlinarith
        exact le_trans hrb this
      have hloc := le_trans (hlocV_le P) hmP
      have hu := Finset.card_union_le (locV P) (extV P)
      dsimp [bagOf, s] at hu hloc ⊢
      omega
    let bags : Finset (Finset V) := (Ps.map bagOf).toFinset
    refine ⟨bags, ?_, ?_, ?_, ?_⟩
    · intro B hB
      rw [List.mem_toFinset, List.mem_map] at hB
      obtain ⟨P, hP, rfl⟩ := hB
      exact hbag_le P hP
    · have hsum_le : (∑ B ∈ bags, B.card) ≤ ∑ _B ∈ bags, (8 * s) :=
        Finset.sum_le_sum (fun B hB => by
          rw [List.mem_toFinset, List.mem_map] at hB
          obtain ⟨P, hP, rfl⟩ := hB
          exact hbag_le P hP)
      have hconst : (∑ _B ∈ bags, (8 * s)) = bags.card * (8 * s) := by
        rw [Finset.sum_const]; rfl
      have hbags_len : bags.card ≤ Ps.length := by
        dsimp [bags]
        calc (Ps.map bagOf).toFinset.card ≤ (Ps.map bagOf).length := List.toFinset_card_le _
          _ = Ps.length := List.length_map _
      have hmul : bags.card * (8 * s) ≤ Ps.length * (8 * s) :=
        Nat.mul_le_mul_right _ hbags_len
      have h8 : Ps.length * (8 * s) = 8 * (Ps.length * s) := by ring
      exact le_trans hsum_le (by omega)
    · intro x
      have hx1 : 0 < (Finset.univ.filter (fun j : Fin N => op j = Sum.inl (Sum.inl x))).card := by
        have := hfreq1 (Sum.inl x); omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hx1
      have hop_j : op j = Sum.inl (Sum.inl x) := (Finset.mem_filter.mp hj).2
      obtain ⟨P, hP, hjP⟩ := hPs_cov j
      refine ⟨bagOf P, List.mem_toFinset.mpr (List.mem_map.mpr ⟨P, hP, rfl⟩), ?_⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, j, hjP, hop_j⟩)
    · intro e he_notD
      have he1 := hnotD e he_notD
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun j : Fin N => op j = Sum.inl (Sum.inr e))).card by omega)
      have hop_j : op j = Sum.inl (Sum.inr e) := (Finset.mem_filter.mp hj).2
      have hunq : ∀ i : Fin N, op i = Sum.inl (Sum.inr e) → i = j := by
        intro i hi
        have hle1 : (Finset.univ.filter (fun k : Fin N => op k = Sum.inl (Sum.inr e))).card ≤ 1 := by omega
        exact Finset.card_le_one.mp hle1
          i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
          j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hop_j⟩)
      obtain ⟨P, hP, hjP⟩ := hPs_cov j
      refine ⟨bagOf P, List.mem_toFinset.mpr (List.mem_map.mpr ⟨P, hP, rfl⟩), ?_, ?_⟩
      · by_cases hloc : ∃ i ∈ P, op i = Sum.inl (Sum.inl (u e))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloc⟩)
        · push Not at hloc
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, e, ?_, Or.inl rfl⟩)
          · intro i hi hiP; exact hloc i hiP hi
          · intro i hi; rw [hunq i hi]; exact hjP
      · by_cases hloc : ∃ i ∈ P, op i = Sum.inl (Sum.inl (v e))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloc⟩)
        · push Not at hloc
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, e, ?_, Or.inr rfl⟩)
          · intro i hi hiP; exact hloc i hiP hi
          · intro i hi; rw [hunq i hi]; exact hjP

open Classical in
lemma cover_to_works {n q : ℕ} (hn : 0 < n) (u v : Fin q → Fin n)
    (h T : ℕ) (D : Finset (Fin q))
    (bags : Finset (Finset (Fin n)))
    (hcard : ∀ B ∈ bags, B.card ≤ h)
    (hsum : (∑ B ∈ bags, B.card) ≤ T)
    (hcovV : ∀ x : Fin n, ∃ B ∈ bags, x ∈ B)
    (hcovE : ∀ e ∉ D, ∃ B ∈ bags, u e ∈ B ∧ v e ∈ B) :
    let Z := Fin (2 ^ (h + 2))
    ∃ N : ℕ, 0 < N ∧ ∃ op : Fin N → (Fin n ⊕ Fin q) ⊕ (Fin N × Fin N),
      (∀ j a b, op j = Sum.inr (a, b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) ∧
      (∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a, b) ∧ (i = a ∨ i = b))).card =
        (if i.val + 1 = N then 0 else 1)) ∧
      (∀ z : Fin n ⊕ Fin q, 1 ≤ (Finset.univ.filter (fun j => op j = Sum.inl z)).card) ∧
      (∑ x : Fin n, (Finset.univ.filter (fun j => op j = Sum.inl (Sum.inl x))).card) ≤ T ∧
      (∀ e : Fin q, (Finset.univ.filter (fun j => op j = Sum.inl (Sum.inr e))).card ≤ 2) ∧
      (∀ e ∉ D, (Finset.univ.filter (fun j => op j = Sum.inl (Sum.inr e))).card = 1) ∧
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
  have hZ4 : 4 ≤ 2 ^ (h + 2) := four_le_pow_add_two h
  haveI : Inhabited Z := ⟨⟨0, by omega⟩⟩
  let bags' : Finset (Finset V) := bags.filter Finset.Nonempty
  have hbags'_sub : bags' ⊆ bags := Finset.filter_subset _ _
  have hcovV' : ∀ x : V, ∃ B ∈ bags', x ∈ B := by
    intro x; obtain ⟨B, hB, hxB⟩ := hcovV x
    exact ⟨B, Finset.mem_filter.mpr ⟨hB, ⟨x, hxB⟩⟩, hxB⟩
  have hcovE' : ∀ e ∉ D, ∃ B ∈ bags', u e ∈ B ∧ v e ∈ B := by
    intro e he; obtain ⟨B, hB, huB, hvB⟩ := hcovE e he
    exact ⟨B, Finset.mem_filter.mpr ⟨hB, ⟨u e, huB⟩⟩, huB, hvB⟩
  have hbags'_ne : bags'.Nonempty := by
    obtain ⟨B, hB, _⟩ := hcovV' ⟨0, hn⟩; exact ⟨B, hB⟩
  let ownerV : V → Finset V := fun x => (hcovV' x).choose
  have hownerV_mem : ∀ x : V, ownerV x ∈ bags' := fun x => (hcovV' x).choose_spec.1
  have hownerV_in : ∀ x : V, x ∈ ownerV x := fun x => (hcovV' x).choose_spec.2
  let ownerE : (e : E) → e ∉ D → Finset V := fun e he => (hcovE' e he).choose
  have hownerE_mem : ∀ e (he : e ∉ D), ownerE e he ∈ bags' := fun e he => (hcovE' e he).choose_spec.1
  have hownerE_in : ∀ e (he : e ∉ D), u e ∈ ownerE e he ∧ v e ∈ ownerE e he := fun e he => (hcovE' e he).choose_spec.2
  let delInc : V → Finset E := fun x => D.filter (fun e => u e = x ∨ v e = x)
  let ordE : Finset V → Finset E := fun B =>
    Finset.univ.filter (fun e : E => ∃ he : e ∉ D, ownerE e he = B)
  have hcard_map : ∀ B ∈ bags', 1 + Fintype.card (B → Bool) ≤ 2 ^ (h + 2) := by
    intro B hB
    have hle := hcard B (hbags'_sub hB)
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
    have hpow : 2 ^ B.card ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hle
    have hpow2 : 1 + 2 ^ h ≤ 2 ^ (h + 2) := by
      rw [pow_add]; have := Nat.one_le_two_pow (n := h); omega
    omega
  let encB : ∀ B : Finset V, B ∈ bags' → Option (B → Bool) → Z := fun B hB s =>
    match s with
    | none => ⟨0, by omega⟩
    | some m => ⟨1 + ((Fintype.equivFin (B → Bool)) m).val, by
        have hlt := ((Fintype.equivFin (B → Bool)) m).isLt
        have hle := hcard_map B hB; omega⟩
  let decB : ∀ B : Finset V, B ∈ bags' → Z → Option (B → Bool) := fun B hB z =>
    if hz : z.val = 0 then none
    else if hlt : z.val - 1 < Fintype.card (B → Bool) then
      some ((Fintype.equivFin (B → Bool)).symm ⟨z.val - 1, hlt⟩)
    else none
  have hdec_enc : ∀ B hB s, decB B hB (encB B hB s) = s := by
    intro B hB s
    cases s with
    | none => simp [decB, encB]
    | some m =>
      dsimp [decB, encB]
      have hne0 : ¬ (1 + ((Fintype.equivFin (B → Bool)) m).val = 0) := by omega
      have hlt : 1 + ((Fintype.equivFin (B → Bool)) m).val - 1 < Fintype.card (B → Bool) := by
        have := ((Fintype.equivFin (B → Bool)) m).isLt; omega
      rw [if_neg hne0, dif_pos hlt]
      congr 1
      have hfin : (⟨1 + ((Fintype.equivFin (B → Bool)) m).val - 1, hlt⟩ : Fin (Fintype.card (B → Bool))) =
          (Fintype.equivFin (B → Bool)) m := Fin.ext (by dsimp; omega)
      rw [hfin, Equiv.symm_apply_apply]
  have henc_ne_zero : ∀ B hB s, (encB B hB s).val ≠ 0 ↔ s.isSome = true := by
    intro B hB s
    cases s with
    | none => simp [encB]
    | some m => simp [encB]
  let bagGood : Finset V → (K → Bool) → Prop := fun B bits =>
    (∀ x ∈ B, ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false) ∧
    (∀ e ∈ ordE B, bits (Sum.inr e) = true → bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)
  have hbuild_bag : ∀ B : Finset V, (hB : B ∈ bags') →
      ∃ t : EvalTree K Z,
        (∀ bits, (t.eval bits).val ≠ 0 ↔ bagGood B bits) ∧
        (∀ x : V, t.leafCount (Sum.inl x) = if x ∈ B then 1 else 0) ∧
        (∀ e : E, e ∉ D → t.leafCount (Sum.inr e) = if e ∈ ordE B then 1 else 0) ∧
        (∀ e : E, e ∈ D → t.leafCount (Sum.inr e) =
          (B.filter (fun x => ownerV x = B ∧ (u e = x ∨ v e = x))).card) := by
    intro B hB
    have hBne : B.Nonempty := (Finset.mem_filter.mp hB).2
    let vGadget : (x : V) → EvalTree K Z := fun x =>
      if hown : ownerV x = B then
        if hdel : (delInc x).toList = [] then
          EvalTree.leaf (Sum.inl x) (fun bx => encB B hB (some (fun y => if y.1 = x then bx else false)))
        else
          EvalTree.node
            (EvalTree.leaf (Sum.inl x) (fun bx => if bx then ⟨1, by omega⟩ else ⟨0, by omega⟩))
            (orTree (V := V) (b := h) (delInc x).toList hdel)
            (fun vx orv =>
              if vx.val = 1 ∧ orv.val = 1 then encB B hB none
              else encB B hB (some (fun y => if y.1 = x then decide (vx.val = 1) else false)))
      else
        EvalTree.leaf (Sum.inl x) (fun bx => encB B hB (some (fun y => if y.1 = x then bx else false)))
    have hvG_eval : ∀ x : V, ∀ bits : K → Bool,
        (vGadget x).eval bits =
          encB B hB (if ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false
            then some (fun y => if y.1 = x then bits (Sum.inl x) else false) else none) := by
      intro x bits
      dsimp [vGadget]
      by_cases hown : ownerV x = B
      · rw [if_pos hown]
        by_cases hdel : (delInc x).toList = []
        · rw [dif_pos hdel]
          have hemp : delInc x = ∅ := Finset.toList_eq_nil.mp hdel
          have hok : ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false := by
            intro _ e he; rw [hemp] at he; simp at he
          rw [if_pos hok]; rfl
        · rw [dif_neg hdel]
          dsimp [EvalTree.eval]
          have hor : ((orTree (V := V) (b := h) (delInc x).toList hdel).eval bits).val = 1 ↔
              ∃ e ∈ delInc x, bits (Sum.inr e) = true := by
            rw [orTree_eval]; simp only [Finset.mem_toList]
          by_cases hbx : bits (Sum.inl x) = true
          · by_cases h1 : ((orTree (V := V) (b := h) (delInc x).toList hdel).eval bits).val = 1
            · have hnok : ¬ (ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false) := by
                intro hall
                obtain ⟨e, he, hbe⟩ := hor.mp h1
                have hf := hall hown e he hbe; rw [hbx] at hf; cases hf
              rw [if_neg hnok]
              simp only [hbx, ↓reduceIte, true_and, h1]
            · have hok : ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false := by
                intro _ e he hbe; exfalso; exact h1 (hor.mpr ⟨e, he, hbe⟩)
              rw [if_pos hok]
              simp only [hbx, ↓reduceIte, true_and, h1]
              have hfeq : (fun y : B => if y.1 = x then decide True else false) =
                  (fun y : B => if y.1 = x then true else false) := by funext y; split_ifs <;> simp
              rw [hfeq]
          · have hbxf : bits (Sum.inl x) = false := by cases h' : bits (Sum.inl x) <;> simp_all
            have hok : ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false := by
              intro _ _ _ _; exact hbxf
            rw [if_pos hok]
            simp only [hbxf, Bool.false_eq_true, ↓reduceIte]
            have hnz : ¬ ((0 : Z).val = 1 ∧ ((orTree (V := V) (b := h) (delInc x).toList hdel).eval bits).val = 1) := by simp
            rw [if_neg hnz]
            have hfeq : (fun y : B => if y.1 = x then decide ((0 : Z).val = 1) else false) =
                (fun y : B => if y.1 = x then false else false) := by funext y; split_ifs <;> simp
            rw [hfeq]
      · rw [if_neg hown]
        have hok : ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false :=
          fun h' => absurd h' hown
        rw [if_pos hok]; rfl
    have hvG_v : ∀ x x' : V, (vGadget x).leafCount (Sum.inl x') = if x = x' then 1 else 0 := by
      intro x x'; dsimp [vGadget]
      by_cases hown : ownerV x = B
      · rw [if_pos hown]
        by_cases hdel : (delInc x).toList = []
        · rw [dif_pos hdel]; dsimp [EvalTree.leafCount]
          by_cases h : x = x'
          · subst h; simp
          · have h1 : ¬ ((Sum.inl x : K) = Sum.inl x') := fun hh => h (Sum.inl.inj hh); rw [if_neg h1, if_neg h]
        · rw [dif_neg hdel]; dsimp [EvalTree.leafCount]; rw [orTree_leafCount, add_zero]
          by_cases h : x = x'
          · subst h; simp
          · have h1 : ¬ ((Sum.inl x : K) = Sum.inl x') := fun hh => h (Sum.inl.inj hh); rw [if_neg h1, if_neg h]
      · rw [if_neg hown]; dsimp [EvalTree.leafCount]
        by_cases h : x = x'
        · subst h; simp
        · have h1 : ¬ ((Sum.inl x : K) = Sum.inl x') := fun hh => h (Sum.inl.inj hh); rw [if_neg h1, if_neg h]
    have hvG_r : ∀ x : V, ∀ e : E, e ∉ D → (vGadget x).leafCount (Sum.inr e) = 0 := by
      intro x e he; dsimp [vGadget]
      by_cases hown : ownerV x = B
      · rw [if_pos hown]
        by_cases hdel : (delInc x).toList = []
        · rw [dif_pos hdel]; simp [EvalTree.leafCount]
        · rw [dif_neg hdel]; dsimp [EvalTree.leafCount]; rw [orTree_leafCount]; simp only [zero_add]
          have hnot : e ∉ (delInc x).toList := by simp [delInc, he]
          exact List.count_eq_zero.mpr hnot
      · rw [if_neg hown]; simp [EvalTree.leafCount]
    have hvG_d : ∀ x : V, ∀ e : E, e ∈ D → (vGadget x).leafCount (Sum.inr e) =
        if ownerV x = B ∧ (u e = x ∨ v e = x) then 1 else 0 := by
      intro x e heD; dsimp [vGadget]
      by_cases hown : ownerV x = B
      · rw [if_pos hown]
        by_cases hdel : (delInc x).toList = []
        · rw [dif_pos hdel]
          have hemp : delInc x = ∅ := Finset.toList_eq_nil.mp hdel
          have hnot : ¬ (u e = x ∨ v e = x) := by
            intro huv; have : e ∈ delInc x := Finset.mem_filter.mpr ⟨heD, huv⟩; rw [hemp] at this; simp at this
          simp [EvalTree.leafCount, hnot]
        · rw [dif_neg hdel]
          dsimp [EvalTree.leafCount]; rw [orTree_leafCount]; simp only [zero_add]
          have hnd := Finset.nodup_toList (delInc x)
          by_cases huv : u e = x ∨ v e = x
          · have hmem : e ∈ (delInc x).toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨heD, huv⟩)
            rw [List.Nodup.count hnd, if_pos hmem, if_pos ⟨hown, huv⟩]
          · have hmem : e ∉ (delInc x).toList := by simp [delInc, huv]
            rw [List.count_eq_zero.mpr hmem, if_neg (by tauto)]
      · rw [if_neg hown]; simp [EvalTree.leafCount, hown]
    let mergeMask : Z → Z → Z := fun z1 z2 =>
      match decB B hB z1, decB B hB z2 with
      | some m1, some m2 => encB B hB (some (fun y => m1 y || m2 y))
      | _, _ => encB B hB none
    have hvList : ∀ (l : List V), l ≠ [] → l.Nodup →
        ∃ t : EvalTree K Z,
          (∀ bits, t.eval bits = encB B hB
            (if ∀ x ∈ l, ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false
             then some (fun y => if y.1 ∈ l then bits (Sum.inl y.1) else false) else none)) ∧
          (∀ x : V, t.leafCount (Sum.inl x) = if x ∈ l then 1 else 0) ∧
          (∀ e : E, e ∉ D → t.leafCount (Sum.inr e) = 0) ∧
          (∀ e : E, e ∈ D → t.leafCount (Sum.inr e) =
            (l.toFinset.filter (fun x => ownerV x = B ∧ (u e = x ∨ v e = x))).card) := by
      intro l
      induction l with
      | nil => intro h _; exact absurd rfl h
      | cons x rest ih =>
        intro _ hnd
        rw [List.nodup_cons] at hnd
        cases rest with
        | nil =>
          refine ⟨vGadget x, ?_, ?_, ?_, ?_⟩
          · intro bits; rw [hvG_eval x bits]
            congr 1; by_cases hok : ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false
            · have hok' : ∀ x' ∈ [x], ownerV x' = B → ∀ e ∈ delInc x', bits (Sum.inr e) = true → bits (Sum.inl x') = false := by
                intro x' hx'; rw [List.mem_singleton.mp hx']; exact hok
              rw [if_pos hok, if_pos hok']; congr 1; funext y
              by_cases hyx : y.1 = x
              · subst hyx; simp
              · simp [hyx]
            · have hnok' : ¬ ∀ x' ∈ [x], ownerV x' = B → ∀ e ∈ delInc x', bits (Sum.inr e) = true → bits (Sum.inl x') = false :=
                fun hall => hok (hall x List.mem_cons_self)
              rw [if_neg hok, if_neg hnok']
          · intro x'; rw [hvG_v x x']; by_cases h : x = x'
            · subst h; simp
            · have h' : x' ≠ x := Ne.symm h; simp [h, h']
          · intro e he; exact hvG_r x e he
          · intro e heD; rw [hvG_d x e heD]
            by_cases hc : ownerV x = B ∧ (u e = x ∨ v e = x)
            · rw [if_pos hc]
              have h1 : ([x].toFinset.filter (fun x' => ownerV x' = B ∧ (u e = x' ∨ v e = x'))) = {x} := by
                ext x'; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
                  Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
                rintro rfl; exact hc
              rw [h1, Finset.card_singleton]
            · rw [if_neg hc]
              have h0 : ([x].toFinset.filter (fun x' => ownerV x' = B ∧ (u e = x' ∨ v e = x'))) = ∅ := by
                ext x'; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
                  Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
                rintro ⟨rfl, h'⟩; exact hc h'
              rw [h0, Finset.card_empty]
        | cons x2 rest2 =>
          obtain ⟨tr, htr_ev, htr_v, htr_r, htr_d⟩ := ih (by simp) hnd.2
          refine ⟨EvalTree.node (vGadget x) tr mergeMask, ?_, ?_, ?_, ?_⟩
          · intro bits
            dsimp [EvalTree.eval, mergeMask]
            rw [hvG_eval x bits, htr_ev bits, hdec_enc B hB, hdec_enc B hB]
            by_cases h1 : ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false
            · by_cases h2 : ∀ x' ∈ x2 :: rest2, ownerV x' = B → ∀ e ∈ delInc x', bits (Sum.inr e) = true → bits (Sum.inl x') = false
              · rw [if_pos h1, if_pos h2]
                have hall : ∀ x' ∈ x :: x2 :: rest2, ownerV x' = B → ∀ e ∈ delInc x', bits (Sum.inr e) = true → bits (Sum.inl x') = false := by
                  intro x' hx'; rcases List.mem_cons.mp hx' with rfl | hm
                  · exact h1
                  · exact h2 x' hm
                rw [if_pos hall]; dsimp only
                have hfeq : (fun y : B => (if y.1 = x then bits (Sum.inl x) else false) ||
                    if y.1 ∈ x2 :: rest2 then bits (Sum.inl y.1) else false) =
                    (fun y : B => if y.1 ∈ x :: x2 :: rest2 then bits (Sum.inl y.1) else false) := by
                  funext y
                  by_cases hyx : y.1 = x
                  · subst hyx; simp
                  · by_cases hyr : y.1 ∈ x2 :: rest2 <;> simp [hyx, hyr]
                rw [hfeq]
              · rw [if_pos h1, if_neg h2]
                have hnall : ¬ ∀ x' ∈ x :: x2 :: rest2, ownerV x' = B → ∀ e ∈ delInc x', bits (Sum.inr e) = true → bits (Sum.inl x') = false :=
                  fun hall => h2 (fun x' hx' => hall x' (List.mem_cons_of_mem x hx'))
                rw [if_neg hnall]
            · rw [if_neg h1]
              have hnall : ¬ ∀ x' ∈ x :: x2 :: rest2, ownerV x' = B → ∀ e ∈ delInc x', bits (Sum.inr e) = true → bits (Sum.inl x') = false :=
                fun hall => h1 (hall x List.mem_cons_self)
              rw [if_neg hnall]
          · intro x'
            dsimp [EvalTree.leafCount]
            rw [hvG_v x x', htr_v x']
            by_cases h : x = x'
            · subst h; simp [hnd.1]
            · have h' : x' ≠ x := Ne.symm h
              by_cases hm : x' ∈ x2 :: rest2 <;> simp [h, h', hm]
          · intro e he; dsimp [EvalTree.leafCount]; rw [hvG_r x e he, htr_r e he]
          · intro e heD
            dsimp [EvalTree.leafCount]
            rw [hvG_d x e heD, htr_d e heD]
            have hnot_in : x ∉ (x2 :: rest2).toFinset.filter (fun x' => ownerV x' = B ∧ (u e = x' ∨ v e = x')) :=
              fun h => hnd.1 (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
            by_cases hc : ownerV x = B ∧ (u e = x ∨ v e = x)
            · rw [if_pos hc]
              have heq : (x :: x2 :: rest2).toFinset.filter (fun x' => ownerV x' = B ∧ (u e = x' ∨ v e = x')) =
                  insert x ((x2 :: rest2).toFinset.filter (fun x' => ownerV x' = B ∧ (u e = x' ∨ v e = x'))) := by
                ext x'; simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
                constructor
                · rintro ⟨hx', hc'⟩
                  rcases List.mem_cons.mp hx' with rfl | hm
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hm, hc'⟩
                · rintro (rfl | ⟨hm, hc'⟩)
                  · exact ⟨List.mem_cons_self, hc⟩
                  · exact ⟨List.mem_cons_of_mem x hm, hc'⟩
              rw [heq, Finset.card_insert_of_notMem hnot_in]; omega
            · rw [if_neg hc, zero_add]
              congr 1; ext x'; simp only [Finset.mem_filter, List.mem_toFinset]
              constructor
              · rintro ⟨hm, hc'⟩; exact ⟨List.mem_cons_of_mem x hm, hc'⟩
              · rintro ⟨hx', hc'⟩
                rcases List.mem_cons.mp hx' with rfl | hm
                · exact absurd hc' hc
                · exact ⟨hm, hc'⟩
    have hBl_ne : B.toList ≠ [] := fun h => hBne.ne_empty (Finset.toList_eq_nil.mp h)
    obtain ⟨tV, htV_ev, htV_v, htV_r, htV_d⟩ := hvList B.toList hBl_ne (Finset.nodup_toList B)
    have hattachE : ∀ (l : List E), l.Nodup → (∀ e ∈ l, e ∈ ordE B) →
        ∃ t : EvalTree K Z,
          (∀ bits, t.eval bits = encB B hB
            (if (∀ x ∈ B, ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false) ∧
                (∀ e ∈ l, bits (Sum.inr e) = true → bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)
             then some (fun y => bits (Sum.inl y.1)) else none)) ∧
          (∀ x : V, t.leafCount (Sum.inl x) = if x ∈ B then 1 else 0) ∧
          (∀ e : E, e ∉ D → t.leafCount (Sum.inr e) = if e ∈ l then 1 else 0) ∧
          (∀ e : E, e ∈ D → t.leafCount (Sum.inr e) =
            (B.filter (fun x => ownerV x = B ∧ (u e = x ∨ v e = x))).card) := by
      intro l
      induction l with
      | nil =>
        intro _ _
        refine ⟨tV, ?_, ?_, ?_, ?_⟩
        · intro bits; rw [htV_ev bits]
          congr 1
          have hiff : (∀ x ∈ B.toList, ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false) ↔
              ((∀ x ∈ B, ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false) ∧
               (∀ e ∈ ([] : List E), bits (Sum.inr e) = true → bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)) := by
            simp [Finset.mem_toList]
          by_cases h1 : ∀ x ∈ B.toList, ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false
          · rw [if_pos h1, if_pos (hiff.mp h1)]
            congr 1; funext y; simp [Finset.mem_toList, y.2]
          · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
        · intro x; rw [htV_v x]; simp [Finset.mem_toList]
        · intro e he; rw [htV_r e he]; simp
        · intro e heD; rw [htV_d e heD]; simp [Finset.toList_toFinset]
      | cons e0 rest ih =>
        intro hnd hsub
        rw [List.nodup_cons] at hnd
        obtain ⟨tr, htr_ev, htr_v, htr_r, htr_d⟩ := ih hnd.2 (fun e he => hsub e (List.mem_cons_of_mem e0 he))
        have he0_ord : e0 ∈ ordE B := hsub e0 List.mem_cons_self
        have he0_spec := (Finset.mem_filter.mp he0_ord).2
        obtain ⟨he0_notD, he0_own⟩ := he0_spec
        have hu0 : u e0 ∈ B := he0_own ▸ (hownerE_in e0 he0_notD).1
        have hv0 : v e0 ∈ B := he0_own ▸ (hownerE_in e0 he0_notD).2
        let mgE : Z → Z → Z := fun zState zEdge =>
          match decB B hB zState with
          | none => encB B hB none
          | some m =>
            if zEdge.val = 1 ∧ (m ⟨u e0, hu0⟩ = true ∨ m ⟨v e0, hv0⟩ = true) then encB B hB none
            else encB B hB (some m)
        refine ⟨EvalTree.node tr
            (EvalTree.leaf (Sum.inr e0) (fun be => if be then ⟨1, by omega⟩ else ⟨0, by omega⟩)) mgE,
            ?_, ?_, ?_, ?_⟩
        · intro bits
          dsimp [EvalTree.eval, mgE]
          rw [htr_ev bits, hdec_enc B hB]
          by_cases hprev : (∀ x ∈ B, ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false) ∧
              (∀ e ∈ rest, bits (Sum.inr e) = true → bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)
          · rw [if_pos hprev]
            by_cases hbe : bits (Sum.inr e0) = true
            · simp only [hbe, ↓reduceIte, true_and]
              by_cases hbad : bits (Sum.inl (u e0)) = true ∨ bits (Sum.inl (v e0)) = true
              · rw [if_pos hbad]
                have hn : ¬ ((∀ x ∈ B, ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false) ∧
                    (∀ e ∈ e0 :: rest, bits (Sum.inr e) = true → bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)) := by
                  rintro ⟨_, hall⟩
                  have ⟨hf1, hf2⟩ := hall e0 List.mem_cons_self hbe
                  rcases hbad with h1 | h2
                  · rw [h1] at hf1; cases hf1
                  · rw [h2] at hf2; cases hf2
                rw [if_neg hn]
              · rw [if_neg hbad]
                have hgood : (∀ x ∈ B, ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false) ∧
                    (∀ e ∈ e0 :: rest, bits (Sum.inr e) = true → bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false) := by
                  refine ⟨hprev.1, fun e he hbe' => ?_⟩
                  rcases List.mem_cons.mp he with rfl | hm
                  · constructor
                    · cases h' : bits (Sum.inl (u e)) <;> simp_all
                    · cases h' : bits (Sum.inl (v e)) <;> simp_all
                  · exact hprev.2 e hm hbe'
                rw [if_pos hgood]
            · have hbef : bits (Sum.inr e0) = false := by cases h' : bits (Sum.inr e0) <;> simp_all
              simp only [hbef, Bool.false_eq_true, ↓reduceIte]
              have hnz : ¬ ((0 : Z).val = 1 ∧ (bits (Sum.inl (u e0)) = true ∨ bits (Sum.inl (v e0)) = true)) := by simp
              rw [if_neg hnz]
              have hgood : (∀ x ∈ B, ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false) ∧
                  (∀ e ∈ e0 :: rest, bits (Sum.inr e) = true → bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false) := by
                refine ⟨hprev.1, fun e he hbe' => ?_⟩
                rcases List.mem_cons.mp he with rfl | hm
                · rw [hbef] at hbe'; cases hbe'
                · exact hprev.2 e hm hbe'
              rw [if_pos hgood]
          · rw [if_neg hprev]
            have hn : ¬ ((∀ x ∈ B, ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false) ∧
                (∀ e ∈ e0 :: rest, bits (Sum.inr e) = true → bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)) :=
              fun ⟨h1, h2⟩ => hprev ⟨h1, fun e he => h2 e (List.mem_cons_of_mem e0 he)⟩
            rw [if_neg hn]
        · intro x; dsimp [EvalTree.leafCount]; rw [htr_v x]
        · intro e he; dsimp [EvalTree.leafCount]; rw [htr_r e he]
          by_cases h : e0 = e
          · subst h; simp [hnd.1]
          · have h' : e ≠ e0 := Ne.symm h
            have h1 : ¬ ((Sum.inr e0 : K) = Sum.inr e) := fun hh => h (Sum.inr.inj hh)
            rw [if_neg h1, add_zero]
            by_cases hm : e ∈ rest <;> simp [h', hm]
        · intro e heD; dsimp [EvalTree.leafCount]; rw [htr_d e heD]
          have hne : ¬ ((Sum.inr e0 : K) = Sum.inr e) := fun hh => he0_notD (Sum.inr.inj hh ▸ heD)
          rw [if_neg hne, add_zero]
    obtain ⟨tB, htB_ev, htB_v, htB_r, htB_d⟩ := hattachE (ordE B).toList (Finset.nodup_toList _)
      (fun e he => Finset.mem_toList.mp he)
    refine ⟨tB, ?_, htB_v, ?_, htB_d⟩
    · intro bits
      rw [htB_ev bits, henc_ne_zero B hB]
      have hiff : ((∀ x ∈ B, ownerV x = B → ∀ e ∈ delInc x, bits (Sum.inr e) = true → bits (Sum.inl x) = false) ∧
          (∀ e ∈ (ordE B).toList, bits (Sum.inr e) = true → bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)) ↔
          bagGood B bits := by
        dsimp [bagGood]; simp only [Finset.mem_toList]
      by_cases hg : bagGood B bits
      · rw [if_pos (hiff.mpr hg)]; simp [hg]
      · rw [if_neg (mt hiff.mp hg)]; simp [hg]
    · intro e he; rw [htB_r e he]; simp [Finset.mem_toList]
  have hcombine : ∀ (l : List (Finset V)), l ≠ [] → l.Nodup → (∀ B ∈ l, B ∈ bags') →
      ∃ t : EvalTree K Z,
        (∀ bits, (t.eval bits).val ≠ 0 ↔ ∀ B ∈ l, bagGood B bits) ∧
        (∀ x : V, t.leafCount (Sum.inl x) = (l.toFinset.filter (fun B => x ∈ B)).card) ∧
        (∀ e : E, e ∉ D → t.leafCount (Sum.inr e) = (l.toFinset.filter (fun B => e ∈ ordE B)).card) ∧
        (∀ e : E, e ∈ D → t.leafCount (Sum.inr e) =
          ∑ B ∈ l.toFinset, (B.filter (fun x => ownerV x = B ∧ (u e = x ∨ v e = x))).card) := by
    intro l
    induction l with
    | nil => intro h _ _; exact absurd rfl h
    | cons B rest ih =>
      intro _ hnd hsub
      rw [List.nodup_cons] at hnd
      obtain ⟨tB, htB_ev, htB_v, htB_r, htB_d⟩ := hbuild_bag B (hsub B List.mem_cons_self)
      cases rest with
      | nil =>
        refine ⟨tB, ?_, ?_, ?_, ?_⟩
        · intro bits; rw [htB_ev bits]; simp
        · intro x; rw [htB_v x]
          by_cases hx : x ∈ B
          · rw [if_pos hx]
            have h1 : ([B].toFinset.filter (fun B' => x ∈ B')) = {B} := by
              ext B'; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
                Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hx
            rw [h1, Finset.card_singleton]
          · rw [if_neg hx]
            have h0 : ([B].toFinset.filter (fun B' => x ∈ B')) = ∅ := by
              ext B'; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
                Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]; rintro ⟨rfl, h⟩; exact hx h
            rw [h0, Finset.card_empty]
        · intro e he; rw [htB_r e he]
          by_cases ho : e ∈ ordE B
          · rw [if_pos ho]
            have h1 : ([B].toFinset.filter (fun B' => e ∈ ordE B')) = {B} := by
              ext B'; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
                Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact ho
            rw [h1, Finset.card_singleton]
          · rw [if_neg ho]
            have h0 : ([B].toFinset.filter (fun B' => e ∈ ordE B')) = ∅ := by
              ext B'; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
                Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]; rintro ⟨rfl, h⟩; exact ho h
            rw [h0, Finset.card_empty]
        · intro e heD; rw [htB_d e heD]; simp
      | cons B2 rest2 =>
        obtain ⟨tr, htr_ev, htr_v, htr_r, htr_d⟩ := ih (by simp) hnd.2 (fun B' hB' => hsub B' (List.mem_cons_of_mem B hB'))
        refine ⟨EvalTree.node tB tr (fun z1 z2 => if z1.val ≠ 0 ∧ z2.val ≠ 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩),
          ?_, ?_, ?_, ?_⟩
        · intro bits
          dsimp [EvalTree.eval]
          split_ifs with h12
          · simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
            intro B' hB'
            rcases List.mem_cons.mp hB' with rfl | hm
            · exact (htB_ev bits).mp h12.1
            · exact (htr_ev bits).mp h12.2 B' hm
          · have hnot0 : ¬ ((0 : Z).val ≠ 0) := by simp
            simp only [hnot0, false_iff]
            intro hall
            exact h12 ⟨(htB_ev bits).mpr (hall B List.mem_cons_self),
              (htr_ev bits).mpr (fun B' hB' => hall B' (List.mem_cons_of_mem B hB'))⟩
        · intro x
          dsimp [EvalTree.leafCount]
          rw [htB_v x, htr_v x]
          have hnot_in : B ∉ (B2 :: rest2).toFinset.filter (fun B' => x ∈ B') :=
            fun h => hnd.1 (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
          by_cases hx : x ∈ B
          · rw [if_pos hx]
            have heq : (B :: B2 :: rest2).toFinset.filter (fun B' => x ∈ B') =
                insert B ((B2 :: rest2).toFinset.filter (fun B' => x ∈ B')) := by
              ext B'; simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
              constructor
              · rintro ⟨hB', h'⟩
                rcases List.mem_cons.mp hB' with rfl | hm
                · exact Or.inl rfl
                · exact Or.inr ⟨hm, h'⟩
              · rintro (rfl | ⟨hm, h'⟩)
                · exact ⟨List.mem_cons_self, hx⟩
                · exact ⟨List.mem_cons_of_mem B hm, h'⟩
            rw [heq, Finset.card_insert_of_notMem hnot_in]; omega
          · rw [if_neg hx, zero_add]
            congr 1; ext B'; simp only [Finset.mem_filter, List.mem_toFinset]
            constructor
            · rintro ⟨hm, h'⟩; exact ⟨List.mem_cons_of_mem B hm, h'⟩
            · rintro ⟨hB', h'⟩
              rcases List.mem_cons.mp hB' with rfl | hm
              · exact absurd h' hx
              · exact ⟨hm, h'⟩
        · intro e he
          dsimp [EvalTree.leafCount]
          rw [htB_r e he, htr_r e he]
          have hnot_in : B ∉ (B2 :: rest2).toFinset.filter (fun B' => e ∈ ordE B') :=
            fun h => hnd.1 (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
          by_cases ho : e ∈ ordE B
          · rw [if_pos ho]
            have heq : (B :: B2 :: rest2).toFinset.filter (fun B' => e ∈ ordE B') =
                insert B ((B2 :: rest2).toFinset.filter (fun B' => e ∈ ordE B')) := by
              ext B'; simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset]
              constructor
              · rintro ⟨hB', h'⟩
                rcases List.mem_cons.mp hB' with rfl | hm
                · exact Or.inl rfl
                · exact Or.inr ⟨hm, h'⟩
              · rintro (rfl | ⟨hm, h'⟩)
                · exact ⟨List.mem_cons_self, ho⟩
                · exact ⟨List.mem_cons_of_mem B hm, h'⟩
            rw [heq, Finset.card_insert_of_notMem hnot_in]; omega
          · rw [if_neg ho, zero_add]
            congr 1; ext B'; simp only [Finset.mem_filter, List.mem_toFinset]
            constructor
            · rintro ⟨hm, h'⟩; exact ⟨List.mem_cons_of_mem B hm, h'⟩
            · rintro ⟨hB', h'⟩
              rcases List.mem_cons.mp hB' with rfl | hm
              · exact absurd h' ho
              · exact ⟨hm, h'⟩
        · intro e heD
          dsimp [EvalTree.leafCount]
          rw [htB_d e heD, htr_d e heD]
          have hcons : (B :: B2 :: rest2).toFinset = insert B (B2 :: rest2).toFinset := List.toFinset_cons
          rw [hcons, Finset.sum_insert (fun h => hnd.1 (List.mem_toFinset.mp h))]
  have hbl_ne : bags'.toList ≠ [] := fun h => hbags'_ne.ne_empty (Finset.toList_eq_nil.mp h)
  obtain ⟨t, ht_ev, ht_v, ht_r, ht_d⟩ := hcombine bags'.toList hbl_ne (Finset.nodup_toList bags')
    (fun B hB => Finset.mem_toList.mp hB)
  have ht_v' : ∀ x : V, t.leafCount (Sum.inl x) = (bags'.filter (fun B => x ∈ B)).card := by
    intro x; rw [ht_v x, Finset.toList_toFinset]
  have ht_r' : ∀ e : E, e ∉ D → t.leafCount (Sum.inr e) = 1 := by
    intro e he
    rw [ht_r e he, Finset.toList_toFinset]
    have hsing : bags'.filter (fun B => e ∈ ordE B) = {ownerE e he} := by
      ext B; simp only [Finset.mem_filter, Finset.mem_singleton, ordE, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, hown⟩; exact hown.symm
      · rintro rfl; exact ⟨hownerE_mem e he, he, rfl⟩
    rw [hsing, Finset.card_singleton]
  have ht_d' : ∀ e : E, e ∈ D → t.leafCount (Sum.inr e) =
      (Finset.univ.filter (fun x : V => u e = x ∨ v e = x)).card := by
    intro e heD
    rw [ht_d e heD, Finset.toList_toFinset]
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨B, _, _, _, huv⟩; exact huv
      · intro huv; exact ⟨ownerV x, hownerV_mem x, hownerV_in x, rfl, huv⟩
    · intro B1 _ B2 _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.1.symm.trans h2.2.1)
  refine ⟨t.size, t.size_pos, t.opOf, t.opOf_dag, (by intro i; convert t.opOf_parent i),
    ?_, ?_, ?_, ?_, t.readBitOf, t.mergeOf, fun z => decide (z.val ≠ 0), ?_⟩
  · intro z
    rw [t.opOf_freq z]
    cases z with
    | inl x =>
      rw [ht_v' x]
      exact Finset.card_pos.mpr ⟨ownerV x, Finset.mem_filter.mpr ⟨hownerV_mem x, hownerV_in x⟩⟩
    | inr e =>
      by_cases heD : e ∈ D
      · rw [ht_d' e heD]
        exact Finset.card_pos.mpr ⟨u e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
      · rw [ht_r' e heD]
  · have hsum_eq : (∑ x : V, (Finset.univ.filter (fun j : Fin t.size => t.opOf j = Sum.inl (Sum.inl x))).card) =
        ∑ B ∈ bags', B.card := by
      have h1 : ∀ x : V, (Finset.univ.filter (fun j : Fin t.size => t.opOf j = Sum.inl (Sum.inl x))).card =
          ∑ B ∈ bags', if x ∈ B then 1 else 0 := by
        intro x; rw [t.opOf_freq (Sum.inl x), ht_v' x, Finset.card_filter]
      rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro B _
      rw [← Finset.card_filter]
      congr 1; ext x; simp
    rw [hsum_eq]
    exact le_trans (Finset.sum_le_sum_of_subset hbags'_sub) hsum
  · intro e
    rw [t.opOf_freq (Sum.inr e)]
    by_cases heD : e ∈ D
    · rw [ht_d' e heD]
      have hsub2 : Finset.univ.filter (fun x : V => u e = x ∨ v e = x) ⊆ {u e, v e} := by
        intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        exact hx.imp Eq.symm Eq.symm
      exact le_trans (Finset.card_le_card hsub2) Finset.card_le_two
    · rw [ht_r' e heD]; omega
  · intro e he; rw [t.opOf_freq (Sum.inr e), ht_r' e he]
  · intro bits
    refine ⟨t.evalVec bits, t.evalVec_spec bits, ?_⟩
    intro j hj
    dsimp only
    rw [t.evalVec_root bits j hj, decide_eq_true_eq, ht_ev bits]
    constructor
    · intro hall e hbe
      by_cases heD : e ∈ D
      · have h1 := (hall (ownerV (u e)) (Finset.mem_toList.mpr (hownerV_mem (u e)))).1
          (u e) (hownerV_in (u e)) rfl e (Finset.mem_filter.mpr ⟨heD, Or.inl rfl⟩) hbe
        have h2 := (hall (ownerV (v e)) (Finset.mem_toList.mpr (hownerV_mem (v e)))).1
          (v e) (hownerV_in (v e)) rfl e (Finset.mem_filter.mpr ⟨heD, Or.inr rfl⟩) hbe
        exact ⟨h1, h2⟩
      · exact (hall (ownerE e heD) (Finset.mem_toList.mpr (hownerE_mem e heD))).2
          e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, heD, rfl⟩) hbe
    · intro hall B hB
      constructor
      · intro x _ _ e he_del hbe
        have huv := (Finset.mem_filter.mp he_del).2
        rcases huv with rfl | rfl
        · exact (hall e hbe).1
        · exact (hall e hbe).2
      · intro e _ hbe; exact hall e hbe

end PEqualNP.Outside.L_lib_2890_aux

theorem PEqualNP.Outside.L_lib_2890 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n q : ℕ, 0 < n →
  let V := Fin n
  let E := Fin q
  ∀ u v : E → V,
  let K := V ⊕ E
  let works := fun (w T cap : ℕ) (D : Finset E) =>
    let Z := Fin (2^w)
    ∃ N : ℕ, 0 < N ∧ ∃ op : Fin N → K ⊕ (Fin N × Fin N),
      (∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val ∧ a ≠ b) ∧
      (∀ i : Fin N, (Finset.univ.filter (fun j => ∃ a b, op j = Sum.inr (a,b) ∧ (i=a ∨ i=b))).card =
        (if i.val+1=N then 0 else 1)) ∧
      let freq := fun z : K => (Finset.univ.filter (fun j => op j = Sum.inl z)).card
      (∀ z, 1 ≤ freq z) ∧ (∑ x : V, freq (Sum.inl x)) ≤ T ∧
      (∀ e : E, freq (Sum.inr e) ≤ cap) ∧ (∀ e ∉ D, freq (Sum.inr e) = 1) ∧
      ∃ (readBit : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z) (out : Z → Bool),
        ∀ bits : K → Bool, ∃ val : Fin N → Z,
          (∀ j, val j = (op j).elim (fun z => readBit j (bits z))
            (fun p => merge j (val p.1) (val p.2))) ∧
          ∀ j, j.val+1=N → (out (val j) = true ↔ ∀ e : E, bits (Sum.inr e) = true →
            bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)
  let cover := fun (h T : ℕ) (D : Finset E) =>
    ∃ bags : Finset (Finset V), (∀ B ∈ bags, B.card ≤ h) ∧ (∑ B ∈ bags, B.card) ≤ T ∧
      (∀ x : V, ∃ B ∈ bags, x ∈ B) ∧
      ∀ e ∉ D, ∃ B ∈ bags, u e ∈ B ∧ v e ∈ B
  (∀ w T cap D, works w T cap D → cover (8*(w+1)) (112*T) D) ∧
    ∀ h T D, cover h T D → works (h+2) T 2 D) := by
  intro n q hn V E u v K works cover
  constructor
  · intro w T cap D hw
    rcases hw with ⟨N, hN, op, hdag, hpar, hfreq1, hsumV, _, hnotD, readBit, merge, out, heval⟩
    exact PEqualNP.Outside.L_lib_2890_aux.works_to_cover hn u v w T cap D N hN op hdag
      (by intro i; convert hpar i)
      (by intro z; convert hfreq1 z)
      (by convert hsumV)
      (by intro e he; convert hnotD e he)
      readBit merge out heval
  · intro h T D hcov
    rcases hcov with ⟨bags, hcard, hsum, hcovV, hcovE⟩
    obtain ⟨N, hN, op, hdag, hpar, hfreq1, hsumV, hcap, hnotD, readBit, merge, out, heval⟩ :=
      PEqualNP.Outside.L_lib_2890_aux.cover_to_works hn u v h T D bags hcard hsum hcovV hcovE
    exact ⟨N, hN, op, hdag, by intro i; convert hpar i,
      by intro z; convert hfreq1 z, by convert hsumV,
      by intro e; convert hcap e, by intro e he; convert hnotD e he,
      readBit, merge, out, heval⟩
