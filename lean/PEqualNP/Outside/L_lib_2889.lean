import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_2889_aux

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
  have hSn_split : Sn.card = A.card + B.card := (Finset.card_sdiff_add_card_eq_card hA_sub).symm.trans (Nat.add_comm _ _)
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
    have hA'_pow : A' ∈ Sn.powerset := Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset x A) hA_sub)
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
    have hA'_pow : A' ∈ Sn.powerset := Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hxB).1, hA_sub⟩)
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
      simp only [Finset.mem_filter, Finset.mem_product]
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

end PEqualNP.Outside.L_lib_2889_aux

theorem PEqualNP.Outside.L_lib_2889 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n q : ℕ, 0 < n →
  let V := Fin n
  let E := Fin q
  ∀ u v : E → V,
  let K := V ⊕ E
  ∀ w N : ℕ, 0 < N →
  let Z := Fin (2^w)
  ∀ op : Fin N → K ⊕ (Fin N × Fin N),
    (∀ j a b, op j = Sum.inr (a,b) → a.val < j.val ∧ b.val < j.val) →
    (∀ z : K, ∃ i, op i = Sum.inl z) →
    (∃ (readBit : Fin N → Bool → Z) (merge : Fin N → Z → Z → Z) (out : Z → Bool),
        ∀ bits : K → Bool, ∃ val : Fin N → Z,
          (∀ j, val j = (op j).elim (fun z => readBit j (bits z))
            (fun p => merge j (val p.1) (val p.2))) ∧
          ∀ j, j.val+1=N → (out (val j) = true ↔ ∀ e : E, bits (Sum.inr e) = true →
            bits (Sum.inl (u e)) = false ∧ bits (Sum.inl (v e)) = false)) →
    ∀ A : Finset (Fin N),
      let boundary := Finset.univ.filter (fun i : Fin N => ∃ j a b,
        op j = Sum.inr (a,b) ∧ (i=a ∨ i=b) ∧ (i ∈ A ↔ j ∉ A))
      let inside := fun e : E => ∀ i, op i = Sum.inl (Sum.inr e) → i ∈ A
      let outside := fun x : V => ∀ i, op i = Sum.inl (Sum.inl x) → i ∉ A
      (Finset.univ.filter (fun x : V => outside x ∧
        ∃ e : E, inside e ∧ (x = u e ∨ x = v e))).card ≤ 2*w*boundary.card) := by
  classical
  intro n q hn V E u v K w N hN Z op hdag _ hcirc A boundary inside outside
  rcases hcirc with ⟨readBit, merge, out, heval⟩
  let S : Finset V := Finset.univ.filter (fun x : V => outside x ∧ ∃ e : E, inside e ∧ (x = u e ∨ x = v e))
  have hS_goal : (Finset.univ.filter (fun x : V => outside x ∧ ∃ e : E, inside e ∧ (x = u e ∨ x = v e))).card = S.card := by
    congr
  obtain ⟨I, hIS, hS_le, hIpriv⟩ := PEqualNP.Outside.L_lib_2889_aux.exists_half_private u v inside S (by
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
    let valS : Fin N → Z := fun j => if j ∈ A then eval (bitsOf U2 U2) j else eval (bitsOf U1 U1) j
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
  convert hS_final using 1
  congr
