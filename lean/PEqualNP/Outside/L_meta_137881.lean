import PEqualNP.Defs

/- The false-side signature description is adapted from Caliko06's checked
   L_meta_138997 (open-goat/pequalnp-proofs PR #163586, Apache-2.0).
   This proof checks the possible overlaps with one unused signature. -/
namespace PEqualNP.Outside.L_meta_137881.Local

open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit

lemma gateValFuel_eq {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (m : ℕ) (i : Fin C.size), i.val = m →
    ∀ (d1 d2 : ℕ), i.val < d1 → i.val < d2 →
    C.gateValFuel U d1 i = C.gateValFuel U d2 i := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i him d1 d2 hd1 hd2
    cases d1 with
    | zero => omega
    | succ d1' =>
      cases d2 with
      | zero => omega
      | succ d2' =>
        simp only [gateValFuel]
        have hside : ∀ (B : Finset (Fin n)) (F : Finset (Fin C.size)),
            sideTrue U B F i (C.gateValFuel U d1') = sideTrue U B F i (C.gateValFuel U d2') := by
          intro B F
          simp only [sideTrue]
          congr 1
          apply propext
          constructor <;> rintro (h | ⟨j, hjF, hji, hval⟩)
          · exact Or.inl h
          · refine Or.inr ⟨j, hjF, hji, ?_⟩
            have hji' : j.val < i.val := hji
            have hlt : j.val < m := by omega
            rwa [← ih j.val hlt j rfl d1' d2' (by omega) (by omega)]
          · exact Or.inl h
          · refine Or.inr ⟨j, hjF, hji, ?_⟩
            have hji' : j.val < i.val := hji
            have hlt : j.val < m := by omega
            rwa [ih j.val hlt j rfl d1' d2' (by omega) (by omega)]
        rw [hside, hside]

lemma gateVal_unfold {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i =
      (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
       sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  unfold gateVal
  obtain ⟨d, hd⟩ : ∃ d, C.size = d + 1 := ⟨C.size - 1, by have := i.isLt; omega⟩
  conv_lhs => rw [hd]
  simp only [gateValFuel]
  have hside : ∀ (B : Finset (Fin n)) (F : Finset (Fin C.size)),
      sideTrue U B F i (C.gateValFuel U d) = sideTrue U B F i (C.gateValFuel U C.size) := by
    intro B F
    simp only [sideTrue]
    congr 1
    apply propext
    constructor <;> rintro (h | ⟨j, hjF, hji, hval⟩)
    · exact Or.inl h
    · refine Or.inr ⟨j, hjF, hji, ?_⟩
      have hji' : j.val < i.val := hji
      have hi' : i.val < C.size := i.isLt
      rwa [← gateValFuel_eq C U j.val j rfl d C.size (by omega) j.isLt]
    · exact Or.inl h
    · refine Or.inr ⟨j, hjF, hji, ?_⟩
      have hji' : j.val < i.val := hji
      have hi' : i.val < C.size := i.isLt
      rwa [gateValFuel_eq C U j.val j rfl d C.size (by omega) j.isLt]
  rw [hside, hside]

def sideOf {n : ℕ} (C : AndCountCircuit n) (f : Fin C.size → Bool) (i : Fin C.size) :
    Finset (Fin n) × Finset (Fin C.size) :=
  if f i then (C.rightVars i, C.rightGates i) else (C.leftVars i, C.leftGates i)

inductive Active {n : ℕ} (C : AndCountCircuit n) (f : Fin C.size → Bool) : Fin C.size → Prop
  | out {i : Fin C.size} : i ∈ C.outGates → Active C f i
  | step {i j : Fin C.size} : Active C f i → j ∈ (sideOf C f i).2 → j < i → Active C f j

def signature {n : ℕ} (C : AndCountCircuit n) (I : Finset (Fin n)) (i : Fin C.size) : Bool :=
  sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I)

lemma signature_description {n : ℕ} (C : AndCountCircuit n)
    (M : Finset (Finset (Fin n)))
    (hcov : ∀ v : Fin n, ∃ I ∈ M, v ∈ I)
    (heval : ∀ I ∈ M, C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true) :
    ∀ I ∈ M, ∀ v : Fin n,
      v ∉ I ↔ ∃ i : Fin C.size, Active C (signature C I) i ∧ v ∈ (sideOf C (signature C I) i).1 := by
  have houtVars : ∀ v : Fin n, v ∉ C.outVars := by
    intro v hv
    obtain ⟨I, hIM, hvI⟩ := hcov v
    have hfalse := (heval I hIM).1
    simp only [AndCountCircuit.eval, decide_eq_false_iff_not, not_or] at hfalse
    exact hfalse.1 ⟨v, hv, hvI⟩
  let sig : Finset (Fin n) → (Fin C.size → Bool) := fun I i =>
    sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I)
  have hchar : ∀ I ∈ M, ∀ v : Fin n,
      v ∉ I ↔ ∃ i : Fin C.size, Active C (sig I) i ∧ v ∈ (sideOf C (sig I) i).1 := by
    intro I hIM
    have hIfalse := (heval I hIM).1
    have hItrue := (heval I hIM).2
    have hact_false : ∀ i, Active C (sig I) i →
        C.gateVal I i = false ∧
        sideTrue I (sideOf C (sig I) i).1 (sideOf C (sig I) i).2 i (C.gateVal I) = false := by
      have hgate_side : ∀ i, C.gateVal I i = false →
          sideTrue I (sideOf C (sig I) i).1 (sideOf C (sig I) i).2 i (C.gateVal I) = false := by
        intro i hgi
        have hunf := gateVal_unfold C I i
        rw [hgi] at hunf
        by_cases hl : sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I) = true
        · simp only [sideOf, sig, hl, ite_true]
          rw [hl, Bool.true_and] at hunf
          exact hunf.symm
        · have hlf : sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I) = false :=
            Bool.eq_false_iff.mpr hl
          simp only [sideOf, sig, hlf, Bool.false_eq_true, ite_false]
      intro i hact
      induction hact with
      | @out i' hi =>
        have hgi : C.gateVal I i' = false := by
          simp only [AndCountCircuit.eval, decide_eq_false_iff_not, not_or, not_exists] at hIfalse
          cases hv : C.gateVal I i' with
          | false => rfl
          | true => exact absurd ⟨hi, hv⟩ (hIfalse.2 i')
        exact ⟨hgi, hgate_side i' hgi⟩
      | @step i' j' hact hj hji ih =>
        have hgj : C.gateVal I j' = false := by
          have hs := ih.2
          simp only [sideTrue, decide_eq_false_iff_not, not_or, not_exists] at hs
          cases hv : C.gateVal I j' with
          | false => rfl
          | true => exact absurd ⟨hj, hji, hv⟩ (hs.2 j')
        exact ⟨hgj, hgate_side j' hgj⟩
    intro v
    constructor
    · intro hvI
      by_contra hno
      push Not at hno
      have hzero : ∀ (m : ℕ) (i : Fin C.size), i.val = m → Active C (sig I) i →
          C.gateVal (insert v I) i = false := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro i him hact
          have hside0 : sideTrue (insert v I) (sideOf C (sig I) i).1 (sideOf C (sig I) i).2 i
              (C.gateVal (insert v I)) = false := by
            simp only [sideTrue, decide_eq_false_iff_not, not_or]
            refine ⟨?_, ?_⟩
            · rintro ⟨w, hwB, hwU⟩
              rcases Finset.mem_insert.mp hwU with rfl | hwI
              · exact hno i hact hwB
              · have hs := (hact_false i hact).2
                simp only [sideTrue, decide_eq_false_iff_not, not_or] at hs
                exact hs.1 ⟨w, hwB, hwI⟩
            · rintro ⟨j, hjF, hji, hval⟩
              have hji' : j.val < i.val := hji
              have hlt : j.val < m := by omega
              have hj0 := ih j.val hlt j rfl (Active.step hact hjF hji)
              rw [hj0] at hval
              exact Bool.false_ne_true hval
          rw [gateVal_unfold]
          by_cases hfi : sig I i = true
          · simp only [sideOf, hfi, ite_true] at hside0
            rw [hside0, Bool.and_false]
          · have hfif : sig I i = false := Bool.eq_false_iff.mpr hfi
            simp only [sideOf, hfif, Bool.false_eq_true, ite_false] at hside0
            rw [hside0, Bool.false_and]
      have hev := hItrue v hvI
      simp only [AndCountCircuit.eval, decide_eq_true_eq] at hev
      rcases hev with ⟨w, hw, _⟩ | ⟨j, hj, hval⟩
      · exact houtVars w hw
      · have hj0 := hzero j.val j rfl (Active.out hj)
        rw [hj0] at hval
        exact Bool.false_ne_true hval
    · rintro ⟨i, hact, hvi⟩ hvI
      have hs := (hact_false i hact).2
      simp only [sideTrue, decide_eq_false_iff_not, not_or] at hs
      exact hs.1 ⟨v, hvi, hvI⟩
  exact hchar

private theorem active_agree {n : ℕ} (C : AndCountCircuit n) (f g : Fin C.size → Bool)
    (agree : ∀ i, Active C f i → f i = g i) (i : Fin C.size) :
    Active C f i ↔ Active C g i := by
  constructor
  · intro h
    induction h with
    | out hi => exact Active.out hi
    | @step p q hp hq hlt ih =>
      exact Active.step ih (by simpa only [sideOf, agree p hp] using hq) hlt
  · intro h
    induction h with
    | out hi => exact Active.out hi
    | @step p q hp hq hlt ih =>
      exact Active.step ih (by simpa only [sideOf, ← agree p ih] using hq) hlt


private abbrev Profile3 := Fin 3 → Bool

private def flip3 (f : Profile3) (i : Fin 3) : Profile3 := fun j =>
  if j = i then !(f j) else f j

private theorem flip3_ne (f : Profile3) (i : Fin 3) : flip3 f i ≠ f := by
  intro h
  have t := congrFun h i
  cases e : f i <;> simp [flip3, e] at t

private theorem flip3_twice (f : Profile3) (i : Fin 3) : flip3 (flip3 f i) i = f := by
  funext j
  by_cases h : j = i <;> simp [flip3,h]

private theorem flip3_index_inj (f : Profile3) : Function.Injective (flip3 f) := by
  intro i j h
  by_contra e
  have t := congrFun h i
  cases he : f i <;> simp [flip3, e, he] at t

private def membershipPattern (p : Profile3) (d : Option (Fin 3)) (l r : Profile3) : Finset Profile3 :=
  (Finset.univ.erase p).filter fun f =>
    ∀ i : Fin 3, (d = some i ∧ f = flip3 p i) ∨ (if f i then r i else l i) = true

private def threePatterns (p : Profile3) (d : Option (Fin 3)) : Finset (Finset Profile3) :=
  ((Finset.univ : Finset Profile3).product Finset.univ |>.image
    (fun z => membershipPattern p d z.1 z.2)).filter (fun s => s.card = 3)

private def profileIndex (f : Profile3) : Fin 8 :=
  ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0), by
    cases f 0 <;> cases f 1 <;> cases f 2 <;> decide⟩

private def profileOf (i : Fin 8) : Profile3 := fun j => i.val.testBit j.val

private theorem profileOf_index : ∀ f, profileOf (profileIndex f) = f := by decide +kernel
private theorem index_profileOf : ∀ f, profileIndex (profileOf f) = f := by decide +kernel

private def profileIso : Profile3 ≃ Fin 8 :=
  ⟨profileIndex, profileOf, profileOf_index, index_profileOf⟩

private theorem profileIndex_inj (a b : Profile3) : profileIndex a = profileIndex b ↔ a = b :=
  profileIso.injective.eq_iff

private def numberedPattern (p : Fin 8) (d : Option (Fin 3)) (l r : Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter fun f => f ≠ p ∧ ∀ i : Fin 3,
    (d = some i ∧ f = profileIndex (flip3 (profileOf p) i)) ∨
    (if profileOf f i then profileOf r i else profileOf l i) = true

private theorem map_pattern (p : Profile3) (d : Option (Fin 3)) (l r : Profile3) :
    (membershipPattern p d l r).map profileIso.toEmbedding =
      numberedPattern (profileIndex p) d (profileIndex l) (profileIndex r) := by
  ext f
  obtain ⟨s,rfl⟩ := profileIso.surjective f
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  change s ∈ membershipPattern p d l r ↔
    profileIndex s ∈ numberedPattern (profileIndex p) d (profileIndex l) (profileIndex r)
  simp [membershipPattern, numberedPattern, profileOf_index, profileIndex_inj]

private def halfPattern (p : Fin 8) (i : Fin 3) : Finset (Fin 8) :=
  Finset.univ.filter fun f => f ≠ p ∧ profileOf f i = profileOf p i

private def PatternOK (p : Fin 8) : Prop :=
  ∀ (d : Option (Fin 3)) (l r : Fin 8), (numberedPattern p d l r).card = 3 →
    ∃ i : Fin 3, numberedPattern p d l r = halfPattern p i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem shard0 : PatternOK 0 := by
  unfold PatternOK
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem shard1 : PatternOK 1 := by
  unfold PatternOK
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem shard2 : PatternOK 2 := by
  unfold PatternOK
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem shard3 : PatternOK 3 := by
  unfold PatternOK
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem shard4 : PatternOK 4 := by
  unfold PatternOK
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem shard5 : PatternOK 5 := by
  unfold PatternOK
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem shard6 : PatternOK 6 := by
  unfold PatternOK
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem shard7 : PatternOK 7 := by
  unfold PatternOK
  decide +kernel

private theorem numbered_three (p : Fin 8) : PatternOK p := by
  fin_cases p
  · exact shard0
  · exact shard1
  · exact shard2
  · exact shard3
  · exact shard4
  · exact shard5
  · exact shard6
  · exact shard7

private theorem half_overlap : ∀ (p : Fin 8) (i j : Fin 3), i ≠ j →
    (halfPattern p i ∩ halfPattern p j).card = 1 := by decide +kernel

private theorem threePatterns_intersect (p : Profile3) (d : Option (Fin 3))
    (A) (hA : A ∈ threePatterns p d) (B) (hB : B ∈ threePatterns p d)
    (diff : A ≠ B) : (A ∩ B).card = 1 := by
  obtain ⟨ha,hac⟩ := Finset.mem_filter.mp hA
  obtain ⟨hb,hbc⟩ := Finset.mem_filter.mp hB
  obtain ⟨⟨al,ar⟩,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨⟨bl,br⟩,_,rfl⟩ := Finset.mem_image.mp hb
  have ha3 : (numberedPattern (profileIndex p) d (profileIndex al) (profileIndex ar)).card = 3 := by
    rwa [←map_pattern, Finset.card_map]
  have hb3 : (numberedPattern (profileIndex p) d (profileIndex bl) (profileIndex br)).card = 3 := by
    rwa [←map_pattern, Finset.card_map]
  obtain ⟨i,hi⟩ := numbered_three (profileIndex p) d (profileIndex al) (profileIndex ar) ha3
  obtain ⟨j,hj⟩ := numbered_three (profileIndex p) d (profileIndex bl) (profileIndex br) hb3
  have neq : i ≠ j := by
    intro equal
    apply diff
    apply Finset.map_injective profileIso.toEmbedding
    rw [map_pattern, map_pattern, hi, hj, equal]
  have actual := half_overlap (profileIndex p) i j neq
  rwa [←hi, ←hj, ←map_pattern, ←map_pattern, ←Finset.map_inter, Finset.card_map] at actual

/-- With seven realized three-bit signatures, every inactive gate accounts for
    the one missing signature, and at most one realized state can use it. -/
theorem near_saturated_overlap {n : ℕ} (C : AndCountCircuit n)
    (M : Finset (Finset (Fin n)))
    (hcov : ∀ v : Fin n, ∃ I ∈ M, v ∈ I)
    (heval : ∀ I ∈ M, C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true)
    (hcard : M.card = 7) (hsize : C.size ≤ 3) (v w : Fin n)
    (hv : (M.filter fun I => v ∈ I).card = 3) (hw : (M.filter fun I => w ∈ I).card = 3)
    (hdiff : (M.filter fun I => v ∈ I) ≠ (M.filter fun I => w ∈ I)) :
    (M.filter fun I => v ∈ I ∧ w ∈ I).card = 1 := by
  classical
  let sig := signature C
  have descr := signature_description C M hcov heval
  have injSig : Set.InjOn sig (M : Set (Finset (Fin n))) := by
    intro I hI J hJ e
    ext x
    apply not_iff_not.mp
    rw [descr I hI x, descr J hJ x]
    change (∃ i : Fin C.size, Active C (sig I) i ∧ x ∈ (sideOf C (sig I) i).1) ↔ _
    rw [e]
  have cap : M.card ≤ 2 ^ C.size := by
    simpa [Fintype.card_bool, Fintype.card_fin] using
      (Finset.card_le_card_of_injOn sig (t := (Finset.univ : Finset (Fin C.size → Bool)))
        (fun _ _ => Finset.mem_univ _) injSig)
  have eqsize : 3 = C.size := by
    by_contra e
    have hle : C.size ≤ 2 := by omega
    have hp : (2 : ℕ) ^ C.size ≤ 2^2 := Nat.pow_le_pow_right (by omega) hle
    omega
  let e : Fin 3 ≃ Fin C.size := finCongr eqsize
  let read (f : Profile3) : Fin C.size → Bool := fun i => f (e.symm i)
  let q (I : Finset (Fin n)) : Profile3 := fun i => sig I (e i)
  have read_q (I : Finset (Fin n)) : read (q I) = sig I := by
    funext j
    simp [read,q]
  let Explains (f : Profile3) (I : Finset (Fin n)) := ∀ x : Fin n,
    x ∉ I ↔ ∃ j : Fin C.size, Active C (read f) j ∧ x ∈ (sideOf C (read f) j).1
  have real (I) (hI : I ∈ M) : Explains (q I) I := by
    intro x
    simpa only [read_q] using descr I hI x
  have determines (f : Profile3) {I J} (a : Explains f I) (b : Explains f J) : I = J := by
    ext x
    exact not_iff_not.mp ((a x).trans (b x).symm)
  have inj : Set.InjOn q (M : Set (Finset (Fin n))) := by
    intro I hI J hJ he
    exact determines (q I) (real I hI) (by rw [he]; exact real J hJ)
  let used := M.image q
  have used7 : used.card = 7 := (Finset.card_image_of_injOn inj).trans hcard
  have other1 : ((Finset.univ : Finset Profile3) \ used).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), used7, Finset.card_univ]
    simp [Profile3, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp other1
  have missing (f : Profile3) : f ∉ used ↔ f = p := by
    have h : f ∈ ((Finset.univ : Finset Profile3) \ used) ↔ f ∈ ({p} : Finset Profile3) := by rw [hp]
    simpa using h
  have flip_reason (I) (hI : I ∈ M) (i : Fin 3)
      (hi : ¬ Active C (read (q I)) (e i)) : q I = flip3 p i ∧ Explains p I := by
    let f := q I
    let g := flip3 f i
    have agree (j : Fin C.size) (hj : Active C (read f) j) : read f j = read g j := by
      have neq : e.symm j ≠ i := by
        intro he
        have ej : j = e i := by simpa using congrArg e he
        exact hi (ej ▸ hj)
      simp [read,g,flip3,neq]
    have why : Explains g I := by
      intro x
      rw [real I hI x]
      constructor
      · rintro ⟨j,hj,hx⟩
        change x ∈ (sideOf C (read f) j).1 at hx
        exact ⟨j, (active_agree C (read f) (read g) agree j).mp hj,
          by simpa only [sideOf, agree j hj] using hx⟩
      · rintro ⟨j,hj,hx⟩
        have hf := (active_agree C (read f) (read g) agree j).mpr hj
        refine ⟨j,hf,?_⟩
        change x ∈ (sideOf C (read f) j).1
        simpa only [sideOf, ← agree j hf] using hx
    have absence : g ∉ used := by
      intro hg
      obtain ⟨J,hJ,eJ⟩ := Finset.mem_image.mp hg
      have ij : I = J := determines g why (by rw [← eJ]; exact real J hJ)
      exact flip3_ne f i (eJ.symm.trans (congrArg q ij).symm)
    have eg : g = p := (missing g).mp absence
    refine ⟨?_, eg ▸ why⟩
    rw [←eg]
    exact (flip3_twice f i).symm
  obtain ⟨d,hd⟩ : ∃ d : Option (Fin 3), ∀ I ∈ M, ∀ i : Fin 3,
      (¬ Active C (read (q I)) (e i)) ↔ d = some i ∧ q I = flip3 p i := by
    by_cases h : ∃ J ∈ M, ∃ j : Fin 3, ¬ Active C (read (q J)) (e j)
    · obtain ⟨J,hJ,j,hj⟩ := h
      have rJ := flip_reason J hJ j hj
      refine ⟨some j, ?_⟩
      intro I hI i
      constructor
      · intro hi
        have rI := flip_reason I hI i hi
        have eIJ := determines p rI.2 rJ.2
        have eji : j = i := flip3_index_inj p (rJ.1.symm.trans ((congrArg q eIJ).symm.trans rI.1))
        exact ⟨congrArg some eji,rI.1⟩
      · rintro ⟨eji,eI⟩
        have eq : j = i := Option.some.inj eji
        subst i
        have eIJ := inj hI hJ (eI.trans rJ.1.symm)
        simpa only [eIJ] using hj
    · refine ⟨none, ?_⟩
      intro I hI i
      constructor
      · intro hi
        exact (h ⟨I,hI,i,hi⟩).elim
      · rintro ⟨he,_⟩
        cases he
  let l (x : Fin n) : Profile3 := fun i => decide (x ∉ C.leftVars (e i))
  let r (x : Fin n) : Profile3 := fun i => decide (x ∉ C.rightVars (e i))
  have side (x : Fin n) (f : Profile3) (i : Fin 3) :
      (if f i then r x i else l x i) = true ↔ x ∉ (sideOf C (read f) (e i)).1 := by
    cases h : f i <;> simp [h, l, r, sideOf, read]
  have row (x : Fin n) (I) (hI : I ∈ M) : x ∈ I ↔
      ∀ i : Fin 3, (d = some i ∧ q I = flip3 p i) ∨ (if q I i then r x i else l x i) = true := by
    constructor
    · intro hx i
      by_cases ha : Active C (read (q I)) (e i)
      · exact Or.inr ((side x (q I) i).mpr (fun hm => ((real I hI x).mpr ⟨e i,ha,hm⟩) hx))
      · exact Or.inl ((hd I hI i).mp ha)
    · intro hr
      by_contra hm
      obtain ⟨j,hj,hx⟩ := (real I hI x).mp hm
      let i := e.symm j
      have ei : e i = j := e.apply_symm_apply j
      rcases hr i with hi | hi
      · exact ((hd I hI i).mpr hi) (ei.symm ▸ hj)
      · exact (side x (q I) i).mp hi (ei.symm ▸ hx)
  have region (x : Fin n) : (M.filter fun I => x ∈ I).image q = membershipPattern p d (l x) (r x) := by
    ext f
    simp only [Finset.mem_image, Finset.mem_filter, membershipPattern, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨I,⟨hI,hx⟩,rfl⟩
      refine ⟨?_, (row x I hI).mp hx⟩
      exact fun he => ((missing _).mpr he) (Finset.mem_image.mpr ⟨I,hI,rfl⟩)
    · rintro ⟨hf,hr⟩
      have fU : f ∈ used := by
        by_contra hh
        exact hf ((missing f).mp hh)
      obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp fU
      exact ⟨I,⟨hI,(row x I hI).mpr hr⟩,rfl⟩
  have subinj (P : Finset (Fin n) → Prop) [DecidablePred P] :
      Set.InjOn q (M.filter P : Set (Finset (Fin n))) := by
    intro I hI J hJ
    exact inj (Finset.mem_filter.mp hI).1 (Finset.mem_filter.mp hJ).1
  have listed (x : Fin n) (hx : (M.filter fun I => x ∈ I).card = 3) :
      (M.filter fun I => x ∈ I).image q ∈ threePatterns p d := by
    rw [region x]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(l x,r x), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,rfl⟩, ?_⟩
    rw [← region x, Finset.card_image_of_injOn (subinj _), hx]
  have diff : (M.filter fun I => v ∈ I).image q ≠ (M.filter fun I => w ∈ I).image q := by
    intro he
    apply hdiff
    ext I
    constructor
    · intro hi
      have h : q I ∈ (M.filter fun J => v ∈ J).image q := Finset.mem_image.mpr ⟨I,hi,rfl⟩
      rw [he] at h
      obtain ⟨J,hj,ej⟩ := Finset.mem_image.mp h
      have eJI := inj (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hi).1 ej
      exact eJI ▸ hj
    · intro hi
      have h : q I ∈ (M.filter fun J => w ∈ J).image q := Finset.mem_image.mpr ⟨I,hi,rfl⟩
      rw [←he] at h
      obtain ⟨J,hj,ej⟩ := Finset.mem_image.mp h
      have eJI := inj (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hi).1 ej
      exact eJI ▸ hj
  have intersection : (M.filter fun I => v ∈ I ∧ w ∈ I).image q =
      (M.filter fun I => v ∈ I).image q ∩ (M.filter fun I => w ∈ I).image q := by
    ext f
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨I,⟨hI,hV,hW⟩,rfl⟩
      exact ⟨⟨I,⟨hI,hV⟩,rfl⟩,⟨I,⟨hI,hW⟩,rfl⟩⟩
    · rintro ⟨⟨I,⟨hI,hV⟩,eI⟩,⟨J,⟨hJ,hW⟩,eJ⟩⟩
      have eJI := inj hJ hI (eJ.trans eI.symm)
      exact ⟨I,⟨hI,hV,eJI ▸ hW⟩,eI⟩
  have h := threePatterns_intersect p d _ (listed v hv) _ (listed w hw) diff
  rwa [←intersection, Finset.card_image_of_injOn (subinj _)] at h

theorem near_no_overlap {n : ℕ} (adj : Fin n → Fin n → Prop)
    (M : Finset (Finset (Fin n))) (v w : Fin n)
    (hmis : ∀ I ∈ M, (∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin n, u ∉ I → ∃ a ∈ I, adj u a))
    (hcov : ∀ x : Fin n, ∃ I ∈ M, x ∈ I)
    (hcard : M.card = 7)
    (hv : (M.filter fun I => v ∈ I).card = 3) (hw : (M.filter fun I => w ∈ I).card = 3)
    (hdiff : (M.filter fun I => v ∈ I) ≠ (M.filter fun I => w ∈ I))
    (hbad : (M.filter fun I => v ∈ I ∧ w ∈ I).card ≠ 1) :
    ¬ ∃ C : AndCountCircuit n, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin n),
      ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin n, u ∉ I → ∃ a ∈ I, adj u a)) →
      C.eval I = false ∧ ∀ u : Fin n, u ∉ I → C.eval (insert u I) = true := by
  rintro ⟨C, _, hCsize, hC⟩
  exact hbad (near_saturated_overlap C M hcov (fun I hI => hC I (hmis I hI)) hcard hCsize v w hv hw hdiff)

end PEqualNP.Outside.L_meta_137881.Local

set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_meta_137881 :
  ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  exact PEqualNP.Outside.L_meta_137881.Local.near_no_overlap (n := 8) (fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6))
    ({{0, 1, 2}, {0, 2, 4}, {1, 2, 5}, {1, 3, 5}, {3, 6}, {4, 6}, {0, 7}} : Finset (Finset (Fin 8))) 0 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
