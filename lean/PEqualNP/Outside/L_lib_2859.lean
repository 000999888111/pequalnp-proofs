import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2859

abbrev I := Fin 4
abbrev B := Finset (I × I)

def rook (D : B) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b

noncomputable def cntClass (D : B) (z : I × I) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter
    (fun π : Equiv.Perm I => π z.1 = z.2 ∧ ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card

def perms24 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1), (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0), (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0), (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

def permInvList : List (Fin 24) :=
  [0, 1, 2, 4, 3, 5, 6, 7, 12, 18, 13, 19, 8, 10, 14, 20, 16, 22, 9, 11, 15, 21, 17, 23]

def permInv (i : Fin 24) : Fin 24 :=
  permInvList.getD i.val 0

def permFun (i : Fin 24) (x : I) : I :=
  let t := perms24.getD i.val (0, 1, 2, 3)
  if x.val = 0 then t.1
  else if x.val = 1 then t.2.1
  else if x.val = 2 then t.2.2.1
  else t.2.2.2

lemma permFun_left_inv (i : Fin 24) (x : I) : permFun (permInv i) (permFun i x) = x := by
  revert i x; decide +kernel

lemma permFun_right_inv (i : Fin 24) (x : I) : permFun i (permFun (permInv i) x) = x := by
  revert i x; decide +kernel

def permOf (i : Fin 24) : Equiv.Perm I where
  toFun := permFun i
  invFun := permFun (permInv i)
  left_inv := permFun_left_inv i
  right_inv := permFun_right_inv i

lemma permOf_injective : Function.Injective permOf := by
  intro i j h
  have hfun : ∀ x : I, permFun i x = permFun j x := fun x => congrArg (fun e : Equiv.Perm I => e x) h
  have hcheck : ∀ a b : Fin 24, (∀ x : I, permFun a x = permFun b x) → a = b := by decide +kernel
  exact hcheck i j hfun

lemma permOf_apply (i : Fin 24) (x : I) : permOf i x = permFun i x := rfl

lemma permOf_symm_apply (i : Fin 24) (x : I) : (permOf i).symm x = permFun (permInv i) x := rfl

lemma permOf_bijective : Function.Bijective permOf := by
  refine (Fintype.bijective_iff_injective_and_card permOf).mpr ⟨permOf_injective, ?_⟩
  simp [Fintype.card_perm, Nat.factorial]

def codeCol (code : Nat) (r : I) : Nat :=
  (code / (5 ^ r.val)) % 5

def isRookCode (code : Nat) : Bool :=
  decide (code < 625) &&
    (List.finRange 4).all (fun r1 =>
      (List.finRange 4).all (fun r2 =>
        decide (r1 = r2 ∨ codeCol code r1 = 4 ∨ codeCol code r1 ≠ codeCol code r2)))

def toBoard (code : Nat) : B :=
  Finset.univ.filter (fun z : I × I => codeCol code z.1 = z.2.val)

lemma mem_toBoard (code : Nat) (z : I × I) : z ∈ toBoard code ↔ codeCol code z.1 = z.2.val := by
  simp [toBoard]

lemma toBoard_rook (code : Nat) (h : isRookCode code = true) : rook (toBoard code) := by
  intro a ha b hb hor
  rw [mem_toBoard] at ha hb
  have hall := (Bool.and_eq_true _ _).mp h |>.2
  have hneq : ∀ r1 r2 : I, r1 = r2 ∨ codeCol code r1 = 4 ∨ codeCol code r1 ≠ codeCol code r2 := by
    intro r1 r2
    have h1 := List.all_eq_true.mp hall r1 (List.mem_finRange r1)
    have h2 := List.all_eq_true.mp h1 r2 (List.mem_finRange r2)
    exact of_decide_eq_true h2
  rcases hor with hr | hc
  · apply Prod.ext hr
    apply Fin.ext
    rw [← ha, ← hb, hr]
  · have h1 : a.1 = b.1 := by
      rcases hneq a.1 b.1 with heq | h4 | hne
      · exact heq
      · omega
      · exfalso; apply hne; rw [ha, hb, hc]
    exact Prod.ext h1 hc

lemma toBoard_inj (c1 c2 : Nat) (h1 : c1 < 625) (h2 : c2 < 625) (heq : toBoard c1 = toBoard c2) : c1 = c2 := by
  have hcol : ∀ r : I, codeCol c1 r = codeCol c2 r := by
    intro r
    have h1lt : codeCol c1 r < 5 := Nat.mod_lt _ (by omega)
    have h2lt : codeCol c2 r < 5 := Nat.mod_lt _ (by omega)
    by_cases hc1 : codeCol c1 r < 4
    · have hmem : (r, ⟨codeCol c1 r, hc1⟩) ∈ toBoard c1 := (mem_toBoard c1 _).mpr rfl
      rw [heq, mem_toBoard] at hmem
      exact hmem.symm
    · by_cases hc2 : codeCol c2 r < 4
      · have hmem : (r, ⟨codeCol c2 r, hc2⟩) ∈ toBoard c2 := (mem_toBoard c2 _).mpr rfl
        rw [← heq, mem_toBoard] at hmem
        exact hmem
      · omega
  have d0 : c1 / 1 % 5 = c2 / 1 % 5 := hcol 0
  have d1 : c1 / 5 % 5 = c2 / 5 % 5 := hcol 1
  have d2 : c1 / 25 % 5 = c2 / 25 % 5 := hcol 2
  have d3 : c1 / 125 % 5 = c2 / 125 % 5 := hcol 3
  omega

def actCell (pr pc : Fin 24) (tr : Bool) (z : I × I) : I × I :=
  if tr then (permFun pc z.2, permFun pr z.1) else (permFun pr z.1, permFun pc z.2)

def invActCell (pr pc : Fin 24) (tr : Bool) (z : I × I) : I × I :=
  if tr then (permFun (permInv pr) z.2, permFun (permInv pc) z.1)
  else (permFun (permInv pr) z.1, permFun (permInv pc) z.2)

lemma actCell_invActCell (pr pc : Fin 24) (tr : Bool) (z : I × I) :
    actCell pr pc tr (invActCell pr pc tr z) = z := by
  cases tr <;> simp [actCell, invActCell, permFun_right_inv]

lemma invActCell_actCell (pr pc : Fin 24) (tr : Bool) (z : I × I) :
    invActCell pr pc tr (actCell pr pc tr z) = z := by
  cases tr <;> simp [actCell, invActCell, permFun_left_inv]

lemma actCell_injective (pr pc : Fin 24) (tr : Bool) : Function.Injective (actCell pr pc tr) := by
  intro a b h
  have := congrArg (invActCell pr pc tr) h
  simpa [invActCell_actCell] using this

def actBoard (pr pc : Fin 24) (tr : Bool) (D : B) : B :=
  D.image (actCell pr pc tr)

lemma cntClass_eq_std (D : B) (z : I × I) :
    cntClass D z = (Finset.univ.filter
      (fun π : Equiv.Perm I => π z.1 = z.2 ∧ ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card := by
  unfold cntClass
  congr 1
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma actBoard_cnt (pr pc : Fin 24) (tr : Bool) (D : B) (z : I × I) :
    cntClass (actBoard pr pc tr D) (actCell pr pc tr z) = cntClass D z := by
  rw [cntClass_eq_std, cntClass_eq_std]
  let ρr : Equiv.Perm I := permOf pr
  let ρc : Equiv.Perm I := permOf pc
  cases tr
  · have hcell : ∀ w : I × I, actCell pr pc false w = (ρr w.1, ρc w.2) := fun _ => rfl
    let e : Equiv.Perm I ≃ Equiv.Perm I :=
      { toFun := fun π => ρr.symm.trans (π.trans ρc)
        invFun := fun σ => ρr.trans (σ.trans ρc.symm)
        left_inv := fun π => Equiv.ext fun x => by simp
        right_inv := fun σ => Equiv.ext fun y => by simp }
    refine Finset.card_bij (fun σ _ => e.symm σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hσ.2 with ⟨hfix, havoid⟩
      rw [hcell] at hfix havoid
      refine ⟨?_, ?_⟩
      · change ρc.symm (σ (ρr z.1)) = z.2
        rw [hfix, Equiv.symm_apply_apply]
      · intro a ha hne heq
        change ρc.symm (σ (ρr a.1)) = a.2 at heq
        have hmem : (ρr a.1, ρc a.2) ∈ actBoard pr pc false D := by
          rw [actBoard, ← hcell a]; exact Finset.mem_image_of_mem _ ha
        have hne' : ρr a.1 ≠ ρr z.1 := ρr.injective.ne hne
        have hval : σ (ρr a.1) = ρc a.2 := (Equiv.symm_apply_eq ρc).mp heq
        exact havoid (ρr a.1, ρc a.2) hmem hne' hval
    · intro σ1 _ σ2 _ h; exact e.symm.injective h
    · intro π hπ
      refine ⟨e π, ?_, e.symm_apply_apply π⟩
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hπ.2 with ⟨hfix, havoid⟩
      rw [hcell]
      refine ⟨?_, ?_⟩
      · change ρc (π (ρr.symm (ρr z.1))) = ρc z.2
        rw [Equiv.symm_apply_apply, hfix]
      · intro a' ha' hne' heq'
        rw [actBoard, Finset.mem_image] at ha'
        obtain ⟨a, ha, rfl⟩ := ha'
        rw [hcell] at hne' heq'
        have hne : a.1 ≠ z.1 := fun h => hne' (congrArg ρr h)
        change ρc (π (ρr.symm (ρr a.1))) = ρc a.2 at heq'
        rw [Equiv.symm_apply_apply] at heq'
        exact havoid a ha hne (ρc.injective heq')
  · have hcell : ∀ w : I × I, actCell pr pc true w = (ρc w.2, ρr w.1) := fun _ => rfl
    let e : Equiv.Perm I ≃ Equiv.Perm I :=
      { toFun := fun π => ρc.symm.trans (π.symm.trans ρr)
        invFun := fun σ => ρr.trans (σ.symm.trans ρc.symm)
        left_inv := fun π => Equiv.ext fun x => by
          simp [Equiv.symm_trans_apply]
        right_inv := fun σ => Equiv.ext fun y => by
          simp [Equiv.symm_trans_apply] }
    refine Finset.card_bij (fun σ _ => e.symm σ) ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hσ.2 with ⟨hfix, havoid⟩
      rw [hcell] at hfix havoid
      refine ⟨?_, ?_⟩
      · change ρc.symm (σ.symm (ρr z.1)) = z.2
        have h1 : σ.symm (ρr z.1) = ρc z.2 := (Equiv.symm_apply_eq σ).mpr hfix.symm
        rw [h1, Equiv.symm_apply_apply]
      · intro a ha hne heq
        change ρc.symm (σ.symm (ρr a.1)) = a.2 at heq
        have h1 : σ.symm (ρr a.1) = ρc a.2 := (Equiv.symm_apply_eq ρc).mp heq
        have h2 : σ (ρc a.2) = ρr a.1 := ((Equiv.symm_apply_eq σ).mp h1).symm
        have hne' : ρc a.2 ≠ ρc z.2 := by
          intro hc
          have hr : ρr a.1 = ρr z.1 := h2.symm.trans ((congrArg σ hc).trans hfix)
          exact hne (ρr.injective hr)
        have hmem : (ρc a.2, ρr a.1) ∈ actBoard pr pc true D := by
          rw [actBoard, ← hcell a]; exact Finset.mem_image_of_mem _ ha
        exact havoid (ρc a.2, ρr a.1) hmem hne' h2
    · intro σ1 _ σ2 _ h; exact e.symm.injective h
    · intro π hπ
      refine ⟨e π, ?_, e.symm_apply_apply π⟩
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hπ.2 with ⟨hfix, havoid⟩
      rw [hcell]
      refine ⟨?_, ?_⟩
      · change ρr (π.symm (ρc.symm (ρc z.2))) = ρr z.1
        rw [Equiv.symm_apply_apply, (Equiv.symm_apply_eq π).mpr hfix.symm]
      · intro a' ha' hne' heq'
        rw [actBoard, Finset.mem_image] at ha'
        obtain ⟨a, ha, rfl⟩ := ha'
        rw [hcell] at hne' heq'
        change ρr (π.symm (ρc.symm (ρc a.2))) = ρr a.1 at heq'
        rw [Equiv.symm_apply_apply] at heq'
        have hpi : π a.1 = a.2 := ((Equiv.symm_apply_eq π).mp (ρr.injective heq')).symm
        have hne : a.1 ≠ z.1 := by
          intro hr
          apply hne'
          rw [← hpi, hr, hfix]
        exact havoid a ha hne hpi

def actCodeRow (pr pc : Fin 24) (tr : Bool) (code : Nat) (nr : I) : Nat :=
  if tr then
    let target := (permFun (permInv pc) nr).val
    if codeCol code 0 = target then (permFun pr 0).val
    else if codeCol code 1 = target then (permFun pr 1).val
    else if codeCol code 2 = target then (permFun pr 2).val
    else if codeCol code 3 = target then (permFun pr 3).val
    else 4
  else
    let c := codeCol code (permFun (permInv pr) nr)
    if h : c < 4 then (permFun pc ⟨c, h⟩).val else 4

def actCode (pr pc : Fin 24) (tr : Bool) (code : Nat) : Nat :=
  actCodeRow pr pc tr code 0 +
    5 * (actCodeRow pr pc tr code 1 +
      5 * (actCodeRow pr pc tr code 2 +
        5 * actCodeRow pr pc tr code 3))

lemma actCodeRow_lt5 (pr pc : Fin 24) (tr : Bool) (code : Nat) (nr : I) :
    actCodeRow pr pc tr code nr < 5 := by
  unfold actCodeRow
  cases tr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact Nat.lt_trans (permFun pc _).isLt (by omega)
    · omega
  · simp only [↓reduceIte]
    split_ifs <;> first | exact Nat.lt_trans (permFun pr _).isLt (by omega) | omega

lemma codeCol_actCode (pr pc : Fin 24) (tr : Bool) (code : Nat) (nr : I) :
    codeCol (actCode pr pc tr code) nr = actCodeRow pr pc tr code nr := by
  have h0 := actCodeRow_lt5 pr pc tr code 0
  have h1 := actCodeRow_lt5 pr pc tr code 1
  have h2 := actCodeRow_lt5 pr pc tr code 2
  have h3 := actCodeRow_lt5 pr pc tr code 3
  fin_cases nr
  · change (actCode pr pc tr code / 1) % 5 = actCodeRow pr pc tr code 0; unfold actCode; omega
  · change (actCode pr pc tr code / 5) % 5 = actCodeRow pr pc tr code 1; unfold actCode; omega
  · change (actCode pr pc tr code / 25) % 5 = actCodeRow pr pc tr code 2; unfold actCode; omega
  · change (actCode pr pc tr code / 125) % 5 = actCodeRow pr pc tr code 3; unfold actCode; omega

lemma toBoard_actCode (pr pc : Fin 24) (tr : Bool) (code : Nat) (hrook : isRookCode code = true) :
    toBoard (actCode pr pc tr code) = actBoard pr pc tr (toBoard code) := by
  have hrk := toBoard_rook code hrook
  ext ⟨nr, nc⟩
  rw [mem_toBoard, codeCol_actCode, actBoard, Finset.mem_image]
  cases tr
  · simp only [actCodeRow, actCell, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      split_ifs at h with hlt
      · refine ⟨(permFun (permInv pr) nr, ⟨codeCol code (permFun (permInv pr) nr), hlt⟩), ?_, ?_⟩
        · exact (mem_toBoard _ _).mpr rfl
        · apply Prod.ext (permFun_right_inv pr nr)
          exact Fin.ext h
      · omega
    · rintro ⟨⟨r, c⟩, hmem, heq⟩
      rw [mem_toBoard] at hmem
      have h1 : permFun pr r = nr := congrArg Prod.fst heq
      have h2 : permFun pc c = nc := congrArg Prod.snd heq
      have hr : permFun (permInv pr) nr = r := by rw [← h1, permFun_left_inv]
      rw [hr, hmem, dif_pos c.isLt]
      simpa [h2]
  · simp only [actCodeRow, actCell, ↓reduceIte]
    let target := (permFun (permInv pc) nr).val
    have huniq : ∀ r1 r2 : I, codeCol code r1 = target → codeCol code r2 = target → r1 = r2 := by
      intro r1 r2 e1 e2
      have m1 : (r1, permFun (permInv pc) nr) ∈ toBoard code := (mem_toBoard _ _).mpr e1
      have m2 : (r2, permFun (permInv pc) nr) ∈ toBoard code := (mem_toBoard _ _).mpr e2
      exact congrArg Prod.fst (hrk _ m1 _ m2 (Or.inr rfl))
    constructor
    · intro h
      split_ifs at h with e0 e1 e2 e3
      · refine ⟨(0, permFun (permInv pc) nr), (mem_toBoard _ _).mpr e0, Prod.ext (permFun_right_inv pc nr) (Fin.ext h)⟩
      · refine ⟨(1, permFun (permInv pc) nr), (mem_toBoard _ _).mpr e1, Prod.ext (permFun_right_inv pc nr) (Fin.ext h)⟩
      · refine ⟨(2, permFun (permInv pc) nr), (mem_toBoard _ _).mpr e2, Prod.ext (permFun_right_inv pc nr) (Fin.ext h)⟩
      · refine ⟨(3, permFun (permInv pc) nr), (mem_toBoard _ _).mpr e3, Prod.ext (permFun_right_inv pc nr) (Fin.ext h)⟩
      · omega
    · rintro ⟨⟨r, c⟩, hmem, heq⟩
      rw [mem_toBoard] at hmem
      have h1 : permFun pc c = nr := congrArg Prod.fst heq
      have h2 : permFun pr r = nc := congrArg Prod.snd heq
      have hc : c = permFun (permInv pc) nr := by rw [← h1, permFun_left_inv]
      have er : codeCol code r = target := by rw [hmem, hc]
      split_ifs with e0 e1 e2 e3
      · rw [← huniq r 0 er e0, h2]
      · rw [← huniq r 1 er e1, h2]
      · rw [← huniq r 2 er e2, h2]
      · rw [← huniq r 3 er e3, h2]
      · fin_cases r <;> contradiction

def fastPred (code : Nat) (z : I × I) (i : Fin 24) : Bool :=
  decide (permFun i z.1 = z.2 ∧ ∀ r : I, r ≠ z.1 → codeCol code r ≠ (permFun i r).val)

def fastCnt (code : Nat) (z : I × I) : Nat :=
  ((List.finRange 24).filter (fastPred code z)).length

lemma cntClass_toBoard_eq_fastCnt (code : Nat) (z : I × I) :
    cntClass (toBoard code) z = fastCnt code z := by
  have hbij :
      cntClass (toBoard code) z =
      (Finset.univ.filter (fun i : Fin 24 => fastPred code z i = true)).card := by
    rw [cntClass_eq_std]
    refine (Finset.card_bij (fun i _ => permOf i) ?_ ?_ ?_).symm
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      have hp : permFun i z.1 = z.2 ∧ ∀ r : I, r ≠ z.1 → codeCol code r ≠ (permFun i r).val :=
        of_decide_eq_true hi.2
      refine ⟨Finset.mem_univ _, hp.1, ?_⟩
      intro a ha hne heq
      rw [mem_toBoard] at ha
      exact hp.2 a.1 hne (ha.trans (congrArg Fin.val heq).symm)
    · intro i _ j _ h
      exact permOf_injective h
    · intro π hπ
      obtain ⟨i, rfl⟩ := permOf_bijective.2 π
      refine ⟨i, ?_, rfl⟩
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, decide_eq_true ⟨hπ.2.1, ?_⟩⟩
      intro r hne heq
      have hmem : (r, permFun i r) ∈ toBoard code := (mem_toBoard _ _).mpr heq
      exact hπ.2.2 (r, permFun i r) hmem hne rfl
  rw [hbij]
  unfold fastCnt
  have hnodup : ((List.finRange 24).filter (fastPred code z)).Nodup :=
    (List.nodup_finRange 24).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp [List.mem_filter, List.mem_finRange]

def cellOf (q : Fin 16) : I × I :=
  (⟨q.val / 4, by omega⟩, ⟨q.val % 4, by omega⟩)

def cellIdx (z : I × I) : Fin 16 :=
  ⟨z.1.val * 4 + z.2.val, by omega⟩

lemma cellOf_cellIdx (z : I × I) : cellOf (cellIdx z) = z := by
  rcases z with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  simp only [cellOf, cellIdx]
  ext <;> simp <;> omega

def packedCntGrid : List (List Nat) :=
  [
  [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x6da6d369b4db, 0x72371c6e44db, 0x0, 0x0, 0x6da6d34db69b, 0x0, 0x8e38dc6e469b, 0x0, 0x0, 0x72371c4db6e4, 0x8e38dc69b6e4, 0x9349266e46e4],
  [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x6da69b6d34db, 0x7236e471c4db, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x6da69b4db6d3, 0x0, 0x0, 0x91b8dc71c6d3, 0x0, 0x7236e44db71c, 0x0, 0x91b8dc6d371c, 0x9a492671c71c],
  [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x6da4db6d369b, 0x0, 0x8e36e48dc69b, 0x0, 0x6da4db69b6d3, 0x0, 0x0, 0x91b71c8dc6d3, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8e36e469b8dc, 0x91b71c6d38dc, 0x0, 0xd249268dc8dc],
  [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7234db71c6e4, 0x8e369b8dc6e4, 0x9346e49266e4, 0x0, 0x7234db6e471c, 0x0, 0x91b6d38dc71c, 0x9a471c92671c, 0x0, 0x8e369b6e48dc, 0x91b6d371c8dc, 0x0, 0xd248dc9268dc, 0x0, 0x9346e46e4926, 0x9a471c71c926, 0xd248dc8dc926, 0x0],
  [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x6d36da69b4db, 0x71c7236e44db, 0x0, 0x0, 0x6d36da4db69b, 0x0, 0x8dc8e36e469b, 0x0, 0x0, 0x71c7234db6e4, 0x8dc8e369b6e4, 0x9269346e46e4],
  [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  [0x0, 0x0, 0x0, 0x6d369b6da4db, 0x71c6e47234db, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x6d369b4db6da, 0x0, 0x0, 0x0, 0x91b8e37236da, 0x71c6e44db723, 0x0, 0x0, 0x91b8e36da723, 0x9a4934723723],
  [0x0, 0x0, 0x6d34db6da69b, 0x0, 0x8dc6e48e369b, 0x0, 0x0, 0x0, 0x0, 0x0, 0x6d34db69b6da, 0x0, 0x0, 0x0, 0x91b7238e36da, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8dc6e469b8e3, 0x0, 0x91b7236da8e3, 0x0, 0xd249348e38e3],
  [0x0, 0x0, 0x71c4db7236e4, 0x8dc69b8e36e4, 0x9266e49346e4, 0x0, 0x0, 0x0, 0x0, 0x0, 0x71c4db6e4723, 0x0, 0x0, 0x91b6da8e3723, 0x9a4723934723, 0x8dc69b6e48e3, 0x0, 0x91b6da7238e3, 0x0, 0xd248e39348e3, 0x9266e46e4934, 0x0, 0x9a4723723934, 0xd248e38e3934, 0x0],
  [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x69b6da6d34db, 0x6e472371c4db, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x69b6da4db6d3, 0x0, 0x0, 0x8dc91b71c6d3, 0x0, 0x6e47234db71c, 0x0, 0x8dc91b6d371c, 0x9269a471c71c],
  [0x0, 0x0, 0x0, 0x69b6d36da4db, 0x6e471c7234db, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x69b6d34db6da, 0x0, 0x0, 0x0, 0x8e391b7236da, 0x6e471c4db723, 0x0, 0x0, 0x8e391b6da723, 0x9349a4723723],
  [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  [0x0, 0x69b4db6da6d3, 0x0, 0x0, 0x8dc71c91b6d3, 0x69b4db6d36da, 0x0, 0x0, 0x0, 0x8e372391b6da, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8dc71c6d391b, 0x8e37236da91b, 0x0, 0x0, 0xd249a491b91b],
  [0x0, 0x6e44db72371c, 0x0, 0x8dc6d391b71c, 0x92671c9a471c, 0x6e44db71c723, 0x0, 0x0, 0x8e36da91b723, 0x9347239a4723, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8dc6d371c91b, 0x8e36da72391b, 0x0, 0x0, 0xd2491b9a491b, 0x92671c71c9a4, 0x9347237239a4, 0x0, 0xd2491b91b9a4, 0x0],
  [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x4db6da6d369b, 0x0, 0x6e48e38dc69b, 0x0, 0x4db6da69b6d3, 0x0, 0x0, 0x71c91b8dc6d3, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x6e48e369b8dc, 0x71c91b6d38dc, 0x0, 0x926d248dc8dc],
  [0x0, 0x0, 0x4db6d36da69b, 0x0, 0x6e48dc8e369b, 0x0, 0x0, 0x0, 0x0, 0x0, 0x4db6d369b6da, 0x0, 0x0, 0x0, 0x72391b8e36da, 0x0, 0x0, 0x0, 0x0, 0x0, 0x6e48dc69b8e3, 0x0, 0x72391b6da8e3, 0x0, 0x934d248e38e3],
  [0x0, 0x4db69b6da6d3, 0x0, 0x0, 0x71c8dc91b6d3, 0x4db69b6d36da, 0x0, 0x0, 0x0, 0x7238e391b6da, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x71c8dc6d391b, 0x7238e36da91b, 0x0, 0x0, 0x9a4d2491b91b],
  [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0],
  [0x0, 0x6e469b8e38dc, 0x71c6d391b8dc, 0x0, 0x9268dcd248dc, 0x6e469b8dc8e3, 0x0, 0x7236da91b8e3, 0x0, 0x9348e3d248e3, 0x71c6d38dc91b, 0x7236da8e391b, 0x0, 0x0, 0x9a491bd2491b, 0x0, 0x0, 0x0, 0x0, 0x0, 0x9268dc8dcd24, 0x9348e38e3d24, 0x9a491b91bd24, 0x0, 0x0],
  [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x4db72371c6e4, 0x69b8e38dc6e4, 0x6e49349266e4, 0x0, 0x4db7236e471c, 0x0, 0x6d391b8dc71c, 0x71c9a492671c, 0x0, 0x69b8e36e48dc, 0x6d391b71c8dc, 0x0, 0x8dcd249268dc, 0x0, 0x6e49346e4926, 0x71c9a471c926, 0x8dcd248dc926, 0x0],
  [0x0, 0x0, 0x4db71c7236e4, 0x69b8dc8e36e4, 0x6e49269346e4, 0x0, 0x0, 0x0, 0x0, 0x0, 0x4db71c6e4723, 0x0, 0x0, 0x6da91b8e3723, 0x7239a4934723, 0x69b8dc6e48e3, 0x0, 0x6da91b7238e3, 0x0, 0x8e3d249348e3, 0x6e49266e4934, 0x0, 0x7239a4723934, 0x8e3d248e3934, 0x0],
  [0x0, 0x4db6e472371c, 0x0, 0x6d38dc91b71c, 0x71c9269a471c, 0x4db6e471c723, 0x0, 0x0, 0x6da8e391b723, 0x7239349a4723, 0x0, 0x0, 0x0, 0x0, 0x0, 0x6d38dc71c91b, 0x6da8e372391b, 0x0, 0x0, 0x91bd249a491b, 0x71c92671c9a4, 0x7239347239a4, 0x0, 0x91bd2491b9a4, 0x0],
  [0x0, 0x69b6e48e38dc, 0x6d371c91b8dc, 0x0, 0x8dc926d248dc, 0x69b6e48dc8e3, 0x0, 0x6da72391b8e3, 0x0, 0x8e3934d248e3, 0x6d371c8dc91b, 0x6da7238e391b, 0x0, 0x0, 0x91b9a4d2491b, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8dc9268dcd24, 0x8e39348e3d24, 0x91b9a491bd24, 0x0, 0x0],
  [0x0, 0x6e46e4934926, 0x71c71c9a4926, 0x8dc8dcd24926, 0x0, 0x6e46e4926934, 0x0, 0x7237239a4934, 0x8e38e3d24934, 0x0, 0x71c71c9269a4, 0x7237239349a4, 0x0, 0x91b91bd249a4, 0x0, 0x8dc8dc926d24, 0x8e38e3934d24, 0x91b91b9a4d24, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
]

def tableCnt (code : Nat) (q : Fin 16) : Nat :=
  let row := packedCntGrid.getD (code / 25) []
  let w := row.getD (code % 25) 0
  (w >>> (3 * q.val)) &&& 7

def stateCodes : List (List Nat) :=
  [
  [38, 39, 42, 44, 47, 48, 49, 58, 59, 66, 69, 71, 73, 74, 82, 84, 86, 89, 96, 97, 99, 107, 108, 109, 111, 113, 114, 116, 117, 119, 121, 122, 123, 138, 139, 142, 144, 147, 148, 149, 178, 179, 190, 194, 195, 198, 199, 202, 204, 210, 214, 220, 222, 224, 227, 228, 229, 235, 238, 239, 240, 242, 244, 245, 247, 248, 258, 259, 266, 269, 271, 273, 274, 278, 279, 290, 294, 295, 298, 299, 326, 329, 330, 334, 345, 346, 349, 351, 353, 354, 355, 358, 359, 365, 366, 369, 370, 371, 373, 382, 384, 386, 389, 396, 397, 399, 402, 404, 410, 414, 420, 422, 424, 426, 429, 430, 434, 445, 446, 449, 476, 477, 479, 480, 482, 484, 485, 486, 489, 495, 496, 497, 507, 508, 509, 511, 513, 514, 516, 517, 519, 521, 522, 523, 527, 528, 529, 535, 538, 539, 540, 542, 544, 545, 547, 548, 551, 553, 554, 555, 558, 559, 565, 566, 569, 570, 571, 573, 576, 577, 579, 580, 582, 584, 585, 586, 589, 595, 596, 597, 601, 602, 603, 605, 607, 608, 610, 611, 613, 615, 616, 617],
  [42, 44, 47, 48, 49, 66, 69, 71, 73, 74, 82, 84, 86, 89, 107, 108, 109, 111, 113, 114, 142, 144, 147, 148, 149, 190, 194, 195, 198, 199, 202, 204, 210, 214, 227, 228, 229, 235, 238, 239, 266, 269, 271, 273, 274, 290, 294, 295, 298, 299, 326, 329, 330, 334, 351, 353, 354, 355, 358, 359, 382, 384, 386, 389, 402, 404, 410, 414, 426, 429, 430, 434, 507, 508, 509, 511, 513, 514, 527, 528, 529, 535, 538, 539, 551, 553, 554, 555, 558, 559],
  [47, 48, 49, 66, 69, 86, 89, 107, 108, 109, 147, 148, 149, 190, 194, 210, 214, 227, 228, 229, 266, 269, 290, 294, 326, 329, 330, 334, 386, 389, 410, 414, 426, 429, 430, 434, 507, 508, 509, 527, 528, 529],
  [42, 44, 47, 49, 66, 71, 73, 82, 84, 89, 108, 111, 113, 142, 144, 147, 149, 190, 195, 198, 202, 204, 214, 228, 235, 238, 266, 271, 273, 290, 295, 298, 326, 330, 382, 384, 389, 402, 404, 414, 426, 430, 508, 511, 513, 528, 535, 538],
  [44, 48, 49, 69, 73, 74, 144, 148, 149, 194, 198, 199, 269, 273, 274, 294, 298, 299],
  [47, 48, 66, 69, 86, 89, 107, 108, 147, 148, 190, 210, 266, 269, 290, 326, 329, 334, 386, 389, 410, 426, 429, 434, 507, 508],
  [42, 66, 108, 113, 147, 190, 214, 228, 239, 271, 290, 334, 353, 359, 402, 410, 426, 430, 507, 511],
  [44, 47, 71, 73, 84, 89, 108, 111, 113, 142, 190, 198, 202, 214, 238, 266, 290, 298, 326, 330, 382, 402, 414, 426, 430, 508, 511, 513, 528, 535],
  [48, 49, 69, 148, 149, 194, 269, 294],
  [44, 48, 69, 73, 144, 148, 194, 198],
  [38, 39, 58, 59, 138, 139, 178, 179, 258, 259, 278, 279],
  [42, 66, 84, 89, 142, 195, 198, 202, 266, 295, 298, 326, 384, 389, 402, 426],
  [42, 66, 142, 195, 204, 238, 266, 295, 329, 358, 382, 386],
  [66, 86, 147, 148, 194, 214, 227, 228, 269, 290, 326, 330, 389, 410, 426, 430, 507, 508],
  [44, 48, 69, 73, 82, 86, 107, 111, 202, 210, 227, 235, 326, 330, 351, 355, 382, 386],
  [38, 59, 96, 117, 138, 178, 220, 222, 259, 278, 386, 410, 426, 507],
  [48, 108, 148, 228, 269, 294, 329, 334],
  [44, 47, 73, 89, 108, 111, 142, 190, 202, 238, 266, 298, 326, 330, 382, 414, 426, 430, 513, 528, 535],
  [39, 49, 139, 149],
  [71, 84, 195, 204],
  [39, 47, 59, 71],
  [73, 97, 117, 194],
  [48, 69, 148, 194],
  [44, 48, 69, 73],
  [44, 48, 69, 73, 194, 198],
  [39, 44, 139, 144],
  [39, 59, 138, 178, 258, 278],
  [69, 73, 82, 86, 227, 235, 326, 330, 382, 386],
  [39, 58, 178, 258],
  [42, 71, 142, 195, 204, 238, 266, 290, 382],
  [42, 66, 195, 204, 238, 266, 329, 382, 386],
  [38, 42, 179, 195, 204, 220, 238, 242, 258, 266, 382, 386],
  [38, 86, 117, 148, 222, 269, 278, 326, 410, 426, 507],
  [69, 117, 148, 220, 222, 269]
]

def transTable : List (List (Nat × Nat × Fin 24 × Fin 24 × Bool)) :=
  [
  [(3, 1, 0, 9, false), (3, 1, 0, 3, false), (3, 1, 0, 1, false), (3, 1, 0, 0, false), (3, 1, 6, 9, false), (3, 1, 6, 3, false), (3, 1, 6, 1, false), (3, 1, 6, 0, false), (3, 1, 12, 9, false), (3, 1, 12, 3, false), (3, 1, 12, 1, false), (3, 1, 12, 0, false), (3, 1, 18, 9, false), (3, 1, 18, 3, false), (3, 1, 18, 1, false), (3, 1, 18, 0, false)],
  [(3, 2, 0, 8, false), (3, 2, 0, 2, false), (3, 2, 0, 0, false), (3, 1, 0, 0, false), (3, 3, 0, 8, false), (3, 3, 0, 2, false), (3, 3, 0, 0, false), (3, 2, 18, 16, true), (3, 3, 2, 8, false), (3, 3, 2, 2, false), (3, 3, 2, 0, false), (3, 2, 18, 10, true), (3, 3, 4, 8, false), (3, 3, 4, 2, false), (3, 3, 4, 0, false), (3, 2, 18, 8, true)],
  [(4, 4, 16, 9, true), (4, 4, 16, 9, true), (3, 2, 0, 0, false), (3, 2, 0, 0, false), (3, 5, 0, 6, false), (3, 5, 0, 0, false), (3, 6, 8, 18, false), (3, 6, 8, 12, false), (3, 5, 2, 6, false), (3, 5, 2, 0, false), (3, 6, 14, 18, false), (3, 6, 14, 12, false), (3, 5, 4, 6, false), (3, 5, 4, 0, false), (3, 6, 20, 18, false), (3, 6, 20, 12, false)],
  [(3, 5, 0, 8, false), (3, 5, 0, 2, false), (3, 6, 8, 18, false), (3, 3, 0, 0, false), (3, 5, 6, 10, false), (3, 5, 6, 4, false), (3, 3, 0, 0, false), (3, 6, 2, 12, false), (3, 7, 1, 0, false), (3, 7, 1, 6, false), (3, 5, 16, 18, true), (3, 5, 22, 20, true), (3, 7, 0, 0, false), (3, 7, 0, 6, false), (3, 5, 16, 12, true), (3, 5, 22, 14, true)],
  [(3, 8, 0, 8, false), (3, 8, 0, 2, false), (3, 8, 0, 0, false), (3, 4, 0, 0, false), (3, 8, 6, 8, false), (3, 8, 6, 2, false), (3, 8, 6, 0, false), (3, 4, 0, 0, false), (3, 9, 0, 8, false), (3, 9, 0, 2, false), (3, 9, 0, 0, false), (4, 4, 0, 0, false), (3, 9, 1, 8, false), (3, 9, 1, 2, false), (3, 9, 1, 0, false), (4, 4, 0, 0, false)],
  [(3, 10, 0, 3, false), (2, 10, 0, 3, false), (3, 5, 0, 0, false), (3, 5, 0, 0, false), (3, 11, 0, 12, false), (3, 5, 0, 0, false), (3, 12, 17, 3, true), (3, 12, 23, 3, true), (3, 13, 4, 6, false), (3, 14, 8, 3, false), (3, 15, 6, 4, false), (3, 15, 6, 2, false), (3, 13, 2, 6, false), (3, 14, 10, 3, false), (3, 15, 7, 4, false), (3, 15, 7, 2, false)],
  [(4, 16, 15, 9, false), (3, 12, 20, 1, true), (3, 12, 22, 1, true), (3, 6, 0, 0, false), (3, 12, 12, 21, false), (3, 15, 8, 12, false), (3, 15, 8, 6, false), (4, 8, 12, 8, false), (3, 6, 0, 0, false), (4, 8, 18, 10, true), (4, 8, 18, 10, true), (3, 6, 0, 0, false), (3, 12, 13, 21, false), (3, 15, 22, 12, false), (3, 15, 22, 6, false), (4, 8, 12, 8, false)],
  [(3, 15, 7, 11, false), (3, 13, 2, 12, false), (3, 15, 18, 10, false), (3, 7, 0, 0, false), (3, 15, 1, 9, false), (3, 13, 8, 18, false), (3, 7, 0, 0, false), (3, 15, 20, 8, false), (3, 13, 1, 0, true), (3, 17, 0, 0, false), (3, 13, 15, 4, true), (3, 13, 21, 10, true), (3, 7, 0, 0, false), (3, 13, 22, 22, false), (3, 15, 4, 7, false), (3, 15, 10, 6, false)],
  [(4, 18, 6, 1, false), (4, 18, 6, 1, false), (3, 8, 0, 0, false), (3, 8, 0, 0, false), (3, 19, 3, 16, true), (3, 19, 9, 16, true), (4, 20, 0, 9, true), (3, 8, 0, 0, false), (3, 21, 12, 7, true), (3, 21, 14, 7, true), (3, 22, 0, 0, false), (4, 8, 0, 0, false), (3, 21, 12, 6, true), (3, 21, 14, 6, true), (3, 22, 1, 0, false), (4, 8, 0, 0, false)],
  [(3, 21, 2, 7, true), (3, 21, 8, 7, true), (3, 22, 0, 0, false), (3, 9, 0, 0, false), (3, 21, 2, 1, true), (3, 21, 8, 1, true), (3, 22, 6, 0, false), (3, 9, 0, 0, false), (3, 23, 0, 6, false), (3, 23, 0, 0, false), (3, 9, 0, 0, false), (4, 9, 0, 0, false), (3, 24, 0, 0, false), (3, 24, 0, 6, false), (3, 25, 16, 16, true), (4, 9, 0, 0, false)],
  [(3, 10, 0, 0, false), (3, 10, 0, 0, false), (3, 10, 0, 0, false), (2, 10, 0, 0, false), (3, 26, 3, 0, false), (3, 26, 3, 6, false), (3, 26, 3, 12, false), (3, 10, 0, 0, false), (3, 26, 1, 0, false), (3, 26, 1, 6, false), (3, 26, 1, 12, false), (3, 10, 0, 0, false), (3, 26, 0, 0, false), (3, 26, 0, 6, false), (3, 26, 0, 12, false), (3, 10, 0, 0, false)],
  [(3, 11, 0, 0, false), (2, 26, 3, 13, false), (2, 26, 3, 7, false), (3, 11, 0, 0, false), (2, 26, 9, 21, false), (3, 11, 0, 0, false), (3, 11, 0, 0, false), (2, 26, 9, 0, false), (3, 27, 8, 19, true), (3, 27, 4, 21, true), (3, 27, 5, 21, true), (3, 27, 9, 19, true), (3, 27, 8, 13, true), (3, 27, 4, 15, true), (3, 27, 5, 15, true), (3, 27, 9, 13, true)],
  [(3, 12, 0, 0, false), (2, 28, 0, 16, false), (2, 28, 0, 10, false), (3, 12, 0, 0, false), (3, 12, 0, 0, false), (3, 29, 14, 8, false), (3, 29, 14, 14, false), (2, 26, 9, 0, false), (2, 26, 15, 21, false), (3, 29, 8, 9, false), (3, 29, 8, 15, false), (3, 12, 0, 0, false), (3, 26, 15, 21, false), (3, 30, 0, 0, false), (3, 30, 0, 2, false), (3, 26, 9, 0, false)],
  [(2, 26, 0, 9, false), (2, 26, 1, 3, false), (3, 13, 0, 0, false), (3, 13, 0, 0, false), (3, 31, 8, 0, false), (3, 31, 10, 6, false), (3, 32, 13, 8, false), (3, 32, 13, 10, false), (3, 13, 0, 0, false), (3, 27, 17, 9, true), (3, 30, 16, 4, true), (3, 30, 22, 4, true), (3, 27, 16, 11, true), (3, 13, 0, 0, false), (3, 30, 17, 2, true), (3, 30, 23, 2, true)],
  [(3, 27, 9, 18, true), (3, 29, 8, 12, false), (3, 29, 8, 6, false), (3, 14, 0, 0, false), (3, 27, 9, 20, true), (3, 29, 2, 12, false), (3, 29, 2, 6, false), (3, 14, 0, 0, false), (3, 10, 12, 0, false), (3, 14, 0, 0, false), (3, 14, 0, 0, false), (2, 10, 12, 0, false), (3, 31, 0, 18, false), (3, 27, 0, 0, false), (3, 27, 0, 2, false), (3, 10, 12, 0, false)],
  [(3, 27, 3, 21, true), (3, 29, 12, 12, false), (3, 15, 0, 0, false), (2, 26, 3, 6, false), (3, 26, 7, 18, false), (3, 15, 0, 0, false), (2, 26, 7, 18, false), (3, 15, 0, 0, false), (3, 30, 20, 7, true), (4, 33, 1, 5, false), (3, 29, 0, 7, false), (3, 15, 0, 0, false), (3, 32, 1, 5, false), (3, 30, 9, 22, false), (3, 27, 4, 4, false), (3, 26, 3, 6, false)],
  [(4, 20, 9, 18, false), (4, 20, 9, 18, false), (3, 16, 0, 0, false), (3, 16, 0, 0, false), (3, 33, 6, 8, false), (3, 33, 6, 2, false), (4, 20, 1, 21, true), (3, 22, 1, 0, false), (3, 33, 12, 8, false), (3, 33, 12, 2, false), (4, 20, 1, 21, true), (3, 22, 3, 0, false), (3, 22, 13, 8, true), (3, 22, 15, 8, true), (3, 16, 0, 0, false), (4, 16, 0, 0, false)],
  [(3, 32, 6, 6, false), (3, 32, 7, 0, false), (3, 32, 13, 2, false), (3, 17, 0, 0, false), (3, 32, 0, 7, false), (3, 32, 1, 1, false), (3, 17, 0, 0, false), (3, 32, 15, 4, false), (3, 32, 2, 13, false), (3, 17, 0, 0, false), (3, 32, 3, 3, false), (3, 32, 9, 5, false), (3, 17, 0, 0, false), (3, 32, 4, 15, false), (3, 32, 5, 9, false), (3, 32, 11, 11, false)]
]

def leafTable : List (List (Nat × Nat)) :=
  [
  [(190, 194), (66, 69), (42, 44), (38, 39), (178, 198), (58, 73), (38, 48), (42, 47), (138, 142), (38, 42), (58, 66), (82, 86), (38, 42), (138, 142), (258, 266), (382, 386)],
  [(190, 194), (66, 69), (42, 44), (42, 44), (198, 202), (73, 82), (48, 86), (42, 47), (142, 238), (42, 113), (66, 108), (82, 86), (42, 66), (142, 190), (266, 290), (382, 386)],
  [(190, 194), (66, 69), (47, 48), (47, 48), (326, 426), (330, 430), (48, 86), (47, 66), (266, 386), (290, 410), (66, 108), (86, 107), (66, 86), (190, 210), (266, 290), (386, 410)],
  [(190, 214), (66, 89), (42, 44), (42, 44), (198, 202), (73, 82), (42, 44), (42, 47), (142, 238), (42, 113), (66, 108), (82, 111), (42, 66), (142, 190), (266, 290), (382, 402)],
  [(194, 294), (69, 269), (44, 144), (44, 48), (198, 298), (73, 273), (48, 148), (44, 48), (144, 148), (44, 48), (44, 48), (44, 48), (44, 48), (69, 73), (44, 48), (44, 48)],
  [(190, 210), (66, 69), (47, 48), (47, 48), (326, 426), (47, 48), (48, 86), (47, 66), (266, 386), (290, 410), (66, 108), (86, 107), (66, 86), (190, 210), (266, 290), (386, 410)],
  [(190, 214), (66, 426), (42, 402), (42, 66), (402, 426), (42, 66), (42, 66), (42, 66), (42, 66), (42, 113), (66, 108), (42, 66), (42, 66), (42, 66), (42, 66), (402, 410)],
  [(190, 214), (89, 266), (44, 84), (44, 47), (198, 202), (73, 330), (44, 47), (47, 71), (142, 238), (113, 290), (108, 190), (111, 202), (44, 47), (142, 190), (266, 290), (382, 402)],
  [(194, 294), (69, 269), (48, 49), (48, 49), (48, 148), (48, 69), (48, 148), (48, 49), (148, 194), (48, 69), (48, 69), (48, 49), (48, 69), (69, 148), (48, 148), (48, 49)],
  [(44, 69), (44, 73), (44, 144), (44, 48), (48, 73), (48, 69), (48, 148), (44, 48), (144, 148), (44, 48), (44, 48), (44, 48), (44, 48), (69, 73), (44, 48), (44, 48)],
  [(38, 39), (38, 39), (38, 39), (38, 39), (178, 278), (58, 258), (38, 138), (38, 39), (138, 258), (38, 278), (58, 178), (38, 39), (38, 58), (138, 178), (258, 278), (38, 39)],
  [(42, 66), (66, 89), (42, 84), (42, 66), (198, 202), (42, 66), (42, 66), (42, 66), (142, 266), (42, 402), (66, 426), (202, 326), (42, 66), (142, 202), (266, 326), (402, 426)],
  [(42, 66), (66, 266), (42, 142), (42, 66), (42, 66), (42, 66), (42, 66), (42, 66), (142, 238), (66, 142), (42, 142), (42, 66), (42, 66), (42, 66), (42, 66), (382, 386)],
  [(194, 214), (66, 86), (66, 86), (66, 86), (326, 426), (330, 430), (86, 148), (66, 147), (66, 86), (290, 410), (66, 228), (86, 227), (66, 86), (66, 86), (290, 326), (410, 426)],
  [(210, 330), (69, 86), (44, 82), (44, 48), (202, 326), (73, 82), (48, 86), (44, 48), (382, 386), (44, 48), (44, 48), (82, 86), (82, 86), (202, 210), (326, 330), (382, 386)],
  [(38, 59), (386, 426), (38, 59), (38, 59), (178, 222), (38, 59), (38, 96), (38, 59), (138, 386), (38, 117), (178, 426), (38, 59), (59, 96), (138, 178), (38, 96), (386, 410)],
  [(294, 334), (269, 329), (48, 108), (48, 108), (48, 148), (48, 108), (48, 148), (48, 148), (108, 148), (48, 108), (108, 228), (108, 228), (48, 108), (148, 228), (48, 108), (48, 108)],
  [(190, 330), (89, 266), (44, 142), (44, 47), (202, 298), (73, 330), (44, 47), (47, 142), (142, 238), (44, 47), (108, 190), (111, 202), (44, 47), (142, 190), (266, 326), (382, 426)],
  [(39, 139), (39, 139), (39, 49), (39, 139), (39, 49), (39, 49), (39, 49), (39, 49), (39, 149), (49, 139), (39, 49), (39, 139), (49, 139), (39, 149), (39, 49), (39, 139)],
  [(84, 195), (71, 84), (84, 204), (71, 84), (71, 195), (71, 84), (71, 84), (71, 195), (71, 84), (71, 84), (71, 84), (71, 84), (71, 84), (195, 204), (84, 204), (71, 195)],
  [(39, 59), (39, 59), (39, 47), (39, 59), (47, 71), (47, 59), (39, 47), (47, 71), (39, 47), (39, 47), (59, 71), (39, 47), (39, 47), (39, 47), (39, 47), (39, 47)],
  [(73, 97), (73, 97), (97, 117), (73, 194), (73, 97), (73, 97), (73, 97), (73, 97), (117, 194), (73, 97), (73, 117), (97, 117), (73, 97), (73, 97), (73, 97), (73, 97)],
  [(48, 148), (48, 148), (48, 69), (48, 69), (48, 148), (48, 69), (48, 148), (48, 69), (148, 194), (48, 69), (48, 69), (48, 69), (48, 69), (69, 148), (48, 148), (48, 69)],
  [(44, 69), (44, 73), (48, 69), (44, 48), (48, 73), (48, 69), (44, 73), (44, 48), (44, 48), (44, 48), (44, 48), (44, 48), (44, 48), (69, 73), (44, 48), (44, 48)],
  [(44, 69), (44, 73), (48, 69), (44, 48), (48, 73), (48, 69), (44, 73), (44, 48), (194, 198), (44, 48), (44, 48), (44, 48), (44, 48), (69, 73), (44, 48), (44, 48)],
  [(39, 44), (39, 44), (44, 144), (39, 139), (39, 44), (39, 44), (39, 44), (39, 44), (139, 144), (39, 44), (44, 144), (39, 139), (39, 44), (139, 144), (44, 144), (39, 139)],
  [(39, 59), (39, 59), (39, 59), (39, 59), (178, 278), (59, 138), (39, 178), (39, 59), (138, 258), (39, 138), (59, 138), (39, 59), (39, 59), (138, 178), (258, 278), (39, 59)],
  [(69, 82), (69, 86), (82, 382), (69, 73), (73, 82), (73, 82), (86, 386), (69, 73), (382, 386), (69, 73), (69, 73), (82, 86), (82, 86), (69, 73), (326, 330), (382, 386)],
  [(39, 58), (39, 58), (39, 58), (39, 58), (58, 258), (58, 258), (39, 58), (39, 58), (58, 178), (39, 58), (58, 178), (39, 58), (39, 178), (58, 258), (58, 178), (39, 58)],
  [(42, 142), (42, 71), (42, 142), (42, 71), (42, 71), (42, 71), (42, 71), (42, 71), (142, 238), (42, 290), (42, 71), (42, 71), (71, 142), (42, 195), (266, 290), (42, 71)],
  [(42, 66), (66, 266), (42, 204), (42, 66), (42, 66), (42, 66), (42, 66), (42, 66), (238, 266), (66, 238), (42, 195), (42, 66), (42, 66), (42, 66), (42, 66), (382, 386)],
  [(38, 42), (266, 386), (42, 204), (38, 179), (38, 42), (258, 382), (38, 220), (42, 195), (238, 242), (38, 42), (38, 42), (38, 42), (38, 42), (38, 42), (258, 266), (382, 386)],
  [(38, 86), (86, 269), (38, 86), (38, 278), (222, 278), (38, 86), (38, 86), (38, 86), (38, 86), (38, 117), (38, 86), (86, 326), (38, 86), (38, 86), (278, 326), (410, 426)],
  [(69, 220), (69, 269), (69, 117), (69, 148), (148, 220), (69, 117), (148, 220), (69, 117), (117, 148), (69, 269), (69, 117), (117, 220), (69, 117), (69, 117), (148, 220), (69, 117)]
]

def layerHi (d : Nat) : Nat :=
  if d = 0 then 1
  else if d = 1 then 2
  else if d = 2 then 4
  else if d = 3 then 8
  else if d = 4 then 18
  else 34

lemma check_valid_codes :
    (List.range 34).all (fun s =>
      (stateCodes.getD s []).all (fun c => isRookCode c)) = true := by
  decide +kernel

lemma check_table_cnt :
    (List.range 34).all (fun s =>
      (stateCodes.getD s []).all (fun c =>
        (List.finRange 16).all (fun q =>
          decide (fastCnt c (cellOf q) = tableCnt c q)))) = true := by
  decide +kernel

lemma check_transitions :
    (List.range 5).all (fun d =>
      (List.range (layerHi d)).all (fun s =>
        (List.finRange 16).all (fun q =>
          let tr := (transTable.getD s []).getD q.val (0, 0, 0, 0, false)
          let r := tr.1
          let ns := tr.2.1
          let pr := tr.2.2.1
          let pc := tr.2.2.2.1
          let fl := tr.2.2.2.2
          decide (ns < layerHi (d + 1)) &&
            (stateCodes.getD ns []).all (fun c =>
              let c' := actCode pr pc fl c
              decide (c' ∈ stateCodes.getD s [] ∧ tableCnt c' q = r))))) = true := by
  decide +kernel

lemma check_leaves :
    (List.range 34).all (fun s =>
      (List.finRange 16).all (fun q =>
        let p := (leafTable.getD s []).getD q.val (0, 0)
        decide (p.1 ∈ stateCodes.getD s [] ∧ p.2 ∈ stateCodes.getD s [] ∧
          p.1 ≠ p.2 ∧ tableCnt p.1 q = tableCnt p.2 q))) = true := by
  decide +kernel

lemma code_isRook {s c : Nat} (hs : s < 34) (hc : c ∈ stateCodes.getD s []) :
    isRookCode c = true := by
  have h1 := List.all_eq_true.mp check_valid_codes s (List.mem_range.mpr hs)
  exact List.all_eq_true.mp h1 c hc

lemma code_lt625 {s c : Nat} (hs : s < 34) (hc : c ∈ stateCodes.getD s []) : c < 625 := by
  have h := code_isRook hs hc
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1

lemma cnt_eq_table {s c : Nat} (hs : s < 34) (hc : c ∈ stateCodes.getD s []) (q : Fin 16) :
    cntClass (toBoard c) (cellOf q) = tableCnt c q := by
  rw [cntClass_toBoard_eq_fastCnt]
  have h1 := List.all_eq_true.mp check_table_cnt s (List.mem_range.mpr hs)
  have h2 := List.all_eq_true.mp h1 c hc
  exact of_decide_eq_true (List.all_eq_true.mp h2 q (List.mem_finRange q))

lemma iter_actBoard (pr pc : Fin 24) (tr : Bool) (D : B) (ask : List Nat → I × I) :
    ∀ (k : Nat) (h : List Nat),
      ((fun h => cntClass (actBoard pr pc tr D) (ask h) :: h)^[k]) h =
      ((fun h => cntClass D (invActCell pr pc tr (ask h)) :: h)^[k]) h
  | 0, _ => rfl
  | k + 1, h => by
      simp only [Function.iterate_succ_apply]
      have hstep : cntClass (actBoard pr pc tr D) (ask h) =
          cntClass D (invActCell pr pc tr (ask h)) := by
        have h1 := actBoard_cnt pr pc tr D (invActCell pr pc tr (ask h))
        rw [actCell_invActCell] at h1
        exact h1
      rw [hstep]
      exact iter_actBoard pr pc tr D ask k _

lemma survive :
    ∀ (k : Nat), 1 ≤ k → k ≤ 6 →
      ∀ (s : Nat), s < layerHi (6 - k) →
        ∀ (ask : List Nat → I × I) (h : List Nat),
          ∃ ca cb : Nat,
            ca ∈ stateCodes.getD s [] ∧ cb ∈ stateCodes.getD s [] ∧ ca ≠ cb ∧
            ((fun h => cntClass (toBoard ca) (ask h) :: h)^[k]) h =
            ((fun h => cntClass (toBoard cb) (ask h) :: h)^[k]) h
  | 0, h1, _, _, _, _, _ => by omega
  | 1, _, _, s, hs, ask, h => by
      have hs34 : s < 34 := by simpa [layerHi] using hs
      let q := cellIdx (ask h)
      let p := (leafTable.getD s []).getD q.val (0, 0)
      have h1 := List.all_eq_true.mp check_leaves s (List.mem_range.mpr hs34)
      have h2 := of_decide_eq_true (List.all_eq_true.mp h1 q (List.mem_finRange q))
      rcases h2 with ⟨ha, hb, hne, hteq⟩
      refine ⟨p.1, p.2, ha, hb, hne, ?_⟩
      simp only [Function.iterate_one]
      have hq : cellOf q = ask h := cellOf_cellIdx (ask h)
      have e1 : cntClass (toBoard p.1) (ask h) = tableCnt p.1 q := by
        rw [← hq]; exact cnt_eq_table hs34 ha q
      have e2 : cntClass (toBoard p.2) (ask h) = tableCnt p.2 q := by
        rw [← hq]; exact cnt_eq_table hs34 hb q
      rw [e1, e2, hteq]
  | k + 2, _, hk6, s, hs, ask, h => by
      let d := 6 - (k + 2)
      have hd5 : d < 5 := by omega
      have hs_d : s < layerHi d := hs
      have hs34 : s < 34 := by
        have hle : layerHi d ≤ 34 := by
          unfold layerHi; split_ifs <;> omega
        omega
      let q := cellIdx (ask h)
      let tr := (transTable.getD s []).getD q.val (0, 0, 0, 0, false)
      let r := tr.1
      let ns := tr.2.1
      let pr := tr.2.2.1
      let pc := tr.2.2.2.1
      let fl := tr.2.2.2.2
      have hc1 := List.all_eq_true.mp check_transitions d (List.mem_range.mpr hd5)
      have hc2 := List.all_eq_true.mp hc1 s (List.mem_range.mpr hs_d)
      have hc3 := List.all_eq_true.mp hc2 q (List.mem_finRange q)
      have hns_lt : ns < layerHi (d + 1) := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc3).1
      have hns_all := ((Bool.and_eq_true _ _).mp hc3).2
      have hd1 : d + 1 = 6 - (k + 1) := by omega
      have hns34 : ns < 34 := by
        have hle : layerHi (d + 1) ≤ 34 := by
          unfold layerHi; split_ifs <;> omega
        omega
      obtain ⟨ca, cb, hca, hcb, hne, hrec⟩ :=
        survive (k + 1) (by omega) (by omega) ns (hd1 ▸ hns_lt)
          (fun h' => invActCell pr pc fl (ask h')) (r :: h)
      have hmap : ∀ c ∈ stateCodes.getD ns [],
          actCode pr pc fl c ∈ stateCodes.getD s [] ∧ tableCnt (actCode pr pc fl c) q = r := fun c hc =>
        of_decide_eq_true (List.all_eq_true.mp hns_all c hc)
      obtain ⟨hca', hra⟩ := hmap ca hca
      obtain ⟨hcb', hrb⟩ := hmap cb hcb
      have hne' : actCode pr pc fl ca ≠ actCode pr pc fl cb := by
        intro heq
        have hba : toBoard (actCode pr pc fl ca) = toBoard (actCode pr pc fl cb) := congrArg toBoard heq
        rw [toBoard_actCode pr pc fl ca (code_isRook hns34 hca),
            toBoard_actCode pr pc fl cb (code_isRook hns34 hcb)] at hba
        have hinj : toBoard ca = toBoard cb :=
          Finset.image_injective (actCell_injective pr pc fl) hba
        exact hne (toBoard_inj ca cb (code_lt625 hns34 hca) (code_lt625 hns34 hcb) hinj)
      refine ⟨actCode pr pc fl ca, actCode pr pc fl cb, hca', hcb', hne', ?_⟩
      have hq : cellOf q = ask h := cellOf_cellIdx (ask h)
      have stepA : cntClass (toBoard (actCode pr pc fl ca)) (ask h) = r := by
        rw [← hq, cnt_eq_table hs34 hca' q, hra]
      have stepB : cntClass (toBoard (actCode pr pc fl cb)) (ask h) = r := by
        rw [← hq, cnt_eq_table hs34 hcb' q, hrb]
      have lhs_eq : ((fun h => cntClass (toBoard (actCode pr pc fl ca)) (ask h) :: h)^[k + 2]) h =
          ((fun h => cntClass (toBoard (actCode pr pc fl ca)) (ask h) :: h)^[k + 1]) (r :: h) := by
        rw [Function.iterate_succ_apply, stepA]
      have rhs_eq : ((fun h => cntClass (toBoard (actCode pr pc fl cb)) (ask h) :: h)^[k + 2]) h =
          ((fun h => cntClass (toBoard (actCode pr pc fl cb)) (ask h) :: h)^[k + 1]) (r :: h) := by
        rw [Function.iterate_succ_apply, stepB]
      rw [lhs_eq, rhs_eq,
          toBoard_actCode pr pc fl ca (code_isRook hns34 hca),
          toBoard_actCode pr pc fl cb (code_isRook hns34 hcb),
          iter_actBoard, iter_actBoard]
      exact hrec

end PEqualNP.Outside.L_lib_2859

open PEqualNP.Outside.L_lib_2859 in
theorem PEqualNP.Outside.L_lib_2859 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let I := Fin 4
let B := Finset (I × I)
let rook := fun (D : B) => ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b
let cnt := fun (D : B) (z : I × I) => (Finset.univ.filter
  (fun π : Equiv.Perm I => π z.1 = z.2 ∧ ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card
∀ ask : List Nat → I × I,
  let transcript := fun (D : B) =>
    ((fun h : List Nat => cnt D (ask h) :: h)^[6]) []
  ∃ D E : B, rook D ∧ rook E ∧ D ≠ E ∧ transcript D = transcript E := by
  dsimp only
  intro ask
  obtain ⟨ca, cb, hca, hcb, hne, htr⟩ :=
    survive 6 (by omega) (by omega) 0 (by simp [layerHi]) ask []
  have h0 : (0 : Nat) < 34 := by omega
  refine ⟨toBoard ca, toBoard cb,
    toBoard_rook ca (code_isRook h0 hca),
    toBoard_rook cb (code_isRook h0 hcb),
    fun heq => hne (toBoard_inj ca cb (code_lt625 h0 hca) (code_lt625 h0 hcb) heq),
    htr⟩
