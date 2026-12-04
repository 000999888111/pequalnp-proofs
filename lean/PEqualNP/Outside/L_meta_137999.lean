import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137999_aux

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
  | step {i j : Fin C.size} : Active C f i → j ∈ (sideOf C f i).2 → j.val < i.val → Active C f j

lemma active_congr {n : ℕ} (C : AndCountCircuit n) (f g : Fin C.size → Bool)
    (hfg : ∀ k, Active C f k → f k = g k) :
    ∀ k, Active C f k → Active C g k := by
  intro k hk
  induction hk with
  | out hi => exact Active.out hi
  | @step i j hi hj hji ih =>
    have hside : sideOf C f i = sideOf C g i := by
      simp only [sideOf, hfg i hi]
    rw [hside] at hj
    exact Active.step ih hj hji

lemma active_flip_inactive {n : ℕ} (C : AndCountCircuit n) (f : Fin C.size → Bool)
    (i0 : Fin C.size) (hnot : ¬ Active C f i0) :
    let g := fun k => if k = i0 then !f k else f k
    (∀ k, Active C f k ↔ Active C g k) ∧ (∀ k, Active C f k → f k = g k) := by
  intro g
  have hfg : ∀ k, Active C f k → f k = g k := by
    intro k hk
    have hne : k ≠ i0 := fun h => hnot (h ▸ hk)
    simp only [g, hne, ite_false]
  have hfwd : ∀ k, Active C f k → Active C g k := active_congr C f g hfg
  have hback : ∀ m, Active C g m → Active C f m := by
    intro m hm
    induction hm with
    | out hi => exact Active.out hi
    | @step a b _ hb hba ih =>
      have hne_a : a ≠ i0 := fun h => hnot (h ▸ ih)
      have hside : sideOf C g a = sideOf C f a := by
        simp only [sideOf, g, hne_a, ite_false]
      rw [hside] at hb
      exact Active.step ih hb hba
  exact ⟨fun k => ⟨hfwd k, hback k⟩, hfg⟩

-- Horner-form 8-bit mask: instant testBit, < 256, and kernel-reducible!
def bvMask (p : Fin 8 → Bool) : Nat :=
  (if p 0 then 1 else 0) + 2 * ((if p 1 then 1 else 0) + 2 * ((if p 2 then 1 else 0) + 2 *
  ((if p 3 then 1 else 0) + 2 * ((if p 4 then 1 else 0) + 2 * ((if p 5 then 1 else 0) + 2 *
  ((if p 6 then 1 else 0) + 2 * ((if p 7 then 1 else 0) + 2 * 0)))))))

private lemma tb0 (b : Bool) (n : Nat) : ((if b then 1 else 0) + 2 * n).testBit 0 = b := by
  cases b <;> simp [Nat.testBit_zero]

private lemma tbs (b : Bool) (n k : Nat) : ((if b then 1 else 0) + 2 * n).testBit (k + 1) = n.testBit k := by
  cases b
  · simp [Nat.testBit_succ]
  · have hdiv : (1 + 2 * n) / 2 = n := by omega
    simp [Nat.testBit_succ, hdiv]

lemma testBit_bvMask (p : Fin 8 → Bool) (j : Fin 8) :
    (bvMask p).testBit j.val = p j := by
  unfold bvMask
  fin_cases j
  · exact tb0 _ _
  · rw [tbs]; exact tb0 _ _
  · rw [tbs, tbs]; exact tb0 _ _
  · rw [tbs, tbs, tbs]; exact tb0 _ _
  · rw [tbs, tbs, tbs, tbs]; exact tb0 _ _
  · rw [tbs, tbs, tbs, tbs, tbs]; exact tb0 _ _
  · rw [tbs, tbs, tbs, tbs, tbs, tbs]; exact tb0 _ _
  · rw [tbs, tbs, tbs, tbs, tbs, tbs, tbs]; exact tb0 _ _

lemma bvMask_lt (p : Fin 8 → Bool) : bvMask p < 256 := by
  unfold bvMask
  have h : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
  have h0 := h (p 0); have h1 := h (p 1); have h2 := h (p 2); have h3 := h (p 3)
  have h4 := h (p 4); have h5 := h (p 5); have h6 := h (p 6); have h7 := h (p 7)
  omega

def masks35 : List Nat :=
  (List.range 256).filter fun m =>
    !m.testBit 0 && ((List.range 8).countP (fun j => m.testBit j) == 4)

def isSep (a b c : Nat) : Bool :=
  (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      (i == j) || (a.testBit i != a.testBit j) || (b.testBit i != b.testBit j) || (c.testBit i != c.testBit j)

def interBit (comps : List Nat) (m : Nat) (val : Bool) : Nat :=
  (List.range 8).foldl (fun acc j => if m.testBit j == val then acc &&& comps.getD j 0 else acc) 255

def coversTriple (comps : List Nat) (a b c : Nat) : Bool :=
  let a0 := interBit comps a false
  let a1 := interBit comps a true
  let b0 := interBit comps b false
  let b1 := interBit comps b true
  let c0 := interBit comps c false
  let c1 := interBit comps c true
  (List.range 8).all fun j =>
    let u := (if a.testBit j then a1 else a0) ||| ((if b.testBit j then b1 else b0) ||| (if c.testBit j then c1 else c0))
    (comps.getD j 0 &&& (255 ^^^ u)) == 0

def noCubeCover (comps : List Nat) : Bool :=
  masks35.all fun a =>
    masks35.all fun b =>
      if a < b then
        masks35.all fun c =>
          if b < c then
            !isSep a b c || !coversTriple comps a b c
          else true
      else true

lemma testBit_interBit (comps : List Nat) (m : Nat) (val : Bool) (v : Fin 8) :
    (interBit comps m val).testBit v.val =
      (List.range 8).all (fun j => !(m.testBit j == val) || (comps.getD j 0).testBit v.val) := by
  unfold interBit
  have h : ∀ (l : List Nat) (acc : Nat),
      (l.foldl (fun a j => if m.testBit j == val then a &&& comps.getD j 0 else a) acc).testBit v.val =
      (acc.testBit v.val && l.all (fun j => !(m.testBit j == val) || (comps.getD j 0).testBit v.val)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons j js ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.all_cons]
      by_cases hj : (m.testBit j == val) = true
      · simp [hj, Bool.and_assoc]
      · simp [hj]
  rw [h]
  have h255 : (255 : Nat).testBit v.val = true := by fin_cases v <;> decide
  rw [h255, Bool.true_and]

lemma mem_masks35 {m : Nat} (hlt : m < 256) (hb0 : m.testBit 0 = false)
    (hcnt : (List.range 8).countP (fun j => m.testBit j) = 4) : m ∈ masks35 := by
  unfold masks35
  rw [List.mem_filter]
  exact ⟨List.mem_range.mpr hlt, by simp [hb0, hcnt]⟩

lemma lor3_ab (x y z : Nat) : x ||| (y ||| z) = y ||| (x ||| z) := by
  rw [← Nat.lor_assoc, Nat.lor_comm x y, Nat.lor_assoc]

lemma lor3_bc (x y z : Nat) : x ||| (y ||| z) = x ||| (z ||| y) := by
  rw [Nat.lor_comm y z]

lemma coversTriple_symm_ab (comps : List Nat) (a b c : Nat) :
    coversTriple comps a b c = coversTriple comps b a c := by
  unfold coversTriple
  simp only [lor3_ab]

lemma coversTriple_symm_bc (comps : List Nat) (a b c : Nat) :
    coversTriple comps a b c = coversTriple comps a c b := by
  unfold coversTriple
  simp only [lor3_bc]

lemma isSep_symm_ab (a b c : Nat) : isSep a b c = isSep b a c := by
  unfold isSep
  congr 1; funext i; congr 1; funext j
  cases (i == j) <;> cases (a.testBit i != a.testBit j) <;> cases (b.testBit i != b.testBit j) <;> cases (c.testBit i != c.testBit j) <;> rfl

lemma isSep_symm_bc (a b c : Nat) : isSep a b c = isSep a c b := by
  unfold isSep
  congr 1; funext i; congr 1; funext j
  cases (i == j) <;> cases (a.testBit i != a.testBit j) <;> cases (b.testBit i != b.testBit j) <;> cases (c.testBit i != c.testBit j) <;> rfl

lemma noCubeCover_elim {comps : List Nat} (hno : noCubeCover comps = true)
    {a b c : Nat} (ha : a ∈ masks35) (hb : b ∈ masks35) (hc : c ∈ masks35)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsep : isSep a b c = true) : coversTriple comps a b c = false := by
  have hord : ∀ x y z, x ∈ masks35 → y ∈ masks35 → z ∈ masks35 →
      x < y → y < z → isSep x y z = true → coversTriple comps x y z = false := by
    intro x y z hx hy hz hxy hyz hs
    have h1 := List.all_eq_true.mp hno x hx
    have h2 := List.all_eq_true.mp h1 y hy
    simp only [hxy, ite_true] at h2
    have h3 := List.all_eq_true.mp h2 z hz
    simp only [hyz, ite_true, hs, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h3
    exact h3
  by_cases h1 : a < b
  · by_cases h2 : b < c
    · exact hord a b c ha hb hc h1 h2 hsep
    · by_cases h3 : a < c
      · rw [coversTriple_symm_bc]; exact hord a c b ha hc hb h3 (by omega) (by rw [isSep_symm_bc]; exact hsep)
      · rw [coversTriple_symm_bc, coversTriple_symm_ab]
        exact hord c a b hc ha hb (by omega) h1 (by rw [isSep_symm_ab, isSep_symm_bc]; exact hsep)
  · by_cases h2 : a < c
    · rw [coversTriple_symm_ab]; exact hord b a c hb ha hc (by omega) h2 (by rw [isSep_symm_ab]; exact hsep)
    · by_cases h3 : b < c
      · rw [coversTriple_symm_ab, coversTriple_symm_bc]
        exact hord b c a hb hc ha h3 (by omega) (by rw [isSep_symm_bc, isSep_symm_ab]; exact hsep)
      · rw [coversTriple_symm_bc, coversTriple_symm_ab, coversTriple_symm_bc]
        exact hord c b a hc hb ha (by omega) (by omega) (by rw [isSep_symm_ab, isSep_symm_bc, isSep_symm_ab]; exact hsep)

lemma countP_bvMask (p : Fin 8 → Bool) :
    (List.range 8).countP (fun j => (bvMask p).testBit j) =
      (Finset.univ.filter (fun j : Fin 8 => p j = true)).card := by
  have h1 : (List.range 8).countP (fun j => (bvMask p).testBit j) =
      (List.finRange 8).countP (fun j : Fin 8 => p j) := by
    have hr : List.range 8 = (List.finRange 8).map Fin.val := by decide
    rw [hr, List.countP_map]
    congr 1; funext j; exact testBit_bvMask p j
  rw [h1]
  have h2 : ∀ (l : List (Fin 8)), l.Nodup →
      l.countP (fun j => p j) = (l.toFinset.filter (fun j => p j = true)).card := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert, ih hnd.2]
      by_cases hx : p x = true
      · simp [hx, Finset.card_insert_of_notMem, hnd.1]
      · simp [hx]
  rw [h2 (List.finRange 8) (List.nodup_finRange 8)]
  have huniv : (List.finRange 8).toFinset = Finset.univ := by
    ext x; simp
  rw [huniv]

set_option maxHeartbeats 800000 in
theorem refute_of_mis8_cube (adj : Fin 8 → Fin 8 → Prop)
    (Ms : List (Finset (Fin 8)))
    (comps : List Nat)
    (hlen : Ms.length = 8)
    (hnd : Ms.Nodup)
    (hmis : ∀ I ∈ Ms, (∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a))
    (hcov : ∀ v : Fin 8, ∃ I ∈ Ms, v ∈ I)
    (hcomps : comps = Ms.map (fun I => bvMask (fun v => decide (v ∉ I))))
    (hno : noCubeCover comps = true) :
    ¬ ∃ C : AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8),
      ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) →
      C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true := by
  rintro ⟨C, _, hsize, hC⟩
  have heval : ∀ I ∈ Ms, C.eval I = false ∧ ∀ u, u ∉ I → C.eval (insert u I) = true :=
    fun I hI => hC I (hmis I hI)
  have houtVars : ∀ v : Fin 8, v ∉ C.outVars := by
    intro v hv
    obtain ⟨I, hIM, hvI⟩ := hcov v
    have hf := (heval I hIM).1
    simp only [AndCountCircuit.eval, decide_eq_false_iff_not, not_or] at hf
    exact hf.1 ⟨v, hv, hvI⟩
  let sig : Finset (Fin 8) → (Fin C.size → Bool) := fun I i =>
    sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I)
  have hchar : ∀ I ∈ Ms, ∀ v : Fin 8,
      v ∉ I ↔ ∃ i : Fin C.size, Active C (sig I) i ∧ v ∈ (sideOf C (sig I) i).1 := by
    intro I hIM
    obtain ⟨hIfalse, hItrue⟩ := heval I hIM
    have hact_false : ∀ i : Fin C.size, Active C (sig I) i →
        C.gateVal I i = false ∧
        sideTrue I (sideOf C (sig I) i).1 (sideOf C (sig I) i).2 i (C.gateVal I) = false := by
      have hgate_side : ∀ i : Fin C.size, C.gateVal I i = false →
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
      | @step i' j' _ hj hji ih =>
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
      by_contra hnoV
      push Not at hnoV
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
              · exact hnoV i hact hwB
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
  let Iof : Fin 8 → Finset (Fin 8) := fun j => Ms.get ⟨j.val, by omega⟩
  have hIof_mem : ∀ j : Fin 8, Iof j ∈ Ms := fun j => List.get_mem Ms ⟨j.val, by omega⟩
  have hIof_inj : Function.Injective Iof := by
    intro j1 j2 h
    have := (List.Nodup.get_inj_iff hnd).mp h
    exact Fin.ext (by simpa using congrArg Fin.val this)
  let f : Fin 8 → (Fin C.size → Bool) := fun j => sig (Iof j)
  have hf_inj : Function.Injective f := by
    intro j1 j2 h
    apply hIof_inj
    ext v
    have h1 := hchar (Iof j1) (hIof_mem j1) v
    have h2 := hchar (Iof j2) (hIof_mem j2) v
    change (v ∉ Iof j1 ↔ ∃ i, Active C (f j1) i ∧ v ∈ (sideOf C (f j1) i).1) at h1
    change (v ∉ Iof j2 ↔ ∃ i, Active C (f j2) i ∧ v ∈ (sideOf C (f j2) i).1) at h2
    rw [h] at h1
    exact not_iff_not.mp (h1.trans h2.symm)
  have hcard_le : 8 ≤ 2 ^ C.size := by
    have := Fintype.card_le_of_injective f hf_inj
    simpa [Fintype.card_fin, Fintype.card_bool] using this
  have hsz3 : C.size = 3 := by
    have hlt3 : ∀ m < 3, 2 ^ m < 8 := by decide
    by_contra hne
    exact absurd (hlt3 C.size (by omega)) (by omega)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by simp [Fintype.card_fin, Fintype.card_bool, hsz3]⟩
  have hall_act : ∀ j : Fin 8, ∀ i : Fin C.size, Active C (f j) i := by
    intro j i
    by_contra hnot
    obtain ⟨hact_iff, hfg⟩ := active_flip_inactive C (f j) i hnot
    let g := fun k => if k = i then !(f j k) else f j k
    obtain ⟨j', hj'⟩ := hf_bij.2 g
    have hne : j' ≠ j := by
      intro heq; subst heq
      have := congrFun hj' i
      simp only [g, ite_true] at this
      cases hval : f j' i <;> simp [hval] at this
    have heqI : Iof j' = Iof j := by
      ext v
      have h1 := hchar (Iof j') (hIof_mem j') v
      have h2 := hchar (Iof j) (hIof_mem j) v
      change (v ∉ Iof j' ↔ ∃ k, Active C (f j') k ∧ v ∈ (sideOf C (f j') k).1) at h1
      change (v ∉ Iof j ↔ ∃ k, Active C (f j) k ∧ v ∈ (sideOf C (f j) k).1) at h2
      rw [hj'] at h1
      have hiff : (∃ k, Active C g k ∧ v ∈ (sideOf C g k).1) ↔ (∃ k, Active C (f j) k ∧ v ∈ (sideOf C (f j) k).1) := by
        constructor
        · rintro ⟨k, hk, hv⟩
          have hkf := (hact_iff k).mpr hk
          have hs : sideOf C g k = sideOf C (f j) k := by
            simp only [sideOf, g, ← hfg k hkf]
          rw [hs] at hv; exact ⟨k, hkf, hv⟩
        · rintro ⟨k, hk, hv⟩
          have hkg := (hact_iff k).mp hk
          have hs : sideOf C g k = sideOf C (f j) k := by
            simp only [sideOf, g, ← hfg k hk]
          rw [← hs] at hv; exact ⟨k, hkg, hv⟩
      exact not_iff_not.mp (h1.trans (hiff.trans h2.symm))
    exact hne (hIof_inj heqI)
  let e : Fin 3 → Fin C.size := fun d => ⟨d.val, by omega⟩
  let gbit : Fin 3 → Fin 8 → Bool := fun d j => (f j (e d)) != (f 0 (e d))
  let mkMask : Fin 3 → Nat := fun d => bvMask (gbit d)
  have hmem35 : ∀ d : Fin 3, mkMask d ∈ masks35 := by
    intro d
    apply mem_masks35 (bvMask_lt (gbit d))
    · have := testBit_bvMask (gbit d) 0
      simpa [mkMask, gbit] using this
    · rw [countP_bvMask (gbit d)]
      have hbij_set : (Finset.univ.filter (fun j : Fin 8 => gbit d j = true)).card =
          (Finset.univ.filter (fun s : Fin C.size → Bool => s (e d) = !(f 0 (e d)))).card := by
        apply Finset.card_bij (fun j _ => f j)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, gbit, bne_iff_ne] at hj ⊢
          cases h0 : f 0 (e d) <;> cases h1 : f j (e d) <;> simp_all
        · intro j1 _ j2 _ h; exact hf_inj h
        · intro s hs
          obtain ⟨j, rfl⟩ := hf_bij.2 s
          refine ⟨j, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, gbit, bne_iff_ne] at hs ⊢
          cases h0 : f 0 (e d) <;> cases h1 : f j (e d) <;> simp_all
      rw [hbij_set]
      have h4 : ∀ (i : Fin C.size) (b : Bool),
          (Finset.univ.filter (fun s : Fin C.size → Bool => s i = b)).card = 4 := by
        intro i b
        have hcompl : (Finset.univ.filter (fun s : Fin C.size → Bool => s i = b)).card =
            (Finset.univ.filter (fun s : Fin C.size → Bool => s i = !b)).card := by
          apply Finset.card_bij (fun s _ k => if k = i then !s k else s k)
          · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; simp [hs]
          · intro s1 _ s2 _ h
            funext k; have hk := congrFun h k
            by_cases hki : k = i
            · subst hki; simp at hk; exact hk
            · simpa [hki] using hk
          · intro s hs
            refine ⟨fun k => if k = i then !s k else s k, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; simp [hs]
            · funext k; by_cases hki : k = i <;> simp [hki]
        have hsum : (Finset.univ.filter (fun s : Fin C.size → Bool => s i = b)).card +
            (Finset.univ.filter (fun s : Fin C.size → Bool => s i = !b)).card = 8 := by
          have : (Finset.univ.filter (fun s : Fin C.size → Bool => s i = b)) ∪
                 (Finset.univ.filter (fun s : Fin C.size → Bool => s i = !b)) = Finset.univ := by
            ext s; simp; cases s i <;> cases b <;> simp
          have hdisj : Disjoint (Finset.univ.filter (fun s : Fin C.size → Bool => s i = b))
                                (Finset.univ.filter (fun s : Fin C.size → Bool => s i = !b)) := by
            rw [Finset.disjoint_filter]; intro s _ h1 h2; rw [h1] at h2; cases b <;> simp at h2
          rw [← Finset.card_union_of_disjoint hdisj, this]
          simp [Fintype.card_bool, Fintype.card_fin, hsz3]
        omega
      exact h4 (e d) (!(f 0 (e d)))
  have hsep : isSep (mkMask 0) (mkMask 1) (mkMask 2) = true := by
    unfold isSep
    rw [List.all_eq_true]; intro i hi
    rw [List.all_eq_true]; intro j hj
    have hi8 : i < 8 := List.mem_range.mp hi
    have hj8 : j < 8 := List.mem_range.mp hj
    by_cases hij : i = j
    · simp [hij]
    · have hne_beq : (i == j) = false := beq_false_of_ne hij
      simp only [hne_beq, Bool.false_or]
      by_contra hsame
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hsame
      have h0 : gbit 0 ⟨i, hi8⟩ = gbit 0 ⟨j, hj8⟩ := by
        rw [← testBit_bvMask (gbit 0) ⟨i, hi8⟩, ← testBit_bvMask (gbit 0) ⟨j, hj8⟩]; exact hsame.1.1
      have h1 : gbit 1 ⟨i, hi8⟩ = gbit 1 ⟨j, hj8⟩ := by
        rw [← testBit_bvMask (gbit 1) ⟨i, hi8⟩, ← testBit_bvMask (gbit 1) ⟨j, hj8⟩]; exact hsame.1.2
      have h2 : gbit 2 ⟨i, hi8⟩ = gbit 2 ⟨j, hj8⟩ := by
        rw [← testBit_bvMask (gbit 2) ⟨i, hi8⟩, ← testBit_bvMask (gbit 2) ⟨j, hj8⟩]; exact hsame.2
      have hfeq : f ⟨i, hi8⟩ = f ⟨j, hj8⟩ := by
        funext k
        have hk3 : k.val < 3 := by omega
        have hk : k = e ⟨k.val, hk3⟩ := Fin.ext rfl
        rw [hk]
        have hgd : gbit ⟨k.val, hk3⟩ ⟨i, hi8⟩ = gbit ⟨k.val, hk3⟩ ⟨j, hj8⟩ := by
          interval_cases k.val
          · exact h0
          · exact h1
          · exact h2
        dsimp only [gbit] at hgd
        have hbx : ∀ a b c : Bool, (b != a) = (c != a) → b = c := by decide
        exact hbx _ _ _ hgd
      exact hij (congrArg Fin.val (hf_inj hfeq))
  have hne_masks : mkMask 0 ≠ mkMask 1 ∧ mkMask 0 ≠ mkMask 2 ∧ mkMask 1 ≠ mkMask 2 := by
    have hdiff : ∀ d1 d2 : Fin 3, d1 ≠ d2 → mkMask d1 ≠ mkMask d2 := by
      intro d1 d2 hne heq
      let target : Fin C.size → Bool := fun k => if k = e d1 then !(f 0 k) else f 0 k
      obtain ⟨j, hj⟩ := hf_bij.2 target
      have hbit := congrArg (fun m => m.testBit j.val) heq
      simp only [mkMask, testBit_bvMask] at hbit
      have hed : e d2 ≠ e d1 := fun h => hne (Fin.ext (congrArg Fin.val h).symm)
      simp only [gbit, hj, target, ite_true, hed, ite_false] at hbit
      cases f 0 (e d1) <;> cases f 0 (e d2) <;> simp at hbit
    exact ⟨hdiff 0 1 (by decide), hdiff 0 2 (by decide), hdiff 1 2 (by decide)⟩
  have hgetC : ∀ (j : Fin 8), comps.getD j.val 0 = bvMask (fun v => decide (v ∉ Iof j)) := by
    intro j
    rw [hcomps]
    have hjlen : j.val < (Ms.map (fun I => bvMask (fun v => decide (v ∉ I)))).length := by simp [hlen, j.isLt]
    rw [List.getD_eq_getElem _ _ hjlen]
    simp [Iof]
  have hcov_false := noCubeCover_elim hno (hmem35 0) (hmem35 1) (hmem35 2) hne_masks.1 hne_masks.2.1 hne_masks.2.2 hsep
  have hcov_true : coversTriple comps (mkMask 0) (mkMask 1) (mkMask 2) = true := by
    unfold coversTriple
    rw [List.all_eq_true]
    intro j hj
    have hj8 : j < 8 := List.mem_range.mp hj
    let jf : Fin 8 := ⟨j, hj8⟩
    rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro v
    rw [Nat.zero_testBit, Nat.testBit_land, hgetC jf]
    by_cases hv8 : v < 8
    · let vf : Fin 8 := ⟨v, hv8⟩
      rw [testBit_bvMask _ vf]
      by_cases hvI : vf ∈ Iof jf
      · simp [hvI]
      · simp only [hvI, not_false_eq_true, decide_true, Bool.true_and]
        obtain ⟨i, _, hvi⟩ := (hchar (Iof jf) (hIof_mem jf) vf).mp hvI
        have hi3 : i.val < 3 := by omega
        let d : Fin 3 := ⟨i.val, hi3⟩
        have hed : e d = i := Fin.ext rfl
        have hinter : (interBit comps (mkMask d) (gbit d jf)).testBit v = true := by
          rw [testBit_interBit _ _ _ vf, List.all_eq_true]
          intro j2 hj2
          have hj28 : j2 < 8 := List.mem_range.mp hj2
          let j2f : Fin 8 := ⟨j2, hj28⟩
          have ht2 : (mkMask d).testBit j2 = gbit d j2f := testBit_bvMask (gbit d) j2f
          rw [ht2]
          by_cases hsame : gbit d j2f = gbit d jf
          · simp only [hsame, beq_self_eq_true, Bool.not_true, Bool.false_or]
            rw [hgetC j2f, testBit_bvMask _ vf]
            have hf_eq : f j2f i = f jf i := by
              rw [← hed]
              simp only [gbit] at hsame
              cases f 0 (e d) <;> cases h1 : f j2f (e d) <;> cases h2 : f jf (e d) <;> simp_all
            have hside_eq : sideOf C (f j2f) i = sideOf C (f jf) i := by simp only [sideOf, hf_eq]
            have hv_not_j2 : vf ∉ Iof j2f :=
              (hchar (Iof j2f) (hIof_mem j2f) vf).mpr ⟨i, hall_act j2f i, hside_eq ▸ hvi⟩
            simp [hv_not_j2]
          · simp [hsame]
        have hu_true : ((if (mkMask 0).testBit j then interBit comps (mkMask 0) true else interBit comps (mkMask 0) false) |||
                        ((if (mkMask 1).testBit j then interBit comps (mkMask 1) true else interBit comps (mkMask 1) false) |||
                         (if (mkMask 2).testBit j then interBit comps (mkMask 2) true else interBit comps (mkMask 2) false))).testBit v = true := by
          simp only [Nat.testBit_lor]
          have htd : ∀ d' : Fin 3, (mkMask d').testBit j = gbit d' jf := fun d' => testBit_bvMask (gbit d') jf
          have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by
            have : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 := by omega
            rcases this with h0 | h1 | h2
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Or.inl (Fin.ext h1))
            · exact Or.inr (Or.inr (Fin.ext h2))
          rcases hd_cases with hd0 | hd1 | hd2
          · rw [hd0] at hinter; rw [htd 0]; cases hg0 : gbit 0 jf <;> rw [hg0] at hinter <;> simp [hinter]
          · rw [hd1] at hinter; rw [htd 1]; cases hg1 : gbit 1 jf <;> rw [hg1] at hinter <;> simp [hinter]
          · rw [hd2] at hinter; rw [htd 2]; cases hg2 : gbit 2 jf <;> rw [hg2] at hinter <;> simp [hinter]
        rw [Nat.testBit_xor, hu_true]
        have h255 : ∀ m < 8, (255 : Nat).testBit m = true := by decide
        rw [h255 v hv8]; rfl
    · have h8v : 8 ≤ v := by omega
      have hzero : (bvMask (fun w => decide (w ∉ Iof jf))).testBit v = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (bvMask_lt _) (Nat.pow_le_pow_right (n := 2) (by decide) h8v))
      rw [hzero]; rfl
  rw [hcov_false] at hcov_true
  exact Bool.false_ne_true hcov_true

end PEqualNP.Outside.L_meta_137999_aux

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_137999 :
    ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  exact PEqualNP.Outside.L_meta_137999_aux.refute_of_mis8_cube (fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6))
    [({0, 1, 4} : Finset (Fin 8)), ({0, 2, 4} : Finset (Fin 8)), ({1, 3, 4} : Finset (Fin 8)), ({2, 3, 4} : Finset (Fin 8)), ({1, 3, 5} : Finset (Fin 8)), ({2, 3, 5} : Finset (Fin 8)), ({0, 6} : Finset (Fin 8)), ({7} : Finset (Fin 8))]
    [236, 234, 229, 227, 213, 211, 190, 127]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
