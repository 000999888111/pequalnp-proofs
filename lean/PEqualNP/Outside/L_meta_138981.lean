import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138981_aux
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit

lemma replaceEarlier {n k : Nat} (U B : Finset (Fin n)) (G : Finset (Fin k))
    (i : Fin k) {f g : Fin k → Bool} (h : ∀ j, j < i → f j = g j) :
    sideTrue U B G i f = sideTrue U B G i g := by
  unfold sideTrue
  congr 1
  apply propext
  constructor
  · rintro (hb | ⟨j,hj,hi,hv⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨j,hj,hi,(h j hi).symm.trans hv⟩
  · rintro (hb | ⟨j,hj,hi,hv⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨j,hj,hi,(h j hi).trans hv⟩

lemma stableValue {n : Nat} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) (d e : Nat) (hd : i.val < d) (he : i.val < e) :
    C.gateValFuel U d i = C.gateValFuel U e i := by
  cases d with
  | zero => omega
  | succ d =>
    cases e with
    | zero => omega
    | succ e =>
      simp only [gateValFuel]
      apply congrArg₂ Bool.and
      all_goals
        apply replaceEarlier
        intro j hj
        have hji : j.val < i.val := hj
        exact stableValue C U j d e (by omega) (by omega)
termination_by i.val

lemma gateStep {n : Nat} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have h := stableValue C U i C.size (C.size+1) i.isLt (by omega)
  exact h

def sideBit {n : Nat} (C : AndCountCircuit n) (pick : Fin C.size → Bool) (U : Finset (Fin n)) (i : Fin C.size) :=
  if pick i then sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)
  else sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)

lemma sideCovered {n k : Nat} {U V W : Finset (Fin n)} (inc : ∀ v ∈ W, v ∈ U ∨ v ∈ V)
    (B : Finset (Fin n)) (G : Finset (Fin k)) (i : Fin k) {w u v : Fin k → Bool}
    (earlier : ∀ j, j < i → w j = true → u j = true ∨ v j = true)
    (h : sideTrue W B G i w = true) :
    sideTrue U B G i u = true ∨ sideTrue V B G i v = true := by
  simp only [sideTrue,decide_eq_true_eq] at h ⊢
  rcases h with ⟨x,hx,hW⟩ | ⟨j,hj,hji,hw⟩
  · rcases inc x hW with hU | hV
    · exact Or.inl (Or.inl ⟨x,hx,hU⟩)
    · exact Or.inr (Or.inl ⟨x,hx,hV⟩)
  · rcases earlier j hji hw with hU | hV
    · exact Or.inl (Or.inr ⟨j,hj,hji,hU⟩)
    · exact Or.inr (Or.inr ⟨j,hj,hji,hV⟩)

lemma gateCovered {n : Nat} (C : AndCountCircuit n) {U V W : Finset (Fin n)}
    {pick : Fin C.size → Bool} (inc : ∀ v ∈ W, v ∈ U ∨ v ∈ V) (same : sideBit C pick U = sideBit C pick V)
    (i : Fin C.size) (on : C.gateVal W i = true) : C.gateVal U i = true ∨ C.gateVal V i = true := by
  rw [gateStep] at on
  rw [gateStep C U i, gateStep C V i]
  simp only [Bool.and_eq_true] at on ⊢
  have prev : ∀ j, j < i → C.gateVal W j = true → C.gateVal U j = true ∨ C.gateVal V j = true := by
    intro j hji hj
    exact gateCovered C inc same j hj
  have left := sideCovered inc _ _ i prev on.1
  have right := sideCovered inc _ _ i prev on.2
  have eqSide := congrFun same i
  cases h : pick i with
  | true =>
    simp only [sideBit,h,ite_true] at eqSide
    have hu := left.elim id (fun h => eqSide.trans h)
    exact right.elim (fun t => Or.inl ⟨hu,t⟩) (fun t => Or.inr ⟨eqSide.symm.trans hu,t⟩)
  | false =>
    simp only [sideBit,h,Bool.false_eq_true,ite_false] at eqSide
    have hu := right.elim id (fun h => eqSide.trans h)
    exact left.elim (fun t => Or.inl ⟨t,hu⟩) (fun t => Or.inr ⟨t,eqSide.symm.trans hu⟩)
termination_by i.val

lemma outputCovered {n : Nat} (C : AndCountCircuit n) {U V W : Finset (Fin n)}
    {pick : Fin C.size → Bool} (inc : ∀ v ∈ W, v ∈ U ∨ v ∈ V) (same : sideBit C pick U = sideBit C pick V)
    (on : C.eval W = true) : C.eval U = true ∨ C.eval V = true := by
  simp only [eval,decide_eq_true_eq] at on ⊢
  rcases on with ⟨x,hx,hW⟩ | ⟨j,hj,hw⟩
  · rcases inc x hW with h | h
    · exact Or.inl (Or.inl ⟨x,hx,h⟩)
    · exact Or.inr (Or.inl ⟨x,hx,h⟩)
  · rcases gateCovered C inc same j hw with h | h
    · exact Or.inl (Or.inr ⟨j,hj,h⟩)
    · exact Or.inr (Or.inr ⟨j,hj,h⟩)

lemma distinguish {n : Nat} (C : AndCountCircuit n) (pick : Fin C.size → Bool)
    (sets : Fin 7 → Finset (Fin n)) (different : Function.Injective sets)
    (edge : ∀ j, C.eval (sets j) = false ∧ ∀ v : Fin n, v ∉ sets j → C.eval (insert v (sets j)) = true) :
    Function.Injective (fun j => sideBit C pick (sets j)) := by
  have fold {j k : Fin 7} (same : sideBit C pick (sets j) = sideBit C pick (sets k)) : sets k ⊆ sets j := by
    intro v hv
    by_contra missing
    have inc : ∀ z ∈ insert v (sets j), z ∈ sets j ∨ z ∈ sets k := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact Or.inr hv
      · exact Or.inl h
    rcases outputCovered C inc same ((edge j).2 v missing) with h | h
    · rw [(edge j).1] at h
      contradiction
    · rw [(edge k).1] at h
      contradiction
  intro j k h
  exact different (Finset.Subset.antisymm (fold h.symm) (fold h))

abbrev bitAt {width : Nat} (w : Nat) (j : Fin width) := w.testBit j.val

def sliceFirst (a : Nat) (u : Bool) : Finset (Fin 7) := Finset.univ.filter fun j => bitAt a j = u

def sliceTwo (a b : Nat) (u v : Bool) : Finset (Fin 7) :=
  Finset.univ.filter fun j => bitAt a j = u ∧ bitAt b j = v

def firstOK (a : Nat) := decide (∀ u : Bool, (sliceFirst a u).card ≤ 4)
def twoOK (a b : Nat) := decide (∀ u v : Bool, (sliceTwo a b u v).card ≤ 2)
def threeOK (a b c : Nat) := decide (∀ i j : Fin 7,
  bitAt a i = bitAt a j → bitAt b i = bitAt b j → bitAt c i = bitAt c j → i = j)

def distinguishThree (a b c : Nat) :=
  Function.Injective (fun j : Fin 7 => (bitAt a j, bitAt b j, bitAt c j))

set_option maxHeartbeats 0 in
lemma criteria {a b c : Nat} (h : distinguishThree a b c) :
    firstOK a = true ∧ twoOK a b = true ∧ threeOK a b c = true := by
  refine ⟨?_,?_,?_⟩
  all_goals apply decide_eq_true
  · intro u
    let f : sliceFirst a u → Bool × Bool := fun j => (bitAt b j.val,bitAt c j.val)
    have inj : Function.Injective f := by
      intro x y he
      have hx := (Finset.mem_filter.mp x.property).2
      have hy := (Finset.mem_filter.mp y.property).2
      exact Subtype.ext (h (Prod.ext (hx.trans hy.symm) he))
    have bound := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe] at bound
    exact bound
  · intro u v
    let f : sliceTwo a b u v → Bool := fun j => bitAt c j.val
    have inj : Function.Injective f := by
      intro x y he
      obtain ⟨hx,hy⟩ := (Finset.mem_filter.mp x.property).2
      obtain ⟨tx,ty⟩ := (Finset.mem_filter.mp y.property).2
      exact Subtype.ext (h (Prod.ext (hx.trans tx.symm) (Prod.ext (hy.trans ty.symm) he)))
    have bound := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe] at bound
    exact bound
  · intro i j ha hb hc
    exact h (Prod.ext ha (Prod.ext hb hc))

def grow (raw : List Nat) (g : Nat) := (raw ++ raw.map (fun w => w ||| g)).eraseDups

def positiveOnly (a : Nat) (u : Fin 2) := decide ((∀ j : Fin 7, bitAt a j = false) ∧ a.testBit (7+u.val) = true)

def coversOutput (x y z : Nat) := decide (∀ u : Fin 2, positiveOnly x u = true ∨ positiveOnly y u = true ∨ positiveOnly z u = true)

def pop7 (x : Nat) : Nat :=
  Nat.add
    (Nat.add (Nat.add (Nat.land x 1) (Nat.land (Nat.shiftRight x 1) 1))
             (Nat.add (Nat.land (Nat.shiftRight x 2) 1) (Nat.land (Nat.shiftRight x 3) 1)))
    (Nat.add (Nat.add (Nat.land (Nat.shiftRight x 4) 1) (Nat.land (Nat.shiftRight x 5) 1))
             (Nat.land (Nat.shiftRight x 6) 1))

def leOne7 (x : Nat) : Bool :=
  let m := Nat.mod x 128
  Nat.beq (Nat.land m (Nat.sub m 1)) 0

def fastPos0 (a : Nat) : Bool := Nat.beq (Nat.mod a 128) 0 && Nat.testBit a 7
def fastPos1 (a : Nat) : Bool := Nat.beq (Nat.mod a 128) 0 && Nat.testBit a 8

def fastCovers (x y z : Nat) : Bool :=
  (fastPos0 x || fastPos0 y || fastPos0 z) && (fastPos1 x || fastPos1 y || fastPos1 z)

def fastFirst7 (a : Nat) : Bool :=
  let am := Nat.mod a 128
  let an := Nat.sub 127 am
  Nat.ble (pop7 am) 4 && Nat.ble (pop7 an) 4

def fastTwo7 (a b : Nat) : Bool :=
  let am := Nat.mod a 128
  let an := Nat.sub 127 am
  let bm := Nat.mod b 128
  let bn := Nat.sub 127 bm
  Nat.ble (pop7 (Nat.mod (Nat.land am bm) 128)) 2 && Nat.ble (pop7 (Nat.mod (Nat.land am bn) 128)) 2 &&
  Nat.ble (pop7 (Nat.mod (Nat.land an bm) 128)) 2 && Nat.ble (pop7 (Nat.mod (Nat.land an bn) 128)) 2

def fastThree7 (a b c : Nat) : Bool :=
  let am := Nat.mod a 128
  let an := Nat.sub 127 am
  let bm := Nat.mod b 128
  let bn := Nat.sub 127 bm
  let cm := Nat.mod c 128
  let cn := Nat.sub 127 cm
  leOne7 (Nat.land (Nat.land am bm) cm) && leOne7 (Nat.land (Nat.land am bm) cn) &&
  leOne7 (Nat.land (Nat.land am bn) cm) && leOne7 (Nat.land (Nat.land am bn) cn) &&
  leOne7 (Nat.land (Nat.land an bm) cm) && leOne7 (Nat.land (Nat.land an bm) cn) &&
  leOne7 (Nat.land (Nat.land an bn) cm) && leOne7 (Nat.land (Nat.land an bn) cn)

lemma bitAt_mod7 (a : Nat) (j : Fin 7) : bitAt (a % 128) j = bitAt a j := by
  change (a % (2 ^ 7)).testBit j.val = a.testBit j.val
  rw [Nat.testBit_mod_two_pow]
  simp [j.isLt]

lemma bitAt_inv7 : ∀ (w : Fin 128) (j : Fin 7), bitAt (127 - w.val) j = !(bitAt w.val j) := by
  decide +kernel

lemma bitAt_comp7 (a : Nat) (j : Fin 7) : bitAt (127 - a % 128) j = !(bitAt a j) := by
  have h := bitAt_inv7 ⟨a % 128, Nat.mod_lt _ (by decide)⟩ j
  simpa [bitAt_mod7] using h

lemma pop7_le4 : ∀ w : Fin 128,
    (Finset.univ.filter fun j : Fin 7 => bitAt w.val j = true).card ≤ 4 →
    Nat.ble (pop7 w.val) 4 = true := by
  decide +kernel

lemma pop7_le2 : ∀ w : Fin 128,
    (Finset.univ.filter fun j : Fin 7 => bitAt w.val j = true).card ≤ 2 →
    Nat.ble (pop7 w.val) 2 = true := by
  decide +kernel

lemma inj_imp_leOne7 : ∀ w : Fin 128,
    (∀ i j : Fin 7, bitAt w.val i = true → bitAt w.val j = true → i = j) →
    leOne7 w.val = true := by
  decide +kernel

lemma empty_imp_zero7 : ∀ w : Fin 128,
    (∀ j : Fin 7, bitAt w.val j = false) → Nat.beq w.val 0 = true := by
  decide +kernel

lemma fastPos0Of {a : Nat} (h : positiveOnly a 0 = true) : fastPos0 a = true := by
  obtain ⟨hj, ht⟩ := of_decide_eq_true h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨empty_imp_zero7 ⟨a % 128, Nat.mod_lt _ (by decide)⟩ ?_, ht⟩
  intro j
  exact (bitAt_mod7 a j).trans (hj j)

lemma fastPos1Of {a : Nat} (h : positiveOnly a 1 = true) : fastPos1 a = true := by
  obtain ⟨hj, ht⟩ := of_decide_eq_true h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨empty_imp_zero7 ⟨a % 128, Nat.mod_lt _ (by decide)⟩ ?_, ht⟩
  intro j
  exact (bitAt_mod7 a j).trans (hj j)

lemma fastCoversOf {x y z : Nat} (h : coversOutput x y z = true) : fastCovers x y z = true := by
  have hall := of_decide_eq_true h
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rcases hall 0 with hp | hp | hp
    · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (fastPos0Of hp))))
    · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr (fastPos0Of hp))))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (fastPos0Of hp))
  · rcases hall 1 with hp | hp | hp
    · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (fastPos1Of hp))))
    · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr (fastPos1Of hp))))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (fastPos1Of hp))

lemma fastFirst7Of {a : Nat} (h : firstOK a = true) : fastFirst7 a = true := by
  have hall := of_decide_eq_true h
  have hT : Nat.ble (pop7 (a % 128)) 4 = true := by
    apply pop7_le4 ⟨a % 128, Nat.mod_lt _ (by decide)⟩
    have eq : (Finset.univ.filter fun j : Fin 7 => bitAt (a % 128) j = true) = sliceFirst a true := by
      ext j
      simp [sliceFirst, bitAt_mod7]
    rw [eq]
    exact hall true
  have hF : Nat.ble (pop7 (127 - a % 128)) 4 = true := by
    have hlt : 127 - a % 128 < 128 := by omega
    apply pop7_le4 ⟨127 - a % 128, hlt⟩
    have eq : (Finset.univ.filter fun j : Fin 7 => bitAt (127 - a % 128) j = true) = sliceFirst a false := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceFirst, bitAt_comp7]
      cases bitAt a j <;> simp
    rw [eq]
    exact hall false
  exact Bool.and_eq_true_iff.mpr ⟨hT, hF⟩

lemma fastTwo7_branch {a b x y : Nat} {u v : Bool}
    (hx : ∀ j : Fin 7, bitAt x j = if u then bitAt a j else !(bitAt a j))
    (hy : ∀ j : Fin 7, bitAt y j = if v then bitAt b j else !(bitAt b j))
    (hcard : (sliceTwo a b u v).card ≤ 2) :
    Nat.ble (pop7 ((x &&& y) % 128)) 2 = true := by
  apply pop7_le2 ⟨(x &&& y) % 128, Nat.mod_lt _ (by decide)⟩
  have eq : (Finset.univ.filter fun j : Fin 7 => bitAt ((x &&& y) % 128) j = true) = sliceTwo a b u v := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceTwo, bitAt_mod7]
    have hand : bitAt (x &&& y) j = (bitAt x j && bitAt y j) := Nat.testBit_and x y j.val
    rw [hand, hx j, hy j]
    cases u <;> cases v <;> cases bitAt a j <;> cases bitAt b j <;> simp
  rw [eq]
  exact hcard

lemma fastTwo7Of {a b : Nat} (h : twoOK a b = true) : fastTwo7 a b = true := by
  have hall := of_decide_eq_true h
  have haT : ∀ j : Fin 7, bitAt (a % 128) j = bitAt a j := bitAt_mod7 a
  have haF : ∀ j : Fin 7, bitAt (127 - a % 128) j = !(bitAt a j) := bitAt_comp7 a
  have hbT : ∀ j : Fin 7, bitAt (b % 128) j = bitAt b j := bitAt_mod7 b
  have hbF : ∀ j : Fin 7, bitAt (127 - b % 128) j = !(bitAt b j) := bitAt_comp7 b
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact fastTwo7_branch (u := true) (v := true) haT hbT (hall true true)
  · exact fastTwo7_branch (u := true) (v := false) haT hbF (hall true false)
  · exact fastTwo7_branch (u := false) (v := true) haF hbT (hall false true)
  · exact fastTwo7_branch (u := false) (v := false) haF hbF (hall false false)

lemma fastThree7_branch {a b c x y z : Nat} {u v w : Bool}
    (hx : ∀ j : Fin 7, bitAt x j = if u then bitAt a j else !(bitAt a j))
    (hy : ∀ j : Fin 7, bitAt y j = if v then bitAt b j else !(bitAt b j))
    (hz : ∀ j : Fin 7, bitAt z j = if w then bitAt c j else !(bitAt c j))
    (hinj : ∀ i j : Fin 7, bitAt a i = bitAt a j → bitAt b i = bitAt b j → bitAt c i = bitAt c j → i = j) :
    leOne7 (x &&& y &&& z) = true := by
  have hm := inj_imp_leOne7 ⟨(x &&& y &&& z) % 128, Nat.mod_lt _ (by decide)⟩ (by
    intro i j hi hj
    have fold {t s : Bool} (hs : (if t then s else !s) = true) : s = t := by
      cases t <;> cases s <;> simp_all
    have hbit (k : Fin 7) (hk : bitAt ((x &&& y &&& z) % 128) k = true) :
        bitAt a k = u ∧ bitAt b k = v ∧ bitAt c k = w := by
      rw [bitAt_mod7] at hk
      have h1 : bitAt (x &&& y &&& z) k = (bitAt x k && bitAt y k && bitAt z k) := by
        change ((x &&& y) &&& z).testBit k.val = _
        rw [Nat.testBit_and, Nat.testBit_and]
      rw [h1, hx k, hy k, hz k] at hk
      simp only [Bool.and_eq_true] at hk
      exact ⟨fold hk.1.1, fold hk.1.2, fold hk.2⟩
    obtain ⟨hai, hbi, hci⟩ := hbit i hi
    obtain ⟨haj, hbj, hcj⟩ := hbit j hj
    exact hinj i j (hai.trans haj.symm) (hbi.trans hbj.symm) (hci.trans hcj.symm))
  have heq : leOne7 ((x &&& y &&& z) % 128) = leOne7 (x &&& y &&& z) := by
    simp only [leOne7]
    have hmod : Nat.mod ((x &&& y &&& z) % 128) 128 = Nat.mod (x &&& y &&& z) 128 := Nat.mod_mod _ 128
    rw [hmod]
  exact heq ▸ hm

lemma fastThree7Of {a b c : Nat} (h : threeOK a b c = true) : fastThree7 a b c = true := by
  have hall := of_decide_eq_true h
  have haT : ∀ j : Fin 7, bitAt (a % 128) j = bitAt a j := bitAt_mod7 a
  have haF : ∀ j : Fin 7, bitAt (127 - a % 128) j = !(bitAt a j) := bitAt_comp7 a
  have hbT : ∀ j : Fin 7, bitAt (b % 128) j = bitAt b j := bitAt_mod7 b
  have hbF : ∀ j : Fin 7, bitAt (127 - b % 128) j = !(bitAt b j) := bitAt_comp7 b
  have hcT : ∀ j : Fin 7, bitAt (c % 128) j = bitAt c j := bitAt_mod7 c
  have hcF : ∀ j : Fin 7, bitAt (127 - c % 128) j = !(bitAt c j) := bitAt_comp7 c
  simp only [fastThree7, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact fastThree7_branch (u := true) (v := true) (w := true) haT hbT hcT hall
  · exact fastThree7_branch (u := true) (v := true) (w := false) haT hbT hcF hall
  · exact fastThree7_branch (u := true) (v := false) (w := true) haT hbF hcT hall
  · exact fastThree7_branch (u := true) (v := false) (w := false) haT hbF hcF hall
  · exact fastThree7_branch (u := false) (v := true) (w := true) haF hbT hcT hall
  · exact fastThree7_branch (u := false) (v := true) (w := false) haF hbT hcF hall
  · exact fastThree7_branch (u := false) (v := false) (w := true) haF hbF hcT hall
  · exact fastThree7_branch (u := false) (v := false) (w := false) haF hbF hcF hall

def dedupB : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => if acc.any (Nat.beq x) then dedupB xs acc else dedupB xs (x :: acc)

lemma mem_dedupB {xs acc : List Nat} {z : Nat} : z ∈ dedupB xs acc ↔ z ∈ acc ∨ z ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [dedupB]
  | cons x xs ih =>
    simp only [dedupB]
    split_ifs with h
    · rw [ih]
      obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp h
      have hxy : x = y := Nat.beq_eq.mp heq
      subst hxy
      constructor
      · rintro (hz | hz)
        · exact Or.inl hz
        · exact Or.inr (List.mem_cons_of_mem _ hz)
      · rintro (hz | hz)
        · exact Or.inl hz
        · rcases List.mem_cons.mp hz with rfl | hmem
          · exact Or.inl hy
          · exact Or.inr hmem
    · rw [ih, List.mem_cons, List.mem_cons]
      constructor
      · rintro ((rfl | hz) | hz)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hz
        · exact Or.inr (Or.inr hz)
      · rintro (hz | (rfl | hz))
        · exact Or.inl (Or.inr hz)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hz

def grow1 (raw : List Nat) (g : Nat) : List Nat :=
  dedupB (raw.map (fun w => Nat.lor w g)) raw

lemma mem_grow1 {pool : List Nat} {g z : Nat} (h : z ∈ grow pool g) : z ∈ grow1 pool g := by
  rw [grow1, mem_dedupB]
  have h' : z ∈ (pool ++ pool.map (fun w => w ||| g)).eraseDups := h
  rw [List.mem_eraseDups, List.mem_append, List.mem_map] at h'
  rcases h' with hz | ⟨v, hv, rfl⟩
  · exact Or.inl hz
  · exact Or.inr (List.mem_map.mpr ⟨v, hv, rfl⟩)

def grow2Filter (one : List Nat) (g : Nat) (p : Nat → Bool) : List Nat :=
  (one.filter p) ++ ((one.map (fun w => Nat.lor w g)).filter p)

lemma mem_grow2Filter {raw : List Nat} {g1 g2 z : Nat} {p : Nat → Bool}
    (hz : z ∈ grow (grow raw g1) g2) (hp : p z = true) :
    z ∈ grow2Filter (grow1 raw g1) g2 p := by
  rw [grow2Filter, List.mem_append]
  have hz' : z ∈ (grow raw g1 ++ (grow raw g1).map (fun w => w ||| g2)).eraseDups := hz
  rw [List.mem_eraseDups, List.mem_append, List.mem_map] at hz'
  rcases hz' with h1 | ⟨v, hv, rfl⟩
  · exact Or.inl (List.mem_filter.mpr ⟨mem_grow1 h1, hp⟩)
  · exact Or.inr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v, mem_grow1 hv, rfl⟩, hp⟩)

def permitted (a b c d e : Nat) := fastThree7 a c e && fastThree7 a d e && fastThree7 b c e && fastThree7 b d e

def pairWhere (xs : List Nat) (p : Nat → Nat → Bool) :=
  xs.any fun a => xs.any fun b => Nat.ble a b && p a b

lemma pairWhereOf {xs : List Nat} {p : Nat → Nat → Bool} {a b : Nat}
    (sym : ∀ x y, p x y = p y x) (ha : a ∈ xs) (hb : b ∈ xs) (ok : p a b = true) :
    pairWhere xs p = true := by
  simp only [pairWhere, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq]
  rcases Nat.le_total a b with h | h
  · exact ⟨a,ha,b,hb,h,ok⟩
  · exact ⟨b,hb,a,ha,h,(sym b a).trans ok⟩

lemma permittedAB (a b c d : Nat) : permitted a b c d = permitted b a c d := by
  funext e
  simp only [permitted]
  ac_rfl

lemma permittedCD (a b c d : Nat) : permitted a b c d = permitted a b d c := by
  funext e
  simp only [permitted]
  ac_rfl

def thirdStage (x y : Nat) (last : List Nat) :=
  pairWhere last (fun e f => fastCovers x y (Nat.land e f))

def secondTrial (one : List Nat) (a b c d : Nat) :=
  thirdStage (Nat.land a b) (Nat.land c d) (grow2Filter one (Nat.land c d) (permitted a b c d))

lemma secondAB (one : List Nat) (a b c d : Nat) : secondTrial one a b c d = secondTrial one b a c d := by
  unfold secondTrial
  have hc : Nat.land a b = Nat.land b a := Nat.and_comm a b
  rw [hc, permittedAB a b c d]

lemma secondCD (one : List Nat) (a b c d : Nat) : secondTrial one a b c d = secondTrial one a b d c := by
  unfold secondTrial
  have hc : Nat.land c d = Nat.land d c := Nat.and_comm c d
  rw [hc, permittedCD a b c d]

def firstTrial (raw : List Nat) (a b : Nat) :=
  let one := grow1 raw (Nat.land a b)
  pairWhere (one.filter (fun u => fastTwo7 a u && fastTwo7 b u)) (secondTrial one a b)

lemma firstAB (raw : List Nat) (a b : Nat) : firstTrial raw a b = firstTrial raw b a := by
  have filterEq : (fun u => fastTwo7 a u && fastTwo7 b u) = (fun u => fastTwo7 b u && fastTwo7 a u) :=
    funext fun u => Bool.and_comm _ _
  have hc : Nat.land a b = Nat.land b a := Nat.and_comm a b
  have trialEq : secondTrial (grow1 raw (Nat.land b a)) a b = secondTrial (grow1 raw (Nat.land b a)) b a := by
    funext c d
    exact secondAB _ a b c d
  change pairWhere ((grow1 raw (Nat.land a b)).filter (fun u => fastTwo7 a u && fastTwo7 b u))
      (secondTrial (grow1 raw (Nat.land a b)) a b) =
    pairWhere ((grow1 raw (Nat.land b a)).filter (fun u => fastTwo7 b u && fastTwo7 a u))
      (secondTrial (grow1 raw (Nat.land b a)) b a)
  rw [hc, filterEq, trialEq]

def maskSearch (raw : List Nat) := pairWhere (raw.filter fastFirst7) (firstTrial raw)


lemma permittedOf {a b c d e : Nat} (ac : distinguishThree a c e) (ad : distinguishThree a d e)
    (bc : distinguishThree b c e) (bd : distinguishThree b d e) : permitted a b c d e = true := by
  simp only [permitted,Bool.and_eq_true]
  exact ⟨⟨⟨fastThree7Of (criteria ac).2.2, fastThree7Of (criteria ad).2.2⟩,
    fastThree7Of (criteria bc).2.2⟩, fastThree7Of (criteria bd).2.2⟩

lemma searchWitness {raw : List Nat} {a b c d e f : Nat} (ha : a ∈ raw) (hb : b ∈ raw)
    (hc : c ∈ grow raw (a &&& b)) (hd : d ∈ grow raw (a &&& b))
    (he : e ∈ grow (grow raw (a &&& b)) (c &&& d)) (hf : f ∈ grow (grow raw (a &&& b)) (c &&& d))
    (ac : distinguishThree a c e) (ad : distinguishThree a d e)
    (bc : distinguishThree b c e) (bd : distinguishThree b d e)
    (afc : distinguishThree a c f) (afd : distinguishThree a d f)
    (bfc : distinguishThree b c f) (bfd : distinguishThree b d f)
    (zero : coversOutput (a &&& b) (c &&& d) (e &&& f) = true) : maskSearch raw = true := by
  have left := permittedOf ac ad bc bd
  have right := permittedOf afc afd bfc bfd
  obtain ⟨aOne,acTwo,_⟩ := criteria ac
  obtain ⟨_,adTwo,_⟩ := criteria ad
  obtain ⟨bOne,bcTwo,_⟩ := criteria bc
  obtain ⟨_,bdTwo,_⟩ := criteria bd
  unfold maskSearch
  apply pairWhereOf (firstAB raw) (List.mem_filter.mpr ⟨ha, fastFirst7Of aOne⟩) (List.mem_filter.mpr ⟨hb, fastFirst7Of bOne⟩)
  unfold firstTrial
  apply pairWhereOf (secondCD _ a b)
    (List.mem_filter.mpr ⟨mem_grow1 hc, Bool.and_eq_true_iff.mpr ⟨fastTwo7Of acTwo, fastTwo7Of bcTwo⟩⟩)
    (List.mem_filter.mpr ⟨mem_grow1 hd, Bool.and_eq_true_iff.mpr ⟨fastTwo7Of adTwo, fastTwo7Of bdTwo⟩⟩)
  unfold secondTrial thirdStage
  apply pairWhereOf (fun x y => congrArg (fastCovers (Nat.land a b) (Nat.land c d)) (Nat.and_comm x y))
    (mem_grow2Filter he left) (mem_grow2Filter hf right)
  exact fastCoversOf zero

structure ClosedMasks (pool : List Nat) : Prop where
  zero : 0 ∈ pool
  join : ∀ x ∈ pool, ∀ y ∈ pool, x ||| y ∈ pool

lemma memGrow {pool : List Nat} {g w : Nat} : w ∈ grow pool g ↔
    w ∈ pool ∨ ∃ v ∈ pool, v ||| g = w := by simp [grow]

lemma growClosed {pool : List Nat} (h : ClosedMasks pool) (g : Nat) : ClosedMasks (grow pool g) := by
  refine ⟨memGrow.mpr (Or.inl h.zero),?_⟩
  intro x hx y hy
  rcases memGrow.mp hx with hx | ⟨a,ha,rfl⟩ <;> rcases memGrow.mp hy with hy | ⟨b,hb,rfl⟩
  · exact memGrow.mpr (Or.inl (h.join _ hx _ hy))
  · exact memGrow.mpr (Or.inr ⟨_,h.join _ hx _ hb,Nat.or_assoc ..⟩)
  · exact memGrow.mpr (Or.inr ⟨_,h.join _ ha _ hy,by ac_rfl⟩)
  · refine memGrow.mpr (Or.inr ⟨_,h.join _ ha _ hb,?_⟩)
    calc
      (a ||| b) ||| g = (a ||| b) ||| (g ||| g) := by rw [Nat.or_self]
      _ = (a ||| g) ||| (b ||| g) := by ac_rfl

lemma gateMemGrow {pool : List Nat} (h : ClosedMasks pool) (g : Nat) : g ∈ grow pool g :=
  memGrow.mpr (Or.inr ⟨0,h.zero,by simp⟩)

lemma maskUnion {α : Type} [DecidableEq α] {pool : List Nat} (closed : ClosedMasks pool)
    (p : α → Fin 9 → Prop) (S : Finset α)
    (covers : ∀ a ∈ S, ∃ m ∈ pool, ∀ j : Fin 9, bitAt m j = true ↔ p a j) :
    ∃ m ∈ pool, ∀ j : Fin 9, bitAt m j = true ↔ ∃ a ∈ S, p a j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,closed.zero,by simp [bitAt]⟩
  | @insert x t fresh ih =>
    obtain ⟨a,ha,ea⟩ := covers x (Finset.mem_insert_self ..)
    obtain ⟨b,hb,eb⟩ := ih (fun v hv => covers v (Finset.mem_insert_of_mem hv))
    refine ⟨a ||| b,closed.join _ ha _ hb,?_⟩
    intro j
    change (a ||| b).testBit j.val = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true]
    change (bitAt a j = true ∨ bitAt b j = true) ↔ _
    rw [ea, eb,Finset.exists_mem_insert]

open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit

lemma sideInPool {n : Nat} (C : AndCountCircuit n) (rows : Fin 9 → Finset (Fin n))
    {pool : List Nat} (closed : ClosedMasks pool)
    (inputs : ∀ x : Fin n, ∃ m ∈ pool, ∀ j, bitAt m j = true ↔ x ∈ rows j)
    (i : Fin C.size) (B : Finset (Fin n)) (G : Finset (Fin C.size))
    (earlier : ∀ v : Fin C.size, v < i → ∃ m ∈ pool, ∀ j, bitAt m j = C.gateVal (rows j) v) :
    ∃ m ∈ pool, ∀ j, bitAt m j = sideTrue (rows j) B G i (C.gateVal (rows j)) := by
  obtain ⟨a,ha,ea⟩ := maskUnion closed (fun x j => x ∈ rows j) B (fun x _ => inputs x)
  have gates : ∀ v ∈ G.filter (fun v => v < i), ∃ m ∈ pool, ∀ j, bitAt m j = true ↔ C.gateVal (rows j) v = true := by
    intro v hv
    obtain ⟨m,hm,same⟩ := earlier v (Finset.mem_filter.mp hv).2
    exact ⟨m,hm,fun j => by rw [same]⟩
  obtain ⟨b,hb,eb⟩ := maskUnion closed (fun v j => C.gateVal (rows j) v = true) _ gates
  refine ⟨a ||| b,closed.join _ ha _ hb,?_⟩
  intro j
  apply Bool.eq_iff_iff.mpr
  change (a ||| b).testBit j.val = true ↔ _
  rw [Nat.testBit_or,Bool.or_eq_true]
  change (bitAt a j = true ∨ bitAt b j = true) ↔ _
  rw [ea,eb]
  simp only [sideTrue,decide_eq_true_eq,Finset.mem_filter]
  constructor
  · rintro (h | ⟨v,⟨hv,hi⟩,on⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v,hv,hi,on⟩
  · rintro (h | ⟨v,hv,hi,on⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v,⟨hv,hi⟩,on⟩

open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit

abbrev leftValue {n : Nat} (C : AndCountCircuit n) (rows : Fin 7 → Finset (Fin n)) (i : Fin C.size) (j : Fin 7) :=
  sideTrue (rows j) (C.leftVars i) (C.leftGates i) i (C.gateVal (rows j))
abbrev rightValue {n : Nat} (C : AndCountCircuit n) (rows : Fin 7 → Finset (Fin n)) (i : Fin C.size) (j : Fin 7) :=
  sideTrue (rows j) (C.rightVars i) (C.rightGates i) i (C.gateVal (rows j))

lemma tripleCode {n : Nat} (C : AndCountCircuit n) (rows : Fin 7 → Finset (Fin n))
    (i₀ i₁ i₂ : Fin C.size) (all : ∀ i, i = i₀ ∨ i = i₁ ∨ i = i₂)
    (pick : Fin C.size → Bool) (inj : Function.Injective (fun j => sideBit C pick (rows j)))
    {a b c : Nat} (ha : ∀ j, bitAt a j = sideBit C pick (rows j) i₀)
    (hb : ∀ j, bitAt b j = sideBit C pick (rows j) i₁)
    (hc : ∀ j, bitAt c j = sideBit C pick (rows j) i₂) : distinguishThree a b c := by
  intro x y eq
  apply inj
  funext i
  rcases all i with rfl | rfl | rfl
  · exact (ha x).symm.trans ((congrArg Prod.fst eq).trans (ha y))
  · exact (hb x).symm.trans ((congrArg (fun p => p.2.1) eq).trans (hb y))
  · exact (hc x).symm.trans ((congrArg (fun p => p.2.2) eq).trans (hc y))

def liftIndex (j : Fin 7) : Fin 9 := ⟨j.val, by have := j.isLt; omega⟩

def positiveIndex (u : Fin 2) : Fin 9 := ⟨7+u.val, by have := u.isLt; omega⟩

lemma circuitProfile {n : Nat} (C : AndCountCircuit n) (small : C.size ≤ 3)
    (samples : Fin 9 → Finset (Fin n)) (rows : Fin 7 → Finset (Fin n))
    (extendsRow : ∀ j, samples (liftIndex j) = rows j) (different : Function.Injective rows)
    (edge : ∀ j, C.eval (rows j) = false ∧ ∀ v : Fin n, v ∉ rows j → C.eval (insert v (rows j)) = true)
    (cover : ∀ v : Fin n, ∃ j, v ∈ rows j) (positive : ∀ u : Fin 2, C.eval (samples (positiveIndex u)) = true)
    (raw : List Nat) (closed : ClosedMasks raw)
    (inputs : ∀ x : Fin n, ∃ m ∈ raw, ∀ j, bitAt m j = true ↔ x ∈ samples j) : maskSearch raw = true := by
  have signature := distinguish C (fun _ => true) rows different edge
  have bound : 7 ≤ 2^C.size := by simpa using Fintype.card_le_of_injective _ signature
  have three : C.size = 3 := by
    by_contra bad
    have two : C.size ≤ 2 := by omega
    have pow : 2^C.size ≤ 2^2 := Nat.pow_le_pow_right (by decide) two
    omega
  let i₀ : Fin C.size := ⟨0,by omega⟩
  let i₁ : Fin C.size := ⟨1,by omega⟩
  let i₂ : Fin C.size := ⟨2,by omega⟩
  have all : ∀ i : Fin C.size, i = i₀ ∨ i = i₁ ∨ i = i₂ := by
    intro i
    have h := i.isLt
    have alt : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases alt with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have prev₀ : ∀ i : Fin C.size, i < i₀ → ∃ m ∈ raw, ∀ j, bitAt m j = C.gateVal (samples j) i := by
    intro i hi
    exact (Nat.not_lt_zero _ hi).elim
  obtain ⟨a,ha,ea⟩ := sideInPool C samples closed inputs i₀ (C.leftVars i₀) (C.leftGates i₀) prev₀
  obtain ⟨b,hb,eb⟩ := sideInPool C samples closed inputs i₀ (C.rightVars i₀) (C.rightGates i₀) prev₀
  let one := grow raw (a &&& b)
  have oneClosed : ClosedMasks one := growClosed closed _
  have oneInputs : ∀ x : Fin n, ∃ m ∈ one, ∀ j, bitAt m j = true ↔ x ∈ samples j := by
    intro x; obtain ⟨m,h,s⟩ := inputs x; exact ⟨m,memGrow.mpr (Or.inl h),s⟩
  have zeroValue (j) : bitAt (a &&& b) j = C.gateVal (samples j) i₀ := by
    rw [gateStep]; exact (Nat.testBit_and a b j.val).trans (congrArg₂ Bool.and (ea j) (eb j))
  have prev₁ : ∀ i : Fin C.size, i < i₁ → ∃ m ∈ one, ∀ j, bitAt m j = C.gateVal (samples j) i := by
    intro i hi
    have h : i.val < 1 := hi
    have eq : i = i₀ := Fin.ext (by change i.val = 0; omega)
    subst i; exact ⟨a &&& b,gateMemGrow closed _,zeroValue⟩
  obtain ⟨c,hc,ec⟩ := sideInPool C samples oneClosed oneInputs i₁ (C.leftVars i₁) (C.leftGates i₁) prev₁
  obtain ⟨d,hd,ed⟩ := sideInPool C samples oneClosed oneInputs i₁ (C.rightVars i₁) (C.rightGates i₁) prev₁
  let two := grow one (c &&& d)
  have twoClosed : ClosedMasks two := growClosed oneClosed _
  have twoInputs : ∀ x : Fin n, ∃ m ∈ two, ∀ j, bitAt m j = true ↔ x ∈ samples j := by
    intro x; obtain ⟨m,h,s⟩ := oneInputs x; exact ⟨m,memGrow.mpr (Or.inl h),s⟩
  have oneValue (j) : bitAt (c &&& d) j = C.gateVal (samples j) i₁ := by
    rw [gateStep]; exact (Nat.testBit_and c d j.val).trans (congrArg₂ Bool.and (ec j) (ed j))
  have prev₂ : ∀ i : Fin C.size, i < i₂ → ∃ m ∈ two, ∀ j, bitAt m j = C.gateVal (samples j) i := by
    intro i hi
    rcases all i with eq | eq | eq
    · subst i; exact ⟨a &&& b,memGrow.mpr (Or.inl (gateMemGrow closed _)),zeroValue⟩
    · subst i; exact ⟨c &&& d,gateMemGrow oneClosed _,oneValue⟩
    · subst i; exact (lt_irrefl _ hi).elim
  obtain ⟨e,he,ee⟩ := sideInPool C samples twoClosed twoInputs i₂ (C.leftVars i₂) (C.leftGates i₂) prev₂
  obtain ⟨f,hf,ef⟩ := sideInPool C samples twoClosed twoInputs i₂ (C.rightVars i₂) (C.rightGates i₂) prev₂
  have twoValue (j) : bitAt (e &&& f) j = C.gateVal (samples j) i₂ := by
    rw [gateStep]; exact (Nat.testBit_and e f j.val).trans (congrArg₂ Bool.and (ee j) (ef j))
  have outGate (u : Fin 2) : ∃ i ∈ C.outGates, (∀ j, C.gateVal (rows j) i = false) ∧ C.gateVal (samples (positiveIndex u)) i = true := by
    have on := positive u
    simp only [eval,decide_eq_true_eq] at on
    rcases on with ⟨w,hw,_⟩ | ⟨i,hi,litGate⟩
    · obtain ⟨q,hq⟩ := cover w
      have lit : C.eval (rows q) = true := by
        unfold eval; apply decide_eq_true; exact Or.inl ⟨w,hw,hq⟩
      rw [(edge q).1] at lit
      contradiction
    · refine ⟨i,hi,?_,litGate⟩
      intro q
      cases h : C.gateVal (rows q) i with
      | false => rfl
      | true =>
        have lit : C.eval (rows q) = true := by
          unfold eval; apply decide_eq_true; exact Or.inr ⟨i,hi,h⟩
        rw [(edge q).1] at lit
        contradiction
  have activeMask (u : Fin 2) {mask : Nat} {i : Fin C.size} (eq : ∀ j : Fin 9, bitAt mask j = C.gateVal (samples j) i)
      (off : ∀ j, C.gateVal (rows j) i = false) (lit : C.gateVal (samples (positiveIndex u)) i = true) : positiveOnly mask u = true := by
    apply decide_eq_true
    constructor
    · intro j
      have h := eq (liftIndex j)
      rw [extendsRow j] at h
      exact h.trans (off j)
    · exact (eq (positiveIndex u)).trans lit
  have zero : coversOutput (a &&& b) (c &&& d) (e &&& f) = true := by
    apply decide_eq_true
    intro u
    obtain ⟨i,_,off,lit⟩ := outGate u
    rcases all i with eq | eq | eq
    · subst i; exact Or.inl (activeMask u zeroValue off lit)
    · subst i; exact Or.inr (Or.inl (activeMask u oneValue off lit))
    · subst i; exact Or.inr (Or.inr (activeMask u twoValue off lit))
  have na (j : Fin 7) : bitAt a j = leftValue C rows i₀ j := by
    have h := ea (liftIndex j)
    rw [extendsRow j] at h
    exact h
  have nb (j : Fin 7) : bitAt b j = rightValue C rows i₀ j := by
    have h := eb (liftIndex j)
    rw [extendsRow j] at h
    exact h
  have nc (j : Fin 7) : bitAt c j = leftValue C rows i₁ j := by
    have h := ec (liftIndex j)
    rw [extendsRow j] at h
    exact h
  have nd (j : Fin 7) : bitAt d j = rightValue C rows i₁ j := by
    have h := ed (liftIndex j)
    rw [extendsRow j] at h
    exact h
  have ne (j : Fin 7) : bitAt e j = leftValue C rows i₂ j := by
    have h := ee (liftIndex j)
    rw [extendsRow j] at h
    exact h
  have nf (j : Fin 7) : bitAt f j = rightValue C rows i₂ j := by
    have h := ef (liftIndex j)
    rw [extendsRow j] at h
    exact h
  let pick (x y z : Bool) (i : Fin C.size) := if i.val = 0 then x else if i.val = 1 then y else z
  have separate (x y z : Bool) : distinguishThree (if x then a else b) (if y then c else d) (if z then e else f) := by
    apply tripleCode C rows i₀ i₁ i₂ all (pick x y z) (distinguish C (pick x y z) rows different edge)
    · intro j; cases x <;> simp [sideBit,pick,i₀,na,nb]
    · intro j; cases y <;> simp [sideBit,pick,i₁,nc,nd]
    · intro j; cases z <;> simp [sideBit,pick,i₂,ne,nf]
  exact searchWitness ha hb hc hd he hf (separate true true true) (separate true false true)
    (separate false true true) (separate false false true) (separate true true false)
    (separate true false false) (separate false true false) (separate false false false) zero

def adjacent (a b : Fin 8) : Prop := (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

def sets (i : Fin 7) : Finset (Fin 8) := ([{0, 1, 2}, {1, 3}, {0, 2, 4}, {3, 4}, {0, 1, 5}, {0, 2, 6}, {3, 7}] : List (Finset (Fin 8))).getD i.val ∅

def samples (i : Fin 9) : Finset (Fin 8) := ([{0, 1, 2}, {1, 3}, {0, 2, 4}, {3, 4}, {0, 1, 5}, {0, 2, 6}, {3, 7}, {0, 1, 2, 5}, {0, 3, 7}] : List (Finset (Fin 8))).getD i.val ∅

def raw : List Nat := [0,12,32,44,144,147,156,159,165,173,176,179,181,183,188,189,191,320,330,332,334,352,362,364,366,437,439,445,447,464,467,474,475,476,478,479,485,493,495,496,499,501,503,506,507,508,509,510,511]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma distinct : Function.Injective sets := by
  have same : ∀ i j : Fin 7, sets i = sets j → i = j := by decide +kernel
  intro i j h
  exact same i j h

lemma restrictRows : ∀ j, samples (liftIndex j) = sets j := by decide +kernel

lemma positiveRow0 : samples (positiveIndex 0) = insert 5 (sets 0) := by decide +kernel
lemma missing0 : (5 : Fin 8) ∉ sets 0 := by decide +kernel
lemma positiveRow1 : samples (positiveIndex 1) = insert 0 (sets 6) := by decide +kernel
lemma missing1 : (0 : Fin 8) ∉ sets 6 := by decide +kernel

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma maximal : ∀ i : Fin 7, (∀ a ∈ sets i, ∀ b ∈ sets i, ¬ adjacent a b) ∧ (∀ u : Fin 8, u ∉ sets i → ∃ a ∈ sets i, adjacent u a) := by
  unfold adjacent
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma closed : ClosedMasks raw := ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma signals : ∀ v : Fin 8, ∃ w ∈ raw, ∀ j, bitAt w j = true ↔ v ∈ samples j := by decide +kernel

lemma coversVertices : ∀ v : Fin 8, ∃ j, v ∈ sets j := by decide +kernel

lemma any_next (L : List Nat) (f : Nat → Bool) (s c : Nat)
    (h1 : ((L.drop s).take c).any f = false) (h2 : (L.drop (s + c)).any f = false) :
    (L.drop s).any f = false := by
  have h2' : ((L.drop s).drop c).any f = false := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.any_append, h1, h2']; rfl

def elig : List Nat := raw.filter fastFirst7
def rowP (a : Nat) : Bool := elig.any fun b => Nat.ble a b && firstTrial raw a b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluded_p2 : (elig.drop 13).any rowP = false := by
  iterate 6
    refine any_next elig rowP _ 1 (by decide +kernel) ?_
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluded_p1 : (elig.drop 6).any rowP = false := by
  iterate 7
    refine any_next elig rowP _ 1 (by decide +kernel) ?_
  exact excluded_p2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluded : maskSearch raw = false := by
  change (elig.drop 0).any rowP = false
  iterate 6
    refine any_next elig rowP _ 1 (by decide +kernel) ?_
  exact excluded_p1

end PEqualNP.Outside.L_meta_138981_aux

open PEqualNP.Outside.L_meta_138981_aux in
theorem PEqualNP.Outside.L_meta_138981 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, correct⟩
  have lit : ∀ u : Fin 2, C.eval (samples (positiveIndex u)) = true := by
    intro u
    fin_cases u
    · exact (congrArg C.eval positiveRow0).trans ((correct (sets 0) (maximal 0)).2 5 missing0)
    · exact (congrArg C.eval positiveRow1).trans ((correct (sets 6) (maximal 6)).2 0 missing1)
  have possible := circuitProfile C small samples sets restrictRows distinct (fun i => correct (sets i) (maximal i)) coversVertices lit raw closed signals
  rw [excluded] at possible
  contradiction
