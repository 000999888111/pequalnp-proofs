import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137577_aux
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
    (sets : Fin 8 → Finset (Fin n)) (different : Function.Injective sets)
    (edge : ∀ j, C.eval (sets j) = false ∧ ∀ v : Fin n, v ∉ sets j → C.eval (insert v (sets j)) = true) :
    Function.Injective (fun j => sideBit C pick (sets j)) := by
  have fold {j k : Fin 8} (same : sideBit C pick (sets j) = sideBit C pick (sets k)) : sets k ⊆ sets j := by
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

abbrev bitAt (w : Nat) (j : Fin 8) := w.testBit j.val

def sliceFirst (a : Nat) (u : Bool) : Finset (Fin 8) := Finset.univ.filter fun j => bitAt a j = u

def sliceTwo (a b : Nat) (u v : Bool) : Finset (Fin 8) :=
  Finset.univ.filter fun j => bitAt a j = u ∧ bitAt b j = v

def firstOK (a : Nat) := decide (∀ u : Bool, (sliceFirst a u).card ≤ 4)
def twoOK (a b : Nat) := decide (∀ u v : Bool, (sliceTwo a b u v).card ≤ 2)
def threeOK (a b c : Nat) := decide (∀ i j : Fin 8,
  bitAt a i = bitAt a j → bitAt b i = bitAt b j → bitAt c i = bitAt c j → i = j)

def distinguishThree (a b c : Nat) :=
  Function.Injective (fun j : Fin 8 => (bitAt a j, bitAt b j, bitAt c j))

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

def emptyMask (a : Nat) := decide (∀ j : Fin 8, bitAt a j = false)

def pop8 (x : Nat) : Nat :=
  Nat.add
    (Nat.add (Nat.add (Nat.land x 1) (Nat.land (Nat.shiftRight x 1) 1))
             (Nat.add (Nat.land (Nat.shiftRight x 2) 1) (Nat.land (Nat.shiftRight x 3) 1)))
    (Nat.add (Nat.add (Nat.land (Nat.shiftRight x 4) 1) (Nat.land (Nat.shiftRight x 5) 1))
             (Nat.add (Nat.land (Nat.shiftRight x 6) 1) (Nat.land (Nat.shiftRight x 7) 1)))

def leOne8 (x : Nat) : Bool :=
  let m := Nat.mod x 256
  Nat.beq (Nat.land m (Nat.sub m 1)) 0

def fastEmpty8 (a : Nat) : Bool := Nat.beq (Nat.mod a 256) 0

def fastFirst8 (a : Nat) : Bool :=
  let am := Nat.mod a 256
  let an := Nat.sub 255 am
  Nat.ble (pop8 am) 4 && Nat.ble (pop8 an) 4

def fastTwo8 (a b : Nat) : Bool :=
  let am := Nat.mod a 256
  let an := Nat.sub 255 am
  let bm := Nat.mod b 256
  let bn := Nat.sub 255 bm
  Nat.ble (pop8 (Nat.mod (Nat.land am bm) 256)) 2 && Nat.ble (pop8 (Nat.mod (Nat.land am bn) 256)) 2 &&
  Nat.ble (pop8 (Nat.mod (Nat.land an bm) 256)) 2 && Nat.ble (pop8 (Nat.mod (Nat.land an bn) 256)) 2

def fastThree8 (a b c : Nat) : Bool :=
  let am := Nat.mod a 256
  let an := Nat.sub 255 am
  let bm := Nat.mod b 256
  let bn := Nat.sub 255 bm
  let cm := Nat.mod c 256
  let cn := Nat.sub 255 cm
  leOne8 (Nat.land (Nat.land am bm) cm) && leOne8 (Nat.land (Nat.land am bm) cn) &&
  leOne8 (Nat.land (Nat.land am bn) cm) && leOne8 (Nat.land (Nat.land am bn) cn) &&
  leOne8 (Nat.land (Nat.land an bm) cm) && leOne8 (Nat.land (Nat.land an bm) cn) &&
  leOne8 (Nat.land (Nat.land an bn) cm) && leOne8 (Nat.land (Nat.land an bn) cn)

lemma bitAt_mod8 (a : Nat) (j : Fin 8) : bitAt (a % 256) j = bitAt a j := by
  change (a % (2 ^ 8)).testBit j.val = a.testBit j.val
  rw [Nat.testBit_mod_two_pow]
  simp [j.isLt]

lemma bitAt_inv8 : ∀ (w : Fin 256) (j : Fin 8), bitAt (255 - w.val) j = !(bitAt w.val j) := by
  decide +kernel

lemma bitAt_comp8 (a : Nat) (j : Fin 8) : bitAt (255 - a % 256) j = !(bitAt a j) := by
  have h := bitAt_inv8 ⟨a % 256, Nat.mod_lt _ (by decide)⟩ j
  simpa [bitAt_mod8] using h

lemma pop8_le4 : ∀ w : Fin 256,
    (Finset.univ.filter fun j : Fin 8 => bitAt w.val j = true).card ≤ 4 →
    Nat.ble (pop8 w.val) 4 = true := by
  decide +kernel

lemma pop8_le2 : ∀ w : Fin 256,
    (Finset.univ.filter fun j : Fin 8 => bitAt w.val j = true).card ≤ 2 →
    Nat.ble (pop8 w.val) 2 = true := by
  decide +kernel

lemma inj_imp_leOne8 : ∀ w : Fin 256,
    (∀ i j : Fin 8, bitAt w.val i = true → bitAt w.val j = true → i = j) →
    leOne8 w.val = true := by
  decide +kernel

lemma empty_imp_fastEmpty8 : ∀ w : Fin 256,
    (∀ j : Fin 8, bitAt w.val j = false) → Nat.beq w.val 0 = true := by
  decide +kernel

lemma fastEmpty8Of {a : Nat} (h : emptyMask a = true) : fastEmpty8 a = true := by
  have hall := of_decide_eq_true h
  apply empty_imp_fastEmpty8 ⟨a % 256, Nat.mod_lt _ (by decide)⟩
  intro j
  exact (bitAt_mod8 a j).trans (hall j)

lemma fastFirst8Of {a : Nat} (h : firstOK a = true) : fastFirst8 a = true := by
  have hall := of_decide_eq_true h
  have hT : Nat.ble (pop8 (a % 256)) 4 = true := by
    apply pop8_le4 ⟨a % 256, Nat.mod_lt _ (by decide)⟩
    have eq : (Finset.univ.filter fun j : Fin 8 => bitAt (a % 256) j = true) = sliceFirst a true := by
      ext j
      simp [sliceFirst, bitAt_mod8]
    rw [eq]
    exact hall true
  have hF : Nat.ble (pop8 (255 - a % 256)) 4 = true := by
    have hlt : 255 - a % 256 < 256 := by omega
    apply pop8_le4 ⟨255 - a % 256, hlt⟩
    have eq : (Finset.univ.filter fun j : Fin 8 => bitAt (255 - a % 256) j = true) = sliceFirst a false := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceFirst, bitAt_comp8]
      cases bitAt a j <;> simp
    rw [eq]
    exact hall false
  exact Bool.and_eq_true_iff.mpr ⟨hT, hF⟩

lemma fastTwo8_branch {a b x y : Nat} {u v : Bool}
    (hx : ∀ j : Fin 8, bitAt x j = if u then bitAt a j else !(bitAt a j))
    (hy : ∀ j : Fin 8, bitAt y j = if v then bitAt b j else !(bitAt b j))
    (hcard : (sliceTwo a b u v).card ≤ 2) :
    Nat.ble (pop8 ((x &&& y) % 256)) 2 = true := by
  apply pop8_le2 ⟨(x &&& y) % 256, Nat.mod_lt _ (by decide)⟩
  have eq : (Finset.univ.filter fun j : Fin 8 => bitAt ((x &&& y) % 256) j = true) = sliceTwo a b u v := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sliceTwo, bitAt_mod8]
    have hand : bitAt (x &&& y) j = (bitAt x j && bitAt y j) := Nat.testBit_and x y j.val
    rw [hand, hx j, hy j]
    cases u <;> cases v <;> cases bitAt a j <;> cases bitAt b j <;> simp
  rw [eq]
  exact hcard

lemma fastTwo8Of {a b : Nat} (h : twoOK a b = true) : fastTwo8 a b = true := by
  have hall := of_decide_eq_true h
  have haT : ∀ j : Fin 8, bitAt (a % 256) j = bitAt a j := bitAt_mod8 a
  have haF : ∀ j : Fin 8, bitAt (255 - a % 256) j = !(bitAt a j) := bitAt_comp8 a
  have hbT : ∀ j : Fin 8, bitAt (b % 256) j = bitAt b j := bitAt_mod8 b
  have hbF : ∀ j : Fin 8, bitAt (255 - b % 256) j = !(bitAt b j) := bitAt_comp8 b
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact fastTwo8_branch (u := true) (v := true) haT hbT (hall true true)
  · exact fastTwo8_branch (u := true) (v := false) haT hbF (hall true false)
  · exact fastTwo8_branch (u := false) (v := true) haF hbT (hall false true)
  · exact fastTwo8_branch (u := false) (v := false) haF hbF (hall false false)

lemma fastThree8_branch {a b c x y z : Nat} {u v w : Bool}
    (hx : ∀ j : Fin 8, bitAt x j = if u then bitAt a j else !(bitAt a j))
    (hy : ∀ j : Fin 8, bitAt y j = if v then bitAt b j else !(bitAt b j))
    (hz : ∀ j : Fin 8, bitAt z j = if w then bitAt c j else !(bitAt c j))
    (hinj : ∀ i j : Fin 8, bitAt a i = bitAt a j → bitAt b i = bitAt b j → bitAt c i = bitAt c j → i = j) :
    leOne8 (x &&& y &&& z) = true := by
  have hm := inj_imp_leOne8 ⟨(x &&& y &&& z) % 256, Nat.mod_lt _ (by decide)⟩ (by
    intro i j hi hj
    have fold {t s : Bool} (hs : (if t then s else !s) = true) : s = t := by
      cases t <;> cases s <;> simp_all
    have hbit (k : Fin 8) (hk : bitAt ((x &&& y &&& z) % 256) k = true) :
        bitAt a k = u ∧ bitAt b k = v ∧ bitAt c k = w := by
      rw [bitAt_mod8] at hk
      have h1 : bitAt (x &&& y &&& z) k = (bitAt x k && bitAt y k && bitAt z k) := by
        change ((x &&& y) &&& z).testBit k.val = _
        rw [Nat.testBit_and, Nat.testBit_and]
      rw [h1, hx k, hy k, hz k] at hk
      simp only [Bool.and_eq_true] at hk
      exact ⟨fold hk.1.1, fold hk.1.2, fold hk.2⟩
    obtain ⟨hai, hbi, hci⟩ := hbit i hi
    obtain ⟨haj, hbj, hcj⟩ := hbit j hj
    exact hinj i j (hai.trans haj.symm) (hbi.trans hbj.symm) (hci.trans hcj.symm))
  have heq : leOne8 ((x &&& y &&& z) % 256) = leOne8 (x &&& y &&& z) := by
    simp only [leOne8]
    have hmod : Nat.mod ((x &&& y &&& z) % 256) 256 = Nat.mod (x &&& y &&& z) 256 := Nat.mod_mod _ 256
    rw [hmod]
  exact heq ▸ hm

lemma fastThree8Of {a b c : Nat} (h : threeOK a b c = true) : fastThree8 a b c = true := by
  have hall := of_decide_eq_true h
  have haT : ∀ j : Fin 8, bitAt (a % 256) j = bitAt a j := bitAt_mod8 a
  have haF : ∀ j : Fin 8, bitAt (255 - a % 256) j = !(bitAt a j) := bitAt_comp8 a
  have hbT : ∀ j : Fin 8, bitAt (b % 256) j = bitAt b j := bitAt_mod8 b
  have hbF : ∀ j : Fin 8, bitAt (255 - b % 256) j = !(bitAt b j) := bitAt_comp8 b
  have hcT : ∀ j : Fin 8, bitAt (c % 256) j = bitAt c j := bitAt_mod8 c
  have hcF : ∀ j : Fin 8, bitAt (255 - c % 256) j = !(bitAt c j) := bitAt_comp8 c
  simp only [fastThree8, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact fastThree8_branch (u := true) (v := true) (w := true) haT hbT hcT hall
  · exact fastThree8_branch (u := true) (v := true) (w := false) haT hbT hcF hall
  · exact fastThree8_branch (u := true) (v := false) (w := true) haT hbF hcT hall
  · exact fastThree8_branch (u := true) (v := false) (w := false) haT hbF hcF hall
  · exact fastThree8_branch (u := false) (v := true) (w := true) haF hbT hcT hall
  · exact fastThree8_branch (u := false) (v := true) (w := false) haF hbT hcF hall
  · exact fastThree8_branch (u := false) (v := false) (w := true) haF hbF hcT hall
  · exact fastThree8_branch (u := false) (v := false) (w := false) haF hbF hcF hall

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

def permitted (a b c d e : Nat) :=
  fastThree8 a c e && fastThree8 a d e && fastThree8 b c e && fastThree8 b d e

def pairWhere (xs : List Nat) (p : Nat → Nat → Bool) :=
  xs.any fun a => xs.any fun b => Nat.ble a b && p a b

lemma pairWhereOf {xs : List Nat} {p : Nat → Nat → Bool} {a b : Nat}
    (sym : ∀ x y, p x y = p y x) (ha : a ∈ xs) (hb : b ∈ xs) (ok : p a b = true) :
    pairWhere xs p = true := by
  simp only [pairWhere, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq]
  rcases Nat.le_total a b with h | h
  · exact ⟨a, ha, b, hb, h, ok⟩
  · exact ⟨b, hb, a, ha, h, (sym b a).trans ok⟩

lemma permittedAB (a b c d : Nat) : permitted a b c d = permitted b a c d := by
  funext e
  simp only [permitted]
  ac_rfl

lemma permittedCD (a b c d : Nat) : permitted a b c d = permitted a b d c := by
  funext e
  simp only [permitted]
  ac_rfl

def thirdStage (x y : Nat) (last : List Nat) :=
  pairWhere last (fun e f => fastEmpty8 x || fastEmpty8 y || fastEmpty8 (Nat.land e f))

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
  pairWhere (one.filter (fun u => fastTwo8 a u && fastTwo8 b u)) (secondTrial one a b)

lemma firstAB (raw : List Nat) (a b : Nat) : firstTrial raw a b = firstTrial raw b a := by
  have filterEq : (fun u => fastTwo8 a u && fastTwo8 b u) = (fun u => fastTwo8 b u && fastTwo8 a u) :=
    funext fun u => Bool.and_comm _ _
  have hc : Nat.land a b = Nat.land b a := Nat.and_comm a b
  have trialEq : secondTrial (grow1 raw (Nat.land b a)) a b = secondTrial (grow1 raw (Nat.land b a)) b a := by
    funext c d
    exact secondAB _ a b c d
  change pairWhere ((grow1 raw (Nat.land a b)).filter (fun u => fastTwo8 a u && fastTwo8 b u))
      (secondTrial (grow1 raw (Nat.land a b)) a b) =
    pairWhere ((grow1 raw (Nat.land b a)).filter (fun u => fastTwo8 b u && fastTwo8 a u))
      (secondTrial (grow1 raw (Nat.land b a)) b a)
  rw [hc, filterEq, trialEq]

def maskSearch (raw : List Nat) : Bool :=
  pairWhere (raw.filter fastFirst8) (firstTrial raw)

lemma permittedOf {a b c d e : Nat} (ac : distinguishThree a c e) (ad : distinguishThree a d e)
    (bc : distinguishThree b c e) (bd : distinguishThree b d e) : permitted a b c d e = true := by
  simp only [permitted, Bool.and_eq_true]
  exact ⟨⟨⟨fastThree8Of (criteria ac).2.2, fastThree8Of (criteria ad).2.2⟩,
    fastThree8Of (criteria bc).2.2⟩, fastThree8Of (criteria bd).2.2⟩

lemma searchWitness {raw : List Nat} {a b c d e f : Nat} (ha : a ∈ raw) (hb : b ∈ raw)
    (hc : c ∈ grow raw (a &&& b)) (hd : d ∈ grow raw (a &&& b))
    (he : e ∈ grow (grow raw (a &&& b)) (c &&& d)) (hf : f ∈ grow (grow raw (a &&& b)) (c &&& d))
    (ac : distinguishThree a c e) (ad : distinguishThree a d e)
    (bc : distinguishThree b c e) (bd : distinguishThree b d e)
    (afc : distinguishThree a c f) (afd : distinguishThree a d f)
    (bfc : distinguishThree b c f) (bfd : distinguishThree b d f)
    (zero : emptyMask (a &&& b) = true ∨ emptyMask (c &&& d) = true ∨ emptyMask (e &&& f) = true) : maskSearch raw = true := by
  have left := permittedOf ac ad bc bd
  have right := permittedOf afc afd bfc bfd
  obtain ⟨aOne, acTwo, _⟩ := criteria ac
  obtain ⟨_, adTwo, _⟩ := criteria ad
  obtain ⟨bOne, bcTwo, _⟩ := criteria bc
  obtain ⟨_, bdTwo, _⟩ := criteria bd
  unfold maskSearch
  apply pairWhereOf (firstAB raw)
    (List.mem_filter.mpr ⟨ha, fastFirst8Of aOne⟩) (List.mem_filter.mpr ⟨hb, fastFirst8Of bOne⟩)
  unfold firstTrial
  apply pairWhereOf (secondCD _ a b)
    (List.mem_filter.mpr ⟨mem_grow1 hc, Bool.and_eq_true_iff.mpr ⟨fastTwo8Of acTwo, fastTwo8Of bcTwo⟩⟩)
    (List.mem_filter.mpr ⟨mem_grow1 hd, Bool.and_eq_true_iff.mpr ⟨fastTwo8Of adTwo, fastTwo8Of bdTwo⟩⟩)
  unfold secondTrial thirdStage
  apply pairWhereOf (fun x y => congrArg (fun t => fastEmpty8 (Nat.land a b) || fastEmpty8 (Nat.land c d) || fastEmpty8 t) (Nat.and_comm x y))
    (mem_grow2Filter he left) (mem_grow2Filter hf right)
  rcases zero with h | h | h
  · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (fastEmpty8Of h))))
  · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr (fastEmpty8Of h))))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (fastEmpty8Of h))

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
    (p : α → Fin 8 → Prop) (S : Finset α)
    (covers : ∀ a ∈ S, ∃ m ∈ pool, ∀ j : Fin 8, bitAt m j = true ↔ p a j) :
    ∃ m ∈ pool, ∀ j : Fin 8, bitAt m j = true ↔ ∃ a ∈ S, p a j := by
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

lemma sideInPool {n : Nat} (C : AndCountCircuit n) (rows : Fin 8 → Finset (Fin n))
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

abbrev leftValue {n : Nat} (C : AndCountCircuit n) (rows : Fin 8 → Finset (Fin n)) (i : Fin C.size) (j : Fin 8) :=
  sideTrue (rows j) (C.leftVars i) (C.leftGates i) i (C.gateVal (rows j))
abbrev rightValue {n : Nat} (C : AndCountCircuit n) (rows : Fin 8 → Finset (Fin n)) (i : Fin C.size) (j : Fin 8) :=
  sideTrue (rows j) (C.rightVars i) (C.rightGates i) i (C.gateVal (rows j))

lemma tripleCode {n : Nat} (C : AndCountCircuit n) (rows : Fin 8 → Finset (Fin n))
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

lemma circuitProfile {n : Nat} (C : AndCountCircuit n) (small : C.size ≤ 3)
    (rows : Fin 8 → Finset (Fin n)) (different : Function.Injective rows)
    (edge : ∀ j, C.eval (rows j) = false ∧ ∀ v : Fin n, v ∉ rows j → C.eval (insert v (rows j)) = true)
    (cover : ∀ v : Fin n, ∃ j, v ∈ rows j) (outside : ∃ j, ∃ v : Fin n, v ∉ rows j)
    (raw : List Nat) (closed : ClosedMasks raw)
    (inputs : ∀ x : Fin n, ∃ m ∈ raw, ∀ j, bitAt m j = true ↔ x ∈ rows j) : maskSearch raw = true := by
  have signature := distinguish C (fun _ => true) rows different edge
  have bound : 8 ≤ 2^C.size := by simpa using Fintype.card_le_of_injective _ signature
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
  have prev₀ : ∀ i : Fin C.size, i < i₀ → ∃ m ∈ raw, ∀ j, bitAt m j = C.gateVal (rows j) i := by
    intro i hi
    exact (Nat.not_lt_zero _ hi).elim
  obtain ⟨a,ha,ea⟩ := sideInPool C rows closed inputs i₀ (C.leftVars i₀) (C.leftGates i₀) prev₀
  obtain ⟨b,hb,eb⟩ := sideInPool C rows closed inputs i₀ (C.rightVars i₀) (C.rightGates i₀) prev₀
  let one := grow raw (a &&& b)
  have oneClosed : ClosedMasks one := growClosed closed _
  have oneInputs : ∀ x : Fin n, ∃ m ∈ one, ∀ j, bitAt m j = true ↔ x ∈ rows j := by
    intro x; obtain ⟨m,h,s⟩ := inputs x; exact ⟨m,memGrow.mpr (Or.inl h),s⟩
  have zeroValue (j) : bitAt (a &&& b) j = C.gateVal (rows j) i₀ := by
    rw [gateStep]; exact (Nat.testBit_and a b j.val).trans (congrArg₂ Bool.and (ea j) (eb j))
  have prev₁ : ∀ i : Fin C.size, i < i₁ → ∃ m ∈ one, ∀ j, bitAt m j = C.gateVal (rows j) i := by
    intro i hi
    have h : i.val < 1 := hi
    have eq : i = i₀ := Fin.ext (by change i.val = 0; omega)
    subst i; exact ⟨a &&& b,gateMemGrow closed _,zeroValue⟩
  obtain ⟨c,hc,ec⟩ := sideInPool C rows oneClosed oneInputs i₁ (C.leftVars i₁) (C.leftGates i₁) prev₁
  obtain ⟨d,hd,ed⟩ := sideInPool C rows oneClosed oneInputs i₁ (C.rightVars i₁) (C.rightGates i₁) prev₁
  let two := grow one (c &&& d)
  have twoClosed : ClosedMasks two := growClosed oneClosed _
  have twoInputs : ∀ x : Fin n, ∃ m ∈ two, ∀ j, bitAt m j = true ↔ x ∈ rows j := by
    intro x; obtain ⟨m,h,s⟩ := oneInputs x; exact ⟨m,memGrow.mpr (Or.inl h),s⟩
  have oneValue (j) : bitAt (c &&& d) j = C.gateVal (rows j) i₁ := by
    rw [gateStep]; exact (Nat.testBit_and c d j.val).trans (congrArg₂ Bool.and (ec j) (ed j))
  have prev₂ : ∀ i : Fin C.size, i < i₂ → ∃ m ∈ two, ∀ j, bitAt m j = C.gateVal (rows j) i := by
    intro i hi
    rcases all i with eq | eq | eq
    · subst i; exact ⟨a &&& b,memGrow.mpr (Or.inl (gateMemGrow closed _)),zeroValue⟩
    · subst i; exact ⟨c &&& d,gateMemGrow oneClosed _,oneValue⟩
    · subst i; exact (lt_irrefl _ hi).elim
  obtain ⟨e,he,ee⟩ := sideInPool C rows twoClosed twoInputs i₂ (C.leftVars i₂) (C.leftGates i₂) prev₂
  obtain ⟨f,hf,ef⟩ := sideInPool C rows twoClosed twoInputs i₂ (C.rightVars i₂) (C.rightGates i₂) prev₂
  have twoValue (j) : bitAt (e &&& f) j = C.gateVal (rows j) i₂ := by
    rw [gateStep]; exact (Nat.testBit_and e f j.val).trans (congrArg₂ Bool.and (ee j) (ef j))
  have outGate : ∃ i ∈ C.outGates, ∀ j, C.gateVal (rows j) i = false := by
    obtain ⟨j,v,hv⟩ := outside
    have on := (edge j).2 v hv
    simp only [eval,decide_eq_true_eq] at on
    rcases on with ⟨w,hw,_⟩ | ⟨i,hi,_⟩
    · obtain ⟨q,hq⟩ := cover w
      have lit : C.eval (rows q) = true := by
        unfold eval; apply decide_eq_true; exact Or.inl ⟨w,hw,hq⟩
      rw [(edge q).1] at lit
      contradiction
    · refine ⟨i,hi,?_⟩
      intro q
      cases h : C.gateVal (rows q) i with
      | false => rfl
      | true =>
        have lit : C.eval (rows q) = true := by
          unfold eval; apply decide_eq_true; exact Or.inr ⟨i,hi,h⟩
        rw [(edge q).1] at lit
        contradiction
  have zero : emptyMask (a &&& b) = true ∨ emptyMask (c &&& d) = true ∨ emptyMask (e &&& f) = true := by
    obtain ⟨i,_,off⟩ := outGate
    rcases all i with eq | eq | eq
    · subst i; exact Or.inl (decide_eq_true (fun j => (zeroValue j).trans (off j)))
    · subst i; exact Or.inr (Or.inl (decide_eq_true (fun j => (oneValue j).trans (off j))))
    · subst i; exact Or.inr (Or.inr (decide_eq_true (fun j => (twoValue j).trans (off j))))
  let pick (x y z : Bool) (i : Fin C.size) := if i.val = 0 then x else if i.val = 1 then y else z
  have separate (x y z : Bool) : distinguishThree (if x then a else b) (if y then c else d) (if z then e else f) := by
    apply tripleCode C rows i₀ i₁ i₂ all (pick x y z) (distinguish C (pick x y z) rows different edge)
    · intro j; cases x <;> simp [sideBit,pick,i₀,ea,eb]
    · intro j; cases y <;> simp [sideBit,pick,i₁,ec,ed]
    · intro j; cases z <;> simp [sideBit,pick,i₂,ee,ef]
  exact searchWitness ha hb hc hd he hf (separate true true true) (separate true false true)
    (separate false true true) (separate false false true) (separate true true false)
    (separate true false false) (separate false true false) (separate false false false) zero

def adjacent (a b : Fin 8) : Prop := (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

def sets (i : Fin 8) : Finset (Fin 8) := ([{0, 2, 4}, {1, 2, 4}, {0, 3, 5}, {1, 3, 5}, {2, 6}, {3, 6}, {0, 7}, {1, 7}] : List (Finset (Fin 8))).getD i.val ∅

def raw : List Nat := [0,3,12,15,19,31,44,47,48,51,60,63,69,71,77,79,87,95,109,111,117,119,125,127,138,139,142,143,155,159,174,175,186,187,190,191,192,195,197,199,202,203,204,205,206,207,211,215,219,223,236,237,238,239,240,243,245,247,250,251,252,253,254,255]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma distinct : Function.Injective sets := by
  have same : ∀ i j : Fin 8, sets i = sets j → i = j := by decide +kernel
  intro i j h
  exact same i j h

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma maximal : ∀ i : Fin 8, (∀ a ∈ sets i, ∀ b ∈ sets i, ¬ adjacent a b) ∧ (∀ u : Fin 8, u ∉ sets i → ∃ a ∈ sets i, adjacent u a) := by
  unfold adjacent
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma closed : ClosedMasks raw := ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma signals : ∀ v : Fin 8, ∃ m ∈ raw, ∀ j, bitAt m j = true ↔ v ∈ sets j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma coversVertices : ∀ v : Fin 8, ∃ j, v ∈ sets j := by decide +kernel

lemma hasOutside : ∃ j, ∃ v : Fin 8, v ∉ sets j := by decide +kernel

lemma any_next (L : List Nat) (f : Nat → Bool) (s c : Nat)
    (h1 : ((L.drop s).take c).any f = false) (h2 : (L.drop (s + c)).any f = false) :
    (L.drop s).any f = false := by
  have h2' : ((L.drop s).drop c).any f = false := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.any_append, h1, h2']; rfl

def elig : List Nat := raw.filter fastFirst8
def rowP (a : Nat) : Bool := elig.any fun b => Nat.ble a b && firstTrial raw a b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluded_p2 : (elig.drop 8).any rowP = false := by
  iterate 4
    refine any_next elig rowP _ 1 (by decide +kernel) ?_
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluded_p1 : (elig.drop 4).any rowP = false := by
  iterate 4
    refine any_next elig rowP _ 1 (by decide +kernel) ?_
  exact excluded_p2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma excluded : maskSearch raw = false := by
  change (elig.drop 0).any rowP = false
  iterate 4
    refine any_next elig rowP _ 1 (by decide +kernel) ?_
  exact excluded_p1

end PEqualNP.Outside.L_meta_137577_aux

open PEqualNP.Outside.L_meta_137577_aux in
theorem PEqualNP.Outside.L_meta_137577 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, correct⟩
  have possible := circuitProfile C small sets distinct (fun j => correct (sets j) (maximal j)) coversVertices hasOutside raw closed signals
  rw [excluded] at possible
  contradiction
