import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_138533_aux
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

def permitted (a b c d e : Nat) := threeOK a c e && threeOK a d e && threeOK b c e && threeOK b d e

def pairWhere (xs : List Nat) (p : Nat → Nat → Bool) :=
  xs.any fun a => xs.any fun b => decide (a ≤ b) && p a b

lemma pairWhereOf {xs : List Nat} {p : Nat → Nat → Bool} {a b : Nat}
    (sym : ∀ x y, p x y = p y x) (ha : a ∈ xs) (hb : b ∈ xs) (ok : p a b = true) :
    pairWhere xs p = true := by
  simp only [pairWhere, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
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
  pairWhere last (fun e f => coversOutput x y (e &&& f))

def secondTrial (one : List Nat) (a b c d : Nat) :=
  thirdStage (a &&& b) (c &&& d) ((grow one (c &&& d)).filter (permitted a b c d))

lemma secondAB (one : List Nat) (a b c d : Nat) : secondTrial one a b c d = secondTrial one b a c d := by
  unfold secondTrial
  rw [Nat.and_comm a b, permittedAB a b c d]

lemma secondCD (one : List Nat) (a b c d : Nat) : secondTrial one a b c d = secondTrial one a b d c := by
  unfold secondTrial
  rw [Nat.and_comm c d, permittedCD a b c d]

def firstTrial (raw : List Nat) (a b : Nat) :=
  let one := grow raw (a &&& b)
  pairWhere (one.filter (fun u => twoOK a u && twoOK b u)) (secondTrial one a b)

lemma firstAB (raw : List Nat) (a b : Nat) : firstTrial raw a b = firstTrial raw b a := by
  have filterEq : (fun u => twoOK a u && twoOK b u) = (fun u => twoOK b u && twoOK a u) :=
    funext fun u => Bool.and_comm _ _
  have trialEq : secondTrial (grow raw (b &&& a)) a b = secondTrial (grow raw (b &&& a)) b a := by
    funext c d
    exact secondAB _ a b c d
  change pairWhere ((grow raw (a &&& b)).filter (fun u => twoOK a u && twoOK b u))
      (secondTrial (grow raw (a &&& b)) a b) =
    pairWhere ((grow raw (b &&& a)).filter (fun u => twoOK b u && twoOK a u))
      (secondTrial (grow raw (b &&& a)) b a)
  rw [Nat.and_comm a b, filterEq, trialEq]

def maskSearch (raw : List Nat) := pairWhere (raw.filter firstOK) (firstTrial raw)


lemma permittedOf {a b c d e : Nat} (ac : distinguishThree a c e) (ad : distinguishThree a d e)
    (bc : distinguishThree b c e) (bd : distinguishThree b d e) : permitted a b c d e = true := by
  simp only [permitted,Bool.and_eq_true]
  exact ⟨⟨⟨(criteria ac).2.2,(criteria ad).2.2⟩,(criteria bc).2.2⟩,(criteria bd).2.2⟩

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
  apply pairWhereOf (firstAB raw) (List.mem_filter.mpr ⟨ha,aOne⟩) (List.mem_filter.mpr ⟨hb,bOne⟩)
  unfold firstTrial
  apply pairWhereOf (secondCD _ a b)
    (List.mem_filter.mpr ⟨hc,Bool.and_eq_true_iff.mpr ⟨acTwo,bcTwo⟩⟩)
    (List.mem_filter.mpr ⟨hd,Bool.and_eq_true_iff.mpr ⟨adTwo,bdTwo⟩⟩)
  unfold secondTrial thirdStage
  apply pairWhereOf (fun x y => congrArg (coversOutput (a &&& b) (c &&& d)) (Nat.and_comm x y))
    (List.mem_filter.mpr ⟨he,left⟩) (List.mem_filter.mpr ⟨hf,right⟩)
  exact zero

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

def adjacent (a b : Fin 8) : Prop := (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

def sets (i : Fin 7) : Finset (Fin 8) := ([{0, 1, 2}, {3, 4}, {1, 2, 5}, {2, 3, 5}, {0, 1, 6}, {0, 4, 6}, {0, 1, 7}] : List (Finset (Fin 8))).getD i.val ∅

def samples (i : Fin 9) : Finset (Fin 8) := ([{0, 1, 2}, {3, 4}, {1, 2, 5}, {2, 3, 5}, {0, 1, 6}, {0, 4, 6}, {0, 1, 7}, {0, 2, 3, 5}, {1, 3, 4}] : List (Finset (Fin 8))).getD i.val ∅

def raw : List Nat := [0,48,64,112,140,141,188,189,204,205,241,252,253,290,306,341,354,370,373,375,394,398,399,426,430,431,442,446,447,458,462,463,477,479,490,494,495,499,501,503,506,507,509,510,511]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma distinct : Function.Injective sets := by
  have same : ∀ i j : Fin 7, sets i = sets j → i = j := by decide +kernel
  intro i j h
  exact same i j h

lemma restrictRows : ∀ j, samples (liftIndex j) = sets j := by decide +kernel

lemma positiveRow0 : samples (positiveIndex 0) = insert 0 (sets 3) := by decide +kernel
lemma missing0 : (0 : Fin 8) ∉ sets 3 := by decide +kernel
lemma positiveRow1 : samples (positiveIndex 1) = insert 1 (sets 1) := by decide +kernel
lemma missing1 : (1 : Fin 8) ∉ sets 1 := by decide +kernel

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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma excluded : maskSearch raw = false := by decide +kernel

end PEqualNP.Outside.L_meta_138533_aux

open PEqualNP.Outside.L_meta_138533_aux in
theorem PEqualNP.Outside.L_meta_138533 : ¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true) := by
  rintro ⟨C, _, small, correct⟩
  have lit : ∀ u : Fin 2, C.eval (samples (positiveIndex u)) = true := by
    intro u
    fin_cases u
    · exact (congrArg C.eval positiveRow0).trans ((correct (sets 3) (maximal 3)).2 0 missing0)
    · exact (congrArg C.eval positiveRow1).trans ((correct (sets 1) (maximal 1)).2 1 missing1)
  have possible := circuitProfile C small samples sets restrictRows distinct (fun i => correct (sets i) (maximal i)) coversVertices lit raw closed signals
  rw [excluded] at possible
  contradiction
