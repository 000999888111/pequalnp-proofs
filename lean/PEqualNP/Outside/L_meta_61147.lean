import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61147.DirectedMatching

open Relation

variable {V : Type*} {r : V → V → Prop}

theorem nodupChain_of_reflTransGen {u v : V} (h : ReflTransGen r u v) :
    ∃ tail : List V, (u :: tail).Nodup ∧ (u :: tail).IsChain r ∧
      (u :: tail).getLast? = some v := by
  classical
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, by simp, rfl⟩
  | @head a b hab _ ih =>
    obtain ⟨tail, nd, chain, last⟩ := ih
    by_cases ha : a ∈ b :: tail
    · obtain ⟨pre, suffix, eq⟩ := List.append_of_mem ha
      rw [eq] at nd chain last
      refine ⟨suffix, (List.nodup_append.1 nd).2.1, chain.right_of_append, ?_⟩
      simpa only [List.getLast?_append_cons] using last
    · refine ⟨b :: tail, List.nodup_cons.2 ⟨ha, nd⟩, chain.cons_cons hab, ?_⟩
      simpa only [List.getLast?_cons_cons] using last

end PEqualNP.Outside.L_meta_61147.DirectedMatching

namespace PEqualNP.Outside.L_meta_61147

open Relation

abbrev Triple := Fin 3 → ℕ

def fiber (W : Finset Triple) (i : Fin 3) (j : ℕ) : Finset Triple :=
  W.filter fun t => t i = j

def degree (W : Finset Triple) (i : Fin 3) (j : ℕ) : ℕ := (fiber W i j).card

def Sparse (b : ℕ) (B : Finset Triple) : Prop :=
  degree B 0 0 ≤ b ∧ ∀ i j, degree B i j ≤ 3

def Pack (W : Finset Triple) : Prop := ∀ i j, degree W i j ≤ 1

def distance (U W : Finset Triple) : ℕ := (U \ W).card + (W \ U).card

def Adds (U W : Finset Triple) (r : ℕ) : Prop :=
  ∀ i j, degree W i j =
    degree U i j + (if j = (if i = 0 then 0 else r) then 1 else 0)

def Loose {m : ℕ} (b : ℕ) (a : Fin m → ℕ) : Prop :=
  ∃ B U : Finset Triple, Sparse b B ∧ U ⊆ B ∧ Pack U ∧
    ∀ r : Fin m, ∃ W : Finset Triple,
      W ⊆ B ∧ Pack W ∧ distance U W ≤ 2*a r+1 ∧ Adds U W r.val

def StarCode {m : ℕ} (b : ℕ) (a : Fin m → ℕ) : Prop :=
  ∃ head : Fin m → Fin b, ∃ word : Fin m → List Bool,
    (∀ r, (word r).length ≤ a r) ∧
    ∀ r s, head r = head s → List.IsPrefix (word r) (word s) → r = s

@[simp] theorem mem_fiber {W : Finset Triple} {i : Fin 3} {j : ℕ} {t : Triple} :
    t ∈ fiber W i j ↔ t ∈ W ∧ t i = j := by
  simp [fiber]

private theorem degree_pos {W : Finset Triple} {i : Fin 3} {j : ℕ} :
    0 < degree W i j ↔ ∃ t ∈ W, t i = j := by
  rw [degree, Finset.card_pos]
  simp only [Finset.Nonempty, mem_fiber]

private theorem uniqueAt {W : Finset Triple} (p : Pack W) {i : Fin 3} {t u : Triple}
    (ht : t ∈ W) (hu : u ∈ W) (h : t i = u i) : t = u :=
  Finset.card_le_one.mp (p i (t i)) t (mem_fiber.mpr ⟨ht,rfl⟩)
    u (mem_fiber.mpr ⟨hu,h.symm⟩)

private theorem unusedLeft {U W : Finset Triple} {r : ℕ} (p : Pack W) (h : Adds U W r) :
    degree U 0 0 = 0 := by
  have up := p 0 0
  have e : degree W 0 0 = degree U 0 0 + 1 := by simpa using h 0 0
  omega

private theorem unusedRight {U W : Finset Triple} {r : ℕ} (p : Pack W) (h : Adds U W r) :
    degree U 1 r = 0 := by
  have up := p 1 r
  have e : degree W 1 r = degree U 1 r + 1 := by simpa using h 1 r
  omega

private theorem newLeft {U W : Finset Triple} {r : ℕ} (p : Pack W) (h : Adds U W r) :
    ∃ t : (W \ U : Finset Triple), t.val 0 = 0 := by
  have e : degree W 0 0 = degree U 0 0 + 1 := by simpa using h 0 0
  obtain ⟨t,ht,hzero⟩ := degree_pos.1 (show 0 < degree W 0 0 by omega)
  have hnot : t ∉ U := by
    intro hu
    have pos : 0 < degree U 0 0 := degree_pos.2 ⟨t,hu,hzero⟩
    have used := unusedLeft p h
    omega
  exact ⟨⟨t,Finset.mem_sdiff.2 ⟨ht,hnot⟩⟩,hzero⟩

private def Step (U : Finset Triple) (x y : Triple) : Prop :=
  ∃ t ∈ U, t 1 = x 1 ∧ t 0 = y 0

private theorem stepExists {U W : Finset Triple} {r : ℕ} (pU : Pack U) (pW : Pack W)
    (h : Adds U W r) (x : (W \ U : Finset Triple)) (nx : x.val 1 ≠ r) :
    ∃ y : (W \ U : Finset Triple), Step U x.val y.val := by
  have px := Finset.mem_sdiff.1 x.property
  have xW : 0 < degree W 1 (x.val 1) := degree_pos.2 ⟨x.val,px.1,rfl⟩
  have eq : degree W 1 (x.val 1) = degree U 1 (x.val 1) := by simpa [nx] using h 1 (x.val 1)
  obtain ⟨t,ht,right⟩ := degree_pos.1 (show 0 < degree U 1 (x.val 1) by omega)
  have leftU : 0 < degree U 0 (t 0) := degree_pos.2 ⟨t,ht,rfl⟩
  have leftW : 0 < degree W 0 (t 0) := by
    rw [h 0 (t 0)]
    omega
  obtain ⟨y,hy,left⟩ := degree_pos.1 leftW
  have notOld : y ∉ U := by
    intro hyU
    have ey := uniqueAt pU (i := 0) hyU ht left
    subst y
    have eqx := uniqueAt pW (i := 1) hy px.1 right
    exact px.2 (eqx ▸ ht)
  exact ⟨⟨y,Finset.mem_sdiff.2 ⟨hy,notOld⟩⟩,t,ht,right,left.symm⟩

private theorem stepInjective {U W : Finset Triple} (pU : Pack U) (pW : Pack W)
    {x y z : (W \ U : Finset Triple)} (hx : Step U x.val z.val) (hy : Step U y.val z.val) :
    x = y := by
  obtain ⟨u,hu,rU,lU⟩ := hx
  obtain ⟨v,hv,rV,lV⟩ := hy
  have eq := uniqueAt pU (i := 0) hu hv (lU.trans lV.symm)
  subst v
  exact Subtype.ext (uniqueAt pW (i := 1) (Finset.mem_sdiff.1 x.property).1
    (Finset.mem_sdiff.1 y.property).1 (rU.symm.trans rV))

private theorem findTerminal {U W : Finset Triple} {r : ℕ} (pU : Pack U) (pW : Pack W)
    (h : Adds U W r) (start : (W \ U : Finset Triple)) (hs : start.val 0 = 0) :
    ∃ finish : (W \ U : Finset Triple), finish.val 1 = r ∧
      ReflTransGen (fun x y : (W \ U : Finset Triple) => Step U x.val y.val) start finish := by
  classical
  let next (x y : (W \ U : Finset Triple)) := Step U x.val y.val
  let Reach := {w : (W \ U : Finset Triple) // ReflTransGen next start w}
  by_contra hf
  have available (v : Reach) : ∃ u, next v.val u :=
    stepExists pU pW h v.val (fun eq => hf ⟨v.val,eq,v.property⟩)
  let f (v : Reach) : Reach :=
    ⟨(available v).choose, v.property.tail (available v).choose_spec⟩
  have send (v : Reach) : next v.val (f v).val := (available v).choose_spec
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact stepInjective pU pW (send x) (congrArg Subtype.val he ▸ send y)
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective inj ⟨start,ReflTransGen.refl⟩
  have last : next v.val start := by simpa only [hv] using send v
  obtain ⟨u,hu,_,hu0⟩ := last
  have pos : 0 < degree U 0 0 := degree_pos.2 ⟨u,hu,hu0.trans hs⟩
  have off := unusedLeft pW h
  omega

private theorem pos_iff_leftImage {W : Finset Triple} {j : ℕ} :
    j ∈ W.image (fun t => t 0) ↔ 0 < degree W 0 j :=
  Finset.mem_image.trans degree_pos.symm

private theorem newCard {U W : Finset Triple} {r : ℕ} (pU : Pack U) (pW : Pack W) (h : Adds U W r) :
    W.card = U.card + 1 := by
  have eq : W.image (fun t => t 0) = insert 0 (U.image (fun t => t 0)) := by
    ext j
    rw [Finset.mem_insert, pos_iff_leftImage, pos_iff_leftImage, h 0 j]
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj]
  have zero : 0 ∉ U.image (fun t => t 0) := by rw [pos_iff_leftImage, unusedLeft pW h]; omega
  have injU : Set.InjOn (fun t : Triple => t 0) (↑U : Set Triple) :=
    fun _ h1 _ h2 eq => uniqueAt pU h1 h2 eq
  have injW : Set.InjOn (fun t : Triple => t 0) (↑W : Set Triple) :=
    fun _ h1 _ h2 eq => uniqueAt pW h1 h2 eq
  simpa only [Finset.card_insert_of_notMem zero, Finset.card_image_of_injOn injU,
    Finset.card_image_of_injOn injW] using congrArg Finset.card eq

private theorem newDiffCard {U W : Finset Triple} {r k : ℕ} (pU : Pack U) (pW : Pack W)
    (h : Adds U W r) (cost : distance U W ≤ 2*k+1) : (W \ U).card ≤ k+1 := by
  have card := newCard pU pW h
  have cU := Finset.card_sdiff_add_card_inter U W
  have cW := Finset.card_sdiff_add_card_inter W U
  rw [Finset.inter_comm W U] at cW
  unfold distance at cost
  omega

private def choices (B U : Finset Triple) (i : ℕ) : Finset Triple := fiber (B \ U) 0 i

private theorem choiceSubset (B U : Finset Triple) (i : ℕ) :
    choices B U i ⊆ fiber B 0 i := by
  intro t ht
  have e : t ∈ B \ U ∧ t 0 = i := mem_fiber.1 ht
  exact mem_fiber.2 ⟨(Finset.mem_sdiff.1 e.1).1,e.2⟩

private theorem choiceCard {B U : Finset Triple} {b : ℕ} (sp : Sparse b B) (inc : U ⊆ B)
    (u : U) : (choices B U (u.val 0)).card ≤ 2 := by
  have hsub : insert u.val (choices B U (u.val 0)) ⊆ fiber B 0 (u.val 0) := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht'
    · exact mem_fiber.2 ⟨inc u.property,rfl⟩
    · exact choiceSubset B U (u.val 0) ht'
  have h := (Finset.card_le_card hsub).trans (sp.2 0 (u.val 0))
  have hn : u.val ∉ choices B U (u.val 0) := by
    intro hm
    exact (Finset.mem_sdiff.1 (mem_fiber.1 hm).1).2 u.property
  rw [Finset.card_insert_of_notMem hn] at h
  omega

private structure Encoding (B U : Finset Triple) (b : ℕ) where
  first : (choices B U 0 : Type) ↪ Fin b
  next : ∀ u : U, (choices B U (u.val 0) : Type) ↪ Bool

private theorem encodingExists {B U : Finset Triple} {b : ℕ} (sp : Sparse b B) (inc : U ⊆ B) :
    Nonempty (Encoding B U b) := by
  classical
  have root : Nonempty ((choices B U 0 : Type) ↪ Fin b) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_fin]
    exact (Finset.card_le_card (choiceSubset B U 0)).trans sp.1
  have further (u : U) : Nonempty ((choices B U (u.val 0) : Type) ↪ Bool) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_bool]
    exact choiceCard sp inc u
  exact ⟨⟨Classical.choice root, fun u => Classical.choice (further u)⟩⟩

private def BitStep {B U : Finset Triple} {b : ℕ} (enc : Encoding B U b)
    (x : Triple) (bit : Bool) (y : Triple) : Prop :=
  ∃ u : U, u.val 1 = x 1 ∧
    ∃ hy : y ∈ choices B U (u.val 0), enc.next u ⟨y,hy⟩ = bit

private theorem deterministic {B U : Finset Triple} {b : ℕ} (enc : Encoding B U b)
    (pU : Pack U) (x : Triple) (bit : Bool) (y z : Triple)
    (h : BitStep enc x bit y) (h' : BitStep enc x bit z) : y = z := by
  obtain ⟨u,hu,hy,eqy⟩ := h
  obtain ⟨v,hv,hz,eqz⟩ := h'
  have eq : u = v := Subtype.ext (uniqueAt pU (i := 1) u.property v.property (hu.trans hv.symm))
  subst v
  exact congrArg Subtype.val ((enc.next u).injective (eqy.trans eqz.symm))

private theorem stops {B U : Finset Triple} {b : ℕ} {enc : Encoding B U b}
    {x : Triple} (h : degree U 1 (x 1) = 0) (c : Bool) (y : Triple) :
    ¬ BitStep enc x c y := by
  rintro ⟨u,hu,_,_⟩
  have pos : 0 < degree U 1 (x 1) := degree_pos.2 ⟨u.val,u.property,hu⟩
  omega

private inductive Follow (R : Triple → Bool → Triple → Prop) :
    Triple → List Bool → Triple → Prop
  | nil (t : Triple) : Follow R t [] t
  | cons {t u v : Triple} {c : Bool} {cs : List Bool} :
      R t c u → Follow R u cs v → Follow R t (c :: cs) v

private theorem chainCode {V : Type*} {R : V → V → Prop} {G : Triple → Bool → Triple → Prop}
    (val : V → Triple) (lift : ∀ x y, R x y → ∃ c, G (val x) c (val y))
    (tail : List V) : ∀ x y, (x :: tail).IsChain R → (x :: tail).getLast? = some y →
      ∃ l : List Bool, l.length = tail.length ∧ Follow G (val x) l (val y) := by
  induction tail with
  | nil =>
    intro x y _ h
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst y
    exact ⟨[],rfl,Follow.nil _⟩
  | cons u us ih =>
    intro x y h last
    obtain ⟨first,rest⟩ := List.isChain_cons_cons.1 h
    obtain ⟨c,hc⟩ := lift x u first
    have endRest : (u :: us).getLast? = some y := by
      simpa only [List.getLast?_cons_cons] using last
    obtain ⟨cs,len,reach⟩ := ih u y rest endRest
    exact ⟨c :: cs, by simp [len], Follow.cons hc reach⟩

private theorem followedPrefix {G : Triple → Bool → Triple → Prop}
    (det : ∀ x c y z, G x c y → G x c z → y = z) {x y : Triple} {word : List Bool}
    (h : Follow G x word y) : ∀ (extra : List Bool) {z : Triple},
      Follow G x (word ++ extra) z → Follow G y extra z := by
  induction h with
  | nil => intro extra z h; exact h
  | cons step rest ih =>
    intro extra z h'
    cases h' with
    | cons step' htail =>
      have unique := det _ _ _ _ step step'
      subst_vars
      exact ih extra htail

private theorem atTerminal {G : Triple → Bool → Triple → Prop} {x y : Triple} {word : List Bool}
    (h : Follow G x word y) (stop : ∀ c t, ¬ G x c t) : x = y := by
  cases h with
  | nil => rfl
  | cons st _ => exact (stop _ _ st).elim

private structure LeafCode {B U : Finset Triple} {b : ℕ} (enc : Encoding B U b) (r k : ℕ) where
  start : (choices B U 0 : Type)
  finish : Triple
  finishRight : finish 1 = r
  terminal : degree U 1 r = 0
  word : List Bool
  lengthBound : word.length ≤ k
  path : Follow (BitStep enc) start.val word finish

private theorem encodeLeaf {B U W : Finset Triple} {b r k : ℕ} (enc : Encoding B U b)
    (inc : W ⊆ B) (pU : Pack U) (pW : Pack W)
    (h : Adds U W r) (cost : distance U W ≤ 2*k+1) : Nonempty (LeafCode enc r k) := by
  classical
  have liftChoices (w : (W \ U : Finset Triple)) : w.val ∈ choices B U (w.val 0) := by
    have hw := Finset.mem_sdiff.1 w.property
    exact mem_fiber.2 ⟨Finset.mem_sdiff.2 ⟨inc hw.1,hw.2⟩,rfl⟩
  obtain ⟨start,hs⟩ := newLeft pW h
  have sh : start.val ∈ choices B U 0 := hs ▸ liftChoices start
  obtain ⟨finish,hf,reach⟩ := findTerminal pU pW h start hs
  obtain ⟨tail,nd,chain,last⟩ := DirectedMatching.nodupChain_of_reflTransGen reach
  have lift (x y : (W \ U : Finset Triple)) (hstep : Step U x.val y.val) :
      ∃ c, BitStep enc x.val c y.val := by
    obtain ⟨u,hu,hr,hl⟩ := hstep
    have hy : y.val ∈ choices B U (u 0) := hl.symm ▸ liftChoices y
    let v : U := ⟨u,hu⟩
    exact ⟨enc.next v ⟨y.val,hy⟩,v,hr,hy,rfl⟩
  obtain ⟨word,len,path⟩ := chainCode Subtype.val lift tail start finish chain last
  have bound := nd.length_le_card
  rw [Fintype.card_coe] at bound
  simp only [List.length_cons] at bound
  have cf := newDiffCard pU pW h cost
  exact ⟨⟨⟨start.val,sh⟩,finish.val,hf,unusedRight pW h,word,by omega,path⟩⟩

theorem looseStarCode {m b : ℕ} {a : Fin m → ℕ} (h : Loose b a) : StarCode b a := by
  classical
  obtain ⟨B,U,sp,inc,pU,each⟩ := h
  let enc := Classical.choice (encodingExists sp inc)
  have eligible (r : Fin m) : Nonempty (LeafCode enc r.val (a r)) := by
    obtain ⟨W,wB,pW,cost,add⟩ := each r
    exact encodeLeaf enc wB pU pW add cost
  let code (r : Fin m) := Classical.choice (eligible r)
  refine ⟨fun r => enc.first (code r).start, fun r => (code r).word,
    fun r => (code r).lengthBound, ?_⟩
  intro r s hs pw
  have eqStart := enc.first.injective hs
  have eqVal : (code r).start.val = (code s).start.val := congrArg Subtype.val eqStart
  obtain ⟨extra, hextra⟩ := pw
  have p : Follow (BitStep enc) (code r).start.val ((code r).word ++ extra) (code s).finish :=
    hextra.symm ▸ eqVal.symm ▸ (code s).path
  have rest := followedPrefix (deterministic enc pU) (code r).path extra p
  have nr : degree U 1 ((code r).finish 1) = 0 :=
    (code r).finishRight.symm ▸ (code r).terminal
  have finished := atTerminal rest (stops nr)
  exact Fin.ext ((code r).finishRight.symm.trans ((congrArg (fun t : Triple => t 1) finished).trans
    (code s).finishRight))

end PEqualNP.Outside.L_meta_61147

namespace PEqualNP.Outside.L_meta_61147.Kraft

def binaryValue : List Bool → ℕ
  | [] => 0
  | x :: xs => (if x then 2 ^ xs.length else 0) + binaryValue xs

theorem binaryValue_lt (xs : List Bool) : binaryValue xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases x <;> simp [binaryValue,pow_succ,Nat.mul_two] <;> omega

theorem binaryValue_append (xs ys : List Bool) :
    binaryValue (xs ++ ys) = binaryValue xs * 2 ^ ys.length + binaryValue ys := by
  induction xs with
  | nil => simp [binaryValue]
  | cons x xs ih =>
    cases x <;> simp [binaryValue,ih,pow_add,Nat.add_mul]
    omega

def binaryWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | h + 1, n =>
    if 2 ^ h ≤ n then true :: binaryWord h (n - 2 ^ h) else false :: binaryWord h n

theorem length_binaryWord (h n : ℕ) : (binaryWord h n).length = h := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    by_cases high : 2 ^ h ≤ n <;> simp [binaryWord,high,ih]

theorem binaryValue_binaryWord {h n : ℕ} (lt : n < 2 ^ h) :
    binaryValue (binaryWord h n) = n := by
  induction h generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using lt
    subst n
    rfl
  | succ h ih =>
    have bound : n < 2 ^ h + 2 ^ h := by simpa [pow_succ,Nat.mul_two] using lt
    by_cases high : 2 ^ h ≤ n
    · simp [binaryWord,high,binaryValue,length_binaryWord,ih (show n - 2 ^ h < 2 ^ h by omega)]
    · simp [binaryWord,high,binaryValue,ih (Nat.lt_of_not_ge high)]

theorem necessary {m H b : ℕ} {a : Fin m → ℕ} (ha : ∀ i, a i ≤ H)
    (head : Fin m → Fin b) (word : Fin m → List Bool)
    (len : ∀ i, (word i).length ≤ a i)
    (free : ∀ i j, head i = head j → List.IsPrefix (word i) (word j) → i = j) :
    (∑ i, 2 ^ (H-a i)) ≤ b * 2 ^ H := by
  classical
  let Tail := fun i : Fin m => Fin (H - (word i).length) → Bool
  let extend := fun (i : Fin m) (t : Tail i) => word i ++ List.ofFn t
  have extLen (i : Fin m) (t : Tail i) : (extend i t).length = H := by
    have bound := (len i).trans (ha i)
    simp [extend,Tail,Nat.add_sub_of_le bound]
  let shot (i : Fin m) (t : Tail i) : Fin H → Bool :=
    fun j => (extend i t).get (Fin.cast (extLen i t).symm j)
  have shotFull (i : Fin m) (t : Tail i) : List.ofFn (shot i t) = extend i t := by
    rw [← List.ofFn_get (extend i t)]
    apply List.ext_get
    · simp [extLen]
    · intro j hj hj'
      simp [shot]
  let map : (Σ i, Tail i) → Fin b × (Fin H → Bool) := fun u => (head u.1,shot u.1 u.2)
  have inj : Function.Injective map := by
    rintro ⟨i,t⟩ ⟨j,s⟩ eq
    have sameHead : head i = head j := congrArg Prod.fst eq
    have full : extend i t = extend j s := by
      rw [← shotFull i t,← shotFull j s]
      exact congrArg List.ofFn (congrArg Prod.snd eq)
    have same : i = j := by
      rcases le_total (word i).length (word j).length with h | h
      · apply free i j sameHead
        apply (List.isPrefix_append_of_length (l₃ := List.ofFn s) h).mp
        change List.IsPrefix (word i) (extend j s)
        rw [← full]
        exact List.prefix_append _ _
      · symm
        apply free j i sameHead.symm
        apply (List.isPrefix_append_of_length (l₃ := List.ofFn t) h).mp
        change List.IsPrefix (word j) (extend i t)
        rw [full]
        exact List.prefix_append _ _
    subst j
    have eqTail : t = s := List.ofFn_injective (List.append_cancel_left full)
    subst s
    rfl
  have count := Fintype.card_le_of_injective map inj
  simp only [Fintype.card_sigma,Fintype.card_prod,Tail,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_bool] at count
  have monotone : (∑ i, 2 ^ (H - a i)) ≤ ∑ i, 2 ^ (H - (word i).length) := by
    apply Finset.sum_le_sum
    intro i _
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (len i) H)
  exact monotone.trans count

private def Earlier {m : ℕ} (a : Fin m → ℕ) (i j : Fin m) : Prop :=
  a i < a j ∨ (a i = a j ∧ i < j)

private theorem earlier_trans {m : ℕ} {a : Fin m → ℕ} {i j k : Fin m}
    (h₁ : Earlier a i j) (h₂ : Earlier a j k) : Earlier a i k := by
  rcases h₁ with hi | ⟨hi,hf⟩ <;> rcases h₂ with hj | ⟨hj,hg⟩
  · exact Or.inl (hi.trans hj)
  · exact Or.inl (hj ▸ hi)
  · exact Or.inl (hi ▸ hj)
  · exact Or.inr ⟨hi.trans hj,hf.trans hg⟩

private theorem earlier_total {m : ℕ} (a : Fin m → ℕ) {i j : Fin m}
    (ne : i ≠ j) : Earlier a i j ∨ Earlier a j i := by
  rcases lt_trichotomy (a i) (a j) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne ne with f | f
    · exact Or.inl (Or.inr ⟨h,f⟩)
    · exact Or.inr (Or.inr ⟨h.symm,f⟩)
  · exact Or.inr (Or.inl h)

theorem sufficient {m H b : ℕ} {a : Fin m → ℕ} (ha : ∀ i, a i ≤ H)
    (capacity : (∑ i, 2 ^ (H-a i)) ≤ b * 2 ^ H) :
    ∃ head : Fin m → Fin b, ∃ word : Fin m → List Bool,
      (∀ i, (word i).length = a i) ∧
      ∀ i j, head i = head j → List.IsPrefix (word i) (word j) → i = j := by
  classical
  let weight := fun i : Fin m => 2 ^ (H-a i)
  let before := fun i : Fin m => Finset.univ.filter (fun j => Earlier a j i)
  let start := fun i => (before i).sum weight
  have positive (i : Fin m) : 0 < weight i := by unfold weight; positivity
  have self (i : Fin m) : i ∉ before i := by
    intro e
    exact ((Finset.mem_filter.mp e).2).elim (lt_irrefl _) (fun h => lt_irrefl _ h.2)
  have add (i : Fin m) : (insert i (before i)).sum weight = start i + weight i := by
    rw [Finset.sum_insert (self i)]
    exact Nat.add_comm _ _
  have endBound (i : Fin m) : start i + weight i ≤ b * 2 ^ H := by
    rw [← add i]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans capacity
  have separated {i j : Fin m} (e : Earlier a i j) : start i + weight i ≤ start j := by
    rw [← add i]
    apply Finset.sum_le_sum_of_subset
    intro v hv
    rcases Finset.mem_insert.mp hv with eq | hv
    · subst v
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,earlier_trans (Finset.mem_filter.mp hv).2 e⟩
  have aligned (i : Fin m) : weight i ∣ start i := by
    apply Finset.dvd_sum
    intro j hj
    have order : a j ≤ a i := ((Finset.mem_filter.mp hj).2).elim Nat.le_of_lt (fun h => h.1.le)
    refine ⟨2 ^ (a i - a j),?_⟩
    have exp : H-a i + (a i - a j) = H-a j := by have := ha i; omega
    simp only [weight,← pow_add,exp]
  have full (i : Fin m) : weight i * 2 ^ a i = 2 ^ H := by
    unfold weight
    rw [← pow_add,Nat.sub_add_cancel (ha i)]
  let slot := fun i => start i / weight i
  have slotStart (i : Fin m) : weight i * slot i = start i := Nat.mul_div_cancel' (aligned i)
  have headLt (i : Fin m) : slot i / 2 ^ a i < b := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    apply Nat.lt_of_mul_lt_mul_left (a := weight i)
    rw [slotStart,← Nat.mul_left_comm,full]
    have low := endBound i
    have pw := positive i
    omega
  let head := fun i : Fin m => (⟨slot i / 2 ^ a i,headLt i⟩ : Fin b)
  let word := fun i : Fin m => binaryWord (a i) (slot i % 2 ^ a i)
  have wordLen (i : Fin m) : (word i).length = a i := length_binaryWord ..
  have place (i : Fin m) : start i = (head i).val * 2 ^ H + weight i * binaryValue (word i) := by
    have hval := binaryValue_binaryWord (Nat.mod_lt (slot i) (show 0 < 2 ^ a i by positivity))
    have hs := Nat.div_add_mod (slot i) (2 ^ a i)
    change binaryValue (word i) = slot i % 2 ^ a i at hval
    rw [hval,← full i,← slotStart i]
    change weight i * slot i = slot i / 2 ^ a i * (weight i * 2 ^ a i) + _
    rw [Nat.mul_comm (2 ^ a i)] at hs
    rw [← Nat.mul_left_comm,← Nat.mul_add,hs]
  refine ⟨head,word,wordLen,?_⟩
  intro i j same pref
  by_contra ne
  obtain ⟨tail,e⟩ := pref
  have aeq : a i + tail.length = a j := by
    have leq := congrArg List.length e
    simpa only [List.length_append,wordLen] using leq
  have fac : weight j * 2 ^ tail.length = weight i := by
    unfold weight
    rw [← pow_add]
    congr 1
    have bound := ha j
    omega
  have move : start j = start i + weight j * binaryValue tail := by
    calc
      _ = (head j).val * 2 ^ H + weight j * binaryValue (word j) := place j
      _ = (head i).val * 2 ^ H +
          weight j * (binaryValue (word i) * 2 ^ tail.length + binaryValue tail) := by
        rw [← same,← e,binaryValue_append]
      _ = ((head i).val * 2 ^ H + (weight j * 2 ^ tail.length) * binaryValue (word i)) +
          weight j * binaryValue tail := by ring
      _ = _ := by rw [fac,← place i]
  have ltWeight : weight j * binaryValue tail < weight i := by
    rw [← fac]
    exact (Nat.mul_lt_mul_left (positive j)).2 (binaryValue_lt tail)
  rcases earlier_total a ne with o | o
  · have gap := separated o
    omega
  · have gap := separated o
    have pw := positive j
    omega

end PEqualNP.Outside.L_meta_61147.Kraft

namespace PEqualNP.Outside.L_meta_61147

open scoped BigOperators

abbrev Node (m q : ℕ) := Fin q ⊕ Fin m

structure Forest (m q b : ℕ) (a : Fin m → ℕ) where
  parent : Node m q → Option (Fin q)
  depth : Node m q → ℕ
  atRoot : ∀ x, parent x = none → depth x = 0
  atNode : ∀ x v, parent x = some v → depth x = depth (.inl v) + 1
  leafDepth : ∀ r, depth (.inr r) ≤ a r
  rootCard : (Finset.univ.filter (fun x => parent x = none)).card ≤ b
  nodeCard : ∀ v, (Finset.univ.filter (fun x => parent x = some v)).card ≤ 2

def Active {m : ℕ} (q : ℕ) (on : Bool) (X Y : Finset (Fin m)) (i : Fin 3) (j : ℕ) : Prop :=
  (m+1 ≤ j ∧ j < m+1+q) ∨
    (if i = 0 then on = true ∧ j = 0 else ∃ r ∈ (if i = 1 then X else Y), r.val = j)

instance {m : ℕ} (q : ℕ) (on : Bool) (X Y : Finset (Fin m)) (i : Fin 3) (j : ℕ) :
    Decidable (Active q on X Y i j) := by
  unfold Active
  infer_instance

def Valid {m : ℕ} (q : ℕ) (B : Finset Triple) (on : Bool) (X Y : Finset (Fin m))
    (W : Finset Triple) : Prop :=
  W ⊆ B ∧ ∀ i j, degree W i j = (if Active q on X Y i j then 1 else 0)

variable {m q b : ℕ} {a : Fin m → ℕ}

private def inside (m : ℕ) (v : Fin q) : ℕ := m+1+v.val

private def right (x : Node m q) : ℕ :=
  x.elim (inside m) Fin.val

private def left (p : Option (Fin q)) : ℕ :=
  p.elim 0 (inside m)

private theorem right_inj : Function.Injective (@right m q) := by
  rintro (v | r) (w | s) h
  · congr 1
    apply Fin.ext
    have e : m+1+v.val = m+1+w.val := h
    omega
  · have e : m+1+v.val = s.val := h
    have hs := s.isLt
    omega
  · have e : r.val = m+1+w.val := h
    have hr := r.isLt
    omega
  · congr 1
    exact Fin.ext h

private theorem left_inj : Function.Injective (@left m q) := by
  rintro (_ | v) (_ | w) h
  · rfl
  · have e : 0 = m+1+w.val := h
    omega
  · have e : m+1+v.val = 0 := h
    omega
  · congr 1
    apply Fin.ext
    have e : m+1+v.val = m+1+w.val := h
    omega

private def triple (l r : ℕ) : Triple := ![l,r,r]

private def diag (v : Fin q) : Triple := triple (inside m v) (inside m v)

private def link (F : Forest m q b a) (x : Node m q) : Triple :=
  triple (left (m := m) (F.parent x)) (right x)

private def diagEmb (m q : ℕ) : Fin q ↪ Triple :=
  ⟨@diag m q, fun v w h =>
    Sum.inl.inj (right_inj (congrFun h (1 : Fin 3) :
      right (Sum.inl v : Node m q) = right (.inl w)))⟩

private def linkEmb (F : Forest m q b a) : Node m q ↪ Triple :=
  ⟨link F, fun _ _ h => right_inj (congrFun h (1 : Fin 3))⟩

private theorem diag_ne_link (F : Forest m q b a) (v : Fin q) (x : Node m q) :
    diag (m := m) v ≠ link F x := by
  intro e
  have hx : (Sum.inl v : Node m q) = x := right_inj (congrFun e (1 : Fin 3))
  subst x
  have hp : (some v : Option (Fin q)) = F.parent (.inl v) :=
    left_inj (congrFun e (0 : Fin 3))
  have d := F.atNode (.inl v) v hp.symm
  omega

private def made (F : Forest m q b a) (D : Finset (Fin q)) (V : Finset (Node m q)) :
    Finset Triple :=
  D.map (diagEmb m q) ∪ V.map (linkEmb F)

private theorem memMade {F : Forest m q b a} {D : Finset (Fin q)} {V : Finset (Node m q)}
    {t : Triple} :
    t ∈ made F D V ↔ (∃ v ∈ D, diag (m := m) v = t) ∨ ∃ x ∈ V, link F x = t := by
  rw [made, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  rfl

private theorem mapsDisjoint (F : Forest m q b a) (D : Finset (Fin q)) (V : Finset (Node m q)) :
    Disjoint (D.map (diagEmb m q)) (V.map (linkEmb F)) := by
  apply Finset.disjoint_left.2
  intro t hd hv
  obtain ⟨d,_,he⟩ := Finset.mem_map.1 hd
  obtain ⟨v,_,hv'⟩ := Finset.mem_map.1 hv
  exact diag_ne_link F d v (he.trans hv'.symm)

private theorem cardMade (F : Forest m q b a) (D : Finset (Fin q)) (V : Finset (Node m q)) :
    (made F D V).card = D.card + V.card := by
  rw [made, Finset.card_union_of_disjoint (mapsDisjoint F D V), Finset.card_map, Finset.card_map]

private theorem madeMonotone (F : Forest m q b a) {D D' : Finset (Fin q)}
    {V V' : Finset (Node m q)} (hd : D ⊆ D') (hv : V ⊆ V') :
    made F D V ⊆ made F D' V' := by
  intro t h
  rcases memMade.1 h with ⟨d,hm,eq⟩ | ⟨x,hm,eq⟩
  · exact memMade.2 (Or.inl ⟨d,hd hm,eq⟩)
  · exact memMade.2 (Or.inr ⟨x,hv hm,eq⟩)

private theorem decompose (F : Forest m q b a) {W : Finset Triple}
    (hw : W ⊆ made F Finset.univ Finset.univ) :
    ∃ (D : Finset (Fin q)) (V : Finset (Node m q)), W = made F D V := by
  refine ⟨Finset.univ.filter (fun v => diag (m := m) v ∈ W),
    Finset.univ.filter (fun x => link F x ∈ W), ?_⟩
  ext t
  rw [memMade]
  constructor
  · intro h
    rcases memMade.1 (hw h) with ⟨v,_,eq⟩ | ⟨x,_,eq⟩
    · exact Or.inl ⟨v, by simp [eq,h],eq⟩
    · exact Or.inr ⟨x, by simp [eq,h],eq⟩
  · rintro (⟨v,hm,rfl⟩ | ⟨x,hm,rfl⟩)
    · exact (Finset.mem_filter.1 hm).2
    · exact (Finset.mem_filter.1 hm).2

private theorem degreeMade (F : Forest m q b a) (D : Finset (Fin q))
    (V : Finset (Node m q)) (i : Fin 3) (j : ℕ) :
    degree (made F D V) i j = (D.filter (fun v => diag (m := m) v i = j)).card +
      (V.filter (fun x => link F x i = j)).card := by
  have hdis : Disjoint ((D.map (diagEmb m q)).filter (fun t => t i = j))
      ((V.map (linkEmb F)).filter (fun t => t i = j)) :=
    (mapsDisjoint F D V).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold degree fiber made
  rw [Finset.filter_union, Finset.card_union_of_disjoint hdis, Finset.filter_map, Finset.filter_map,
    Finset.card_map, Finset.card_map]
  rfl

private def children (F : Forest m q b a) (V : Finset (Node m q)) (p : Option (Fin q)) :=
  V.filter (fun x => F.parent x = p)

private theorem filterSingleton {α : Type*} [DecidableEq α] (s : Finset α) (x : α) :
    (s.filter (· = x)).card = if x ∈ s then 1 else 0 := by
  by_cases h : x ∈ s
  · have e : s.filter (· = x) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨And.right, fun hy => ⟨hy.symm ▸ h,hy⟩⟩
    simp [h,e]
  · have e : s.filter (· = x) = ∅ := Finset.filter_eq_empty_iff.2 (fun _ hy eq => h (eq ▸ hy))
    simp [h,e]

private theorem leftDegree (F : Forest m q b a) (D : Finset (Fin q))
    (V : Finset (Node m q)) (p : Option (Fin q)) :
    degree (made F D V) 0 (left (m := m) p) =
      p.elim 0 (fun v => if v ∈ D then 1 else 0) + (children F V p).card := by
  rw [degreeMade]
  have linkEq (x : Node m q) : link F x 0 = left (m := m) p ↔ F.parent x = p :=
    left_inj.eq_iff
  have dEq (v : Fin q) : diag (m := m) v 0 = left (m := m) p ↔ some v = p := by
    change left (m := m) (some v) = left (m := m) p ↔ _
    exact left_inj.eq_iff
  simp only [linkEq,dEq,children]
  cases p with
  | none => simp
  | some v => simp only [Option.some.injEq, Option.elim]; rw [filterSingleton]

private theorem rightDegree (F : Forest m q b a) (D : Finset (Fin q))
    (V : Finset (Node m q)) (i : Fin 3) (hi : i ≠ 0) (x : Node m q) :
    degree (made F D V) i (right x) =
      x.elim (fun v => if v ∈ D then 1 else 0) (fun _ => 0) + (if x ∈ V then 1 else 0) := by
  rw [degreeMade]
  have linkEq (z : Node m q) : link F z i = right x ↔ z = x := by
    fin_cases i <;> first | contradiction | exact right_inj.eq_iff
  have dEq (v : Fin q) : diag (m := m) v i = right x ↔ Sum.inl v = x := by
    fin_cases i <;> first | contradiction | (change right (Sum.inl v : Node m q) = right x ↔ _; exact right_inj.eq_iff)
  simp only [linkEq,dEq]
  rw [filterSingleton]
  cases x with
  | inl v => simp only [Sum.inl.injEq,Sum.elim_inl]; rw [filterSingleton]
  | inr r => simp

private theorem zeroLeft (F : Forest m q b a) (D : Finset (Fin q))
    (V : Finset (Node m q)) (j : ℕ) (h : ∀ p : Option (Fin q), left (m := m) p ≠ j) :
    degree (made F D V) 0 j = 0 := by
  rw [degreeMade]
  have hd : D.filter (fun v => diag (m := m) v 0 = j) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun v _ => h (some v)
  have hv : V.filter (fun x => link F x 0 = j) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x _ => h (F.parent x)
  simp [hd,hv]

private theorem zeroRight (F : Forest m q b a) (D : Finset (Fin q))
    (V : Finset (Node m q)) (i : Fin 3) (hi : i ≠ 0) (j : ℕ)
    (h : ∀ x : Node m q, right x ≠ j) :
    degree (made F D V) i j = 0 := by
  rw [degreeMade]
  have hd : D.filter (fun v => diag (m := m) v i = j) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro v _
    fin_cases i <;> first | contradiction | exact h (.inl v)
  have hv : V.filter (fun x => link F x i = j) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro x _
    fin_cases i <;> first | contradiction | exact h x
  simp [hd,hv]

private theorem inside_iff (j : ℕ) : (∃ v : Fin q, inside m v = j) ↔ m+1 ≤ j ∧ j < m+1+q := by
  constructor
  · rintro ⟨v,rfl⟩
    unfold inside
    omega
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨j-(m+1),by omega⟩,by unfold inside; simp; omega⟩

private theorem activeInside (on : Bool) (X Y : Finset (Fin m)) (i : Fin 3) (v : Fin q) :
    Active q on X Y i (inside m v) :=
  Or.inl ((inside_iff (m := m) _).1 ⟨v,rfl⟩)

private theorem activeRoot (on : Bool) (X Y : Finset (Fin m)) :
    Active q on X Y 0 0 ↔ on = true := by simp [Active]

private theorem activeLeaf (on : Bool) (X Y : Finset (Fin m)) (i : Fin 3) (hi : i ≠ 0) (r : Fin m) :
    Active q on X Y i r.val ↔ r ∈ (if i = 1 then X else Y) := by
  have lower : ¬ m+1 ≤ r.val := by omega
  simp only [Active, lower, false_and, false_or, hi, ite_false]
  constructor
  · rintro ⟨s,hs,he⟩
    exact (Fin.ext he : s = r) ▸ hs
  · intro h
    exact ⟨r,h,rfl⟩

private structure Proper (F : Forest m q b a) (on : Bool) (X : Finset (Fin m))
    (D : Finset (Fin q)) (V : Finset (Node m q)) : Prop where
  first : (children F V none).card = (if on = true then 1 else 0)
  middle : ∀ u : Fin q, (u ∈ D ↔ Sum.inl u ∉ V) ∧
    (children F V (some u)).card = (if Sum.inl u ∈ V then 1 else 0)
  last : ∀ r : Fin m, Sum.inr r ∈ V ↔ r ∈ X

private theorem validToProper (F : Forest m q b a) (on : Bool) (X Y : Finset (Fin m))
    (D : Finset (Fin q)) (V : Finset (Node m q))
    (h : Valid q (made F Finset.univ Finset.univ) on X Y (made F D V)) :
    X = Y ∧ Proper F on X D V := by
  have leaf (r : Fin m) (i : Fin 3) (hi : i ≠ 0) : Sum.inr r ∈ V ↔ r ∈ (if i = 1 then X else Y) := by
    have hg := h.2 i r.val
    change degree (made F D V) i (right (.inr r : Node m q)) = _ at hg
    rw [rightDegree F D V i hi] at hg
    simp only [activeLeaf on X Y i hi r, Sum.elim_inr, zero_add] at hg
    by_cases hr : r ∈ (if i = 1 then X else Y) <;> by_cases hv : Sum.inr r ∈ V <;>
      simp_all
  have leafX (r : Fin m) : Sum.inr r ∈ V ↔ r ∈ X := by simpa using leaf r 1 (by decide)
  have leafY (r : Fin m) : Sum.inr r ∈ V ↔ r ∈ Y := by simpa using leaf r 2 (by decide)
  refine ⟨Finset.ext fun r => (leafX r).symm.trans (leafY r), ⟨?_,?_,leafX⟩⟩
  · have hg := h.2 0 0
    change degree (made F D V) 0 (left (m := m) (q := q) none) = _ at hg
    simpa only [leftDegree, Option.elim, zero_add, activeRoot] using hg
  · intro u
    have hL := h.2 0 (inside m u)
    have hR := h.2 1 (inside m u)
    change degree (made F D V) 0 (left (m := m) (some u)) = _ at hL
    change degree (made F D V) 1 (right (.inl u : Node m q)) = _ at hR
    rw [leftDegree] at hL
    rw [rightDegree F D V 1 (by decide)] at hR
    simp only [Option.elim,activeInside,ite_true,Sum.elim_inl] at hL hR
    by_cases ud : u ∈ D <;> by_cases uv : Sum.inl u ∈ V <;> simp_all

private theorem properToValid (F : Forest m q b a) (on : Bool) (X : Finset (Fin m))
    (D : Finset (Fin q)) (V : Finset (Node m q)) (h : Proper F on X D V) :
    Valid q (made F Finset.univ Finset.univ) on X X (made F D V) := by
  refine ⟨madeMonotone F (Finset.subset_univ _) (Finset.subset_univ _), ?_⟩
  intro i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      change degree (made F D V) 0 (left (m := m) (q := q) none) = _
      simpa only [leftDegree,Option.elim,zero_add,activeRoot] using h.first
    · by_cases hj' : ∃ v : Fin q, inside m v = j
      · obtain ⟨v,rfl⟩ := hj'
        change degree (made F D V) 0 (left (m := m) (some v)) = _
        rw [leftDegree, ite_eq_left (activeInside on X X 0 v)]
        obtain ⟨hv,child⟩ := h.middle v
        by_cases chosen : Sum.inl v ∈ V <;> simp_all [Option.elim]
      · have notActive : ¬ Active q on X X 0 j := by
          rintro (inc | e)
          · exact hj' ((inside_iff (m := m) j).2 inc)
          · exact hj (by simpa [Active] using e.2)
        rw [ite_eq_right notActive]
        apply zeroLeft F D V
        rintro (_ | v) eq
        · exact hj eq.symm
        · exact hj' ⟨v,eq⟩
  · by_cases hj : ∃ x : Node m q, right x = j
    · obtain ⟨x,rfl⟩ := hj
      rw [rightDegree F D V i hi]
      rcases x with v | r
      · change (if v ∈ D then 1 else 0) + (if Sum.inl v ∈ V then 1 else 0) =
          (if Active q on X X i (inside m v) then 1 else 0)
        rw [ite_eq_left (activeInside on X X i v)]
        have hd := (h.middle v).1
        by_cases hv : Sum.inl v ∈ V <;> simp_all
      · change 0 + (if Sum.inr r ∈ V then 1 else 0) =
          (if Active q on X X i r.val then 1 else 0)
        simp [activeLeaf,hi,h.last r]
    · have notActive : ¬ Active q on X X i j := by
        rintro (inc | extra)
        · obtain ⟨v,hv⟩ := (inside_iff (m := m) j).2 inc
          exact hj ⟨.inl v,hv⟩
        · simp only [hi,ite_false,ite_self] at extra
          obtain ⟨r,_,hr⟩ := extra
          exact hj ⟨.inr r,hr⟩
      rw [ite_eq_right notActive]
      exact zeroRight F D V i hi j (fun x h => hj ⟨x,h⟩)

private theorem proper_leaf_count (F : Forest m q b a) {on : Bool} {X : Finset (Fin m)}
    {D : Finset (Fin q)} {V : Finset (Node m q)} (h : Proper F on X D V) :
    X.card = if on = true then 1 else 0 := by
  have byParent : V.card = (children F V none).card + ∑ u : Fin q, (children F V (some u)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := F.parent) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Fintype.sum_option]
    rfl
  simp_rw [h.first, fun u => (h.middle u).2] at byParent
  have byNode : V.card = (∑ u : Fin q, if Sum.inl u ∈ V then 1 else 0) + X.card := by
    calc
      _ = ∑ x : Node m q, if x ∈ V then 1 else 0 := by simp
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp [h.last]
  omega

private theorem properUnique (F : Forest m q b a) {on on' : Bool} {X : Finset (Fin m)}
    {D D' : Finset (Fin q)} {V V' : Finset (Node m q)}
    (h : Proper F on X D V) (h' : Proper F on' X D' V') : made F D V = made F D' V' := by
  let maxDepth := (Finset.univ : Finset (Node m q)).sup F.depth
  have bound (x : Node m q) : F.depth x ≤ maxDepth := Finset.le_sup (Finset.mem_univ x)
  have agrees (n : ℕ) : ∀ x : Node m q, maxDepth-F.depth x = n → (x ∈ V ↔ x ∈ V') := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      rcases x with u | r
      · have cc : children F V (some u) = children F V' (some u) := by
          ext v
          simp only [children,Finset.mem_filter]
          by_cases hp : F.parent v = some u
          · simp only [hp,and_true]
            have depth := F.atNode v u hp
            exact ih _ (by have up := bound v; omega) v rfl
          · simp [hp]
        have e := (h.middle u).2
        rw [cc,(h'.middle u).2] at e
        by_cases one : Sum.inl u ∈ V <;> by_cases two : Sum.inl u ∈ V' <;> simp_all
      · exact (h.last r).trans (h'.last r).symm
  have vEq : V = V' := Finset.ext fun x => agrees _ x rfl
  have dEq : D = D' := Finset.ext fun u => ((h.middle u).1).trans (vEq ▸ (h'.middle u).1.symm)
  rw [vEq,dEq]

private structure APath (F : Forest m q b a) (x : Node m q) (V : Finset (Node m q)) : Prop where
  endpoint : x ∈ V
  heights : ∀ y ∈ V, F.depth y ≤ F.depth x
  size : V.card = F.depth x + 1
  root : (children F V none).card = 1
  next : ∀ u : Fin q, (children F V (some u)).card =
    (if Sum.inl u ∈ V ∧ Sum.inl u ≠ x then 1 else 0)
  leaf : ∀ r : Fin m, Sum.inr r ∈ V ↔ Sum.inr r = x

private theorem existsPath (F : Forest m q b a) (x : Node m q) :
    ∃ V : Finset (Node m q), APath F x V := by
  have go (n : ℕ) : ∀ x, F.depth x = n → ∃ V, APath F x V := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      cases hp : F.parent x with
      | none =>
        refine ⟨{x}, ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩⟩
        · intro y hy
          rw [Finset.mem_singleton.1 hy]
        · simp [F.atRoot x hp]
        · have keep : children F {x} none = {x} := by
            ext y
            simp only [children,Finset.mem_filter,Finset.mem_singleton]
            exact ⟨And.left, by rintro rfl; exact ⟨rfl,hp⟩⟩
          rw [keep]
          simp
        · intro u; simp [children,hp]
        · simp
      | some v =>
        have dh := F.atNode x v hp
        have less : F.depth (.inl v) < n := by omega
        obtain ⟨V,old⟩ := ih _ less (.inl v) rfl
        have nx : x ∉ V := by
          intro h
          have sz := old.heights x h
          omega
        refine ⟨insert x V, ⟨Finset.mem_insert_self _ _, ?_, ?_, ?_, ?_, ?_⟩⟩
        · intro y hy
          rcases Finset.mem_insert.1 hy with e | hold
          · rw [e]
          · have small := old.heights y hold
            omega
        · rw [Finset.card_insert_of_notMem nx, old.size, dh]
        · simpa [children,Finset.filter_insert,hp] using old.root
        · intro u
          by_cases e : u = v
          · subst u
            have sz : (children F V (some v)).card = 0 := by simpa using old.next v
            have hv : Sum.inl v ∈ insert x V := Finset.mem_insert_of_mem old.endpoint
            have hne : Sum.inl v ≠ x := fun he => nx (he ▸ old.endpoint)
            have nxt : children F (insert x V) (some v) = insert x (children F V (some v)) := by
              simp [children,Finset.filter_insert,hp]
            have skipped : x ∉ children F V (some v) := fun h => nx (Finset.mem_filter.1 h).1
            rw [nxt,Finset.card_insert_of_notMem skipped,sz]
            simp [hv,hne]
          · have nxt : children F (insert x V) (some u) = children F V (some u) := by
              simp [children,Finset.filter_insert,hp,Ne.symm e]
            rw [nxt,old.next]
            have condition : (Sum.inl u ∈ V ∧ Sum.inl u ≠ (Sum.inl v : Node m q)) ↔
                (Sum.inl u ∈ insert x V ∧ Sum.inl u ≠ x) := by
              constructor
              · rintro ⟨hm,_⟩
                exact ⟨Finset.mem_insert_of_mem hm, fun he => nx (he ▸ hm)⟩
              · rintro ⟨hm,hn⟩
                exact ⟨(Finset.mem_insert.1 hm).resolve_left hn, fun e' => e (Sum.inl.inj e')⟩
            by_cases p : Sum.inl u ∈ V ∧ Sum.inl u ≠ (Sum.inl v : Node m q)
            · rw [ite_eq_left p, ite_eq_left (condition.1 p)]
            · rw [ite_eq_right p, ite_eq_right (fun h => p (condition.2 h))]
        · intro r
          simp only [Finset.mem_insert,old.leaf,Sum.inr_ne_inl,or_false]
  exact go _ x rfl

private def diagonalSet (V : Finset (Node m q)) : Finset (Fin q) :=
  Finset.univ.filter fun v => Sum.inl v ∉ V

private theorem idle (F : Forest m q b a) :
    Proper F false ∅ Finset.univ ∅ := by
  constructor
  · simp [children]
  · intro u; simp [children]
  · intro r; simp

private theorem atLeaf (F : Forest m q b a) (r : Fin m) {V : Finset (Node m q)}
    (hv : APath F (.inr r) V) : Proper F true {r} (diagonalSet V) V := by
  constructor
  · simpa using hv.root
  · intro u
    refine ⟨by simp [diagonalSet], ?_⟩
    simpa using hv.next u
  · intro s
    simpa only [Finset.mem_singleton, Sum.inr.injEq] using hv.leaf s

private theorem pathCost (F : Forest m q b a) (r : Fin m) {V : Finset (Node m q)}
    (hv : APath F (.inr r) V) :
    distance (made F Finset.univ ∅) (made F (diagonalSet V) V) ≤ 2*a r+1 := by
  let U := made F (Finset.univ : Finset (Fin q)) ∅
  let W := made F (diagonalSet V) V
  let proj (x : Node m q) := x.elim (diag (m := m)) (fun _ => triple 0 0)
  have old : U \ W ⊆ (V.erase (.inr r)).image proj := by
    intro t ht
    obtain ⟨hu,hw⟩ := Finset.mem_sdiff.1 ht
    rcases memMade.1 hu with ⟨v,_,rfl⟩ | ⟨x,hx,_⟩
    · have removed : Sum.inl v ∈ V := by
        by_contra miss
        exact hw (memMade.2 (Or.inl ⟨v,by simp [diagonalSet,miss],rfl⟩))
      exact Finset.mem_image.2 ⟨.inl v,Finset.mem_erase.2 ⟨Sum.inl_ne_inr,removed⟩,rfl⟩
    · simp at hx
  have new : W \ U ⊆ V.map (linkEmb F) := by
    intro t ht
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.1 ht
    rcases memMade.1 hm with ⟨v,_,rfl⟩ | ⟨x,hx,eq⟩
    · exact (hn (memMade.2 (Or.inl ⟨v,Finset.mem_univ _,rfl⟩))).elim
    · exact Finset.mem_map.2 ⟨x,hx,eq⟩
  have bound1 := (Finset.card_le_card old).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem hv.endpoint] at bound1
  have bound2 := Finset.card_le_card new
  rw [Finset.card_map] at bound2
  change (U \ W).card + (W \ U).card ≤ _
  have size := hv.size
  have budget := F.leafDepth r
  omega

private theorem poolSparse (F : Forest m q b a) (hb : b ≤ 3) :
    Sparse b (made F Finset.univ Finset.univ) := by
  let B := made F Finset.univ Finset.univ
  have root : degree B 0 0 ≤ b := by
    change degree B 0 (left (m := m) (q := q) none) ≤ b
    rw [leftDegree]
    simpa only [Option.elim,zero_add,children] using F.rootCard
  refine ⟨root, fun i j => ?_⟩
  by_cases hi : i = 0
  · subst i
    by_cases hj : ∃ p : Option (Fin q), left (m := m) p = j
    · obtain ⟨(_ | v),rfl⟩ := hj
      · exact root.trans hb
      · rw [leftDegree]
        have child := F.nodeCard v
        change (children F Finset.univ (some v)).card ≤ 2 at child
        simp only [Option.elim,Finset.mem_univ,ite_true]
        omega
    · rw [zeroLeft F Finset.univ Finset.univ j (fun p e => hj ⟨p,e⟩)]
      decide
  · by_cases hj : ∃ x : Node m q, right x = j
    · obtain ⟨(u | r),rfl⟩ := hj <;> rw [rightDegree F Finset.univ Finset.univ i hi] <;> simp
    · rw [zeroRight F Finset.univ Finset.univ i hi j (fun x e => hj ⟨x,e⟩)]
      decide

private theorem poolLimits (F : Forest m q b a) :
    ∀ t ∈ made F Finset.univ Finset.univ, ∀ i, t i < m+1+q := by
  have inLt (v : Fin q) : inside m v < m+1+q := by have hv := v.isLt; unfold inside; omega
  have outLt (p : Option (Fin q)) : left (m := m) p < m+1+q := by
    rcases p with _ | v
    · change 0 < m+1+q; omega
    · exact inLt v
  have rtLt (x : Node m q) : right x < m+1+q := by
    rcases x with v | r
    · exact inLt v
    · have hr := r.isLt; change r.val < m+1+q; omega
  intro t ht i
  rcases memMade.1 ht with ⟨v,_,rfl⟩ | ⟨x,_,rfl⟩
  · fin_cases i <;> exact inLt v
  · fin_cases i
    · exact outLt (F.parent x)
    · exact rtLt x
    · exact rtLt x

theorem strictOfForest (F : Forest m q b a) (hb : b ≤ 3) :
    ∃ (B U : Finset Triple) (L : Fin m → Finset Triple),
      B.card = 2*q+m ∧ Sparse b B ∧ (∀ t ∈ B, ∀ i, t i < m+1+q) ∧
      (∀ r, distance U (L r) ≤ 2*a r+1) ∧
      ∀ (on : Bool) (X Y : Finset (Fin m)) (W : Finset Triple),
        Valid q B on X Y W ↔
          (on = false ∧ X = ∅ ∧ Y = ∅ ∧ W = U) ∨
          (on = true ∧ ∃ r, X = {r} ∧ Y = {r} ∧ W = L r) := by
  classical
  let B := made F Finset.univ Finset.univ
  let U := made F (Finset.univ : Finset (Fin q)) ∅
  choose V hV using fun r : Fin m => existsPath F (.inr r)
  let L (r : Fin m) := made F (diagonalSet (V r)) (V r)
  have size : B.card = 2*q+m := by
    dsimp [B]
    rw [cardMade]
    simp only [Finset.card_univ,Fintype.card_fin,Fintype.card_sum]
    omega
  refine ⟨B,U,L,size,poolSparse F hb,poolLimits F,fun r => pathCost F r (hV r),?_⟩
  intro on X Y W
  constructor
  · intro h
    obtain ⟨D,V',eq⟩ := decompose F h.1
    rw [eq] at h
    obtain ⟨rfl,hproper⟩ := validToProper F on X Y D V' h
    have hcount := proper_leaf_count F hproper
    cases on with
    | false =>
      have empty : X = ∅ := Finset.card_eq_zero.1 (by simpa using hcount)
      subst X
      exact Or.inl ⟨rfl,rfl,rfl,eq.trans (properUnique F hproper (idle F))⟩
    | true =>
      obtain ⟨r,eqX⟩ := Finset.card_eq_one.1 (by simpa using hcount)
      subst X
      exact Or.inr ⟨rfl,r,rfl,rfl,eq.trans (properUnique F hproper (atLeaf F r (hV r)))⟩
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,r,rfl,rfl,rfl⟩)
    · exact properToValid F false ∅ _ _ (idle F)
    · exact properToValid F true {r} _ _ (atLeaf F r (hV r))

end PEqualNP.Outside.L_meta_61147

namespace PEqualNP.Outside.L_meta_61147.Trie

private theorem prefix_le {x y z : List Bool} (hx : x <+: z) (hy : y <+: z)
    (hle : x.length ≤ y.length) : x <+: y := by
  have e : x = y.take x.length := by
    calc
      x = z.take x.length := List.prefix_iff_eq_take.mp hx
      _ = (z.take y.length).take x.length := by rw [List.take_take,min_eq_left hle]
      _ = y.take x.length := congrArg _ (List.prefix_iff_eq_take.mp hy).symm
  rw [List.prefix_iff_eq_take]
  exact e

private theorem clash {p z : List Bool} (f : p ++ [false] <+: z) (t : p ++ [true] <+: z) :
    False := by
  have lengthEq : (p ++ [false]).length = (p ++ [true]).length := by simp
  have pfx := prefix_le f t lengthEq.le
  have equality := pfx.eq_of_length lengthEq
  have q := List.append_cancel_left equality
  simp at q

private theorem separate {x y : List Bool} (hx : ¬ x <+: y) (hy : ¬ y <+: x) :
    ∃ p bit, p ++ [bit] <+: x ∧ p ++ [!bit] <+: y := by
  induction x generalizing y with
  | nil => simp at hx
  | cons x X ih =>
    cases y with
    | nil => simp at hy
    | cons y Y =>
      by_cases eq : x = y
      · subst y
        obtain ⟨p,t,hp,hq⟩ := ih (by simpa using hx) (by simpa using hy)
        exact ⟨x::p,t,by simpa using hp,by simpa using hq⟩
      · have neg : (!x) = y := by cases x <;> cases y <;> simp_all
        exact ⟨[],x,by simp,by simp [neg]⟩

private theorem shared_le {x y p z : List Bool} {bit : Bool}
    (hx : p ++ [bit] <+: x) (hy : p ++ [!bit] <+: y)
    (hx' : z <+: x) (hy' : z <+: y) : z.length ≤ p.length := by
  by_contra! lt
  have len : (p ++ [bit]).length ≤ z.length := by simp; omega
  have len' : (p ++ [!bit]).length ≤ z.length := by simp; omega
  have lp := prefix_le hx hx' len
  have rp := prefix_le hy hy' len'
  cases bit
  · exact clash lp rp
  · exact clash rp lp

private theorem next_bit {x y : List Bool} (pre : x <+: y) (short : x.length < y.length) :
    ∃ bit : Bool, x ++ [bit] <+: y := by
  obtain ⟨xs,e⟩ := pre
  cases xs with
  | nil => simp [← e] at short
  | cons b xs =>
    refine ⟨b,⟨xs,?_⟩⟩
    simpa [List.append_assoc] using e

structure Code (m b : ℕ) where
  head : Fin m → Fin b
  word : Fin m → List Bool
  free : ∀ i j, head i = head j → word i <+: word j → i = j

variable {m b : ℕ} (C : Code m b)

abbrev Mark (b : ℕ) := Fin b × List Bool

def Pre (p q : Mark b) : Prop := p.1 = q.1 ∧ p.2 <+: q.2

def Short (p q : Mark b) : Prop := Pre p q ∧ p.2.length < q.2.length

theorem pre_trans {p q r : Mark b} (h : Pre p q) (s : Pre q r) : Pre p r :=
  ⟨h.1.trans s.1,h.2.trans s.2⟩

theorem pre_le {p q r : Mark b} (h : Pre p r) (s : Pre q r)
    (le : p.2.length ≤ q.2.length) : Pre p q :=
  ⟨h.1.trans s.1.symm,prefix_le h.2 s.2 le⟩

theorem pre_eq {p q : Mark b} (h : Pre p q) (le : q.2.length ≤ p.2.length) : p = q :=
  Prod.ext h.1 (h.2.eq_of_length_le le)

namespace Code

def leaf (i : Fin m) : Mark b := (C.head i,C.word i)

def forks (p : Mark b) : Prop :=
  (∃ i, Pre (p.1,p.2 ++ [false]) (C.leaf i)) ∧
  (∃ i, Pre (p.1,p.2 ++ [true]) (C.leaf i))

noncomputable def branches : Finset (Mark b) := by
  classical
  exact ((Finset.univ : Finset (Fin m)).biUnion fun i =>
    (Finset.range ((C.word i).length+1)).image fun n => (C.head i,(C.word i).take n)).filter C.forks

theorem mem_branches (p : Mark b) : p ∈ C.branches ↔ C.forks p := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro hf
    obtain ⟨i,hpre⟩ := hf.1
    have below : Pre p (C.leaf i) := ⟨hpre.1,(List.prefix_append _ _).trans hpre.2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨p.2.length,Finset.mem_range.mpr (Nat.lt_succ_of_le below.2.length_le),?_⟩⟩,hf⟩
    exact Prod.ext below.1.symm (List.prefix_iff_eq_take.mp below.2).symm

abbrev Branch := {p : Mark b // p ∈ C.branches}
abbrev Node := C.Branch ⊕ Fin m

def mark : C.Node → Mark b
  | .inl p => p.val
  | .inr i => C.leaf i

theorem extends_leaf (x : C.Node) : ∃ i, Pre (C.mark x) (C.leaf i) := by
  cases x with
  | inr i => exact ⟨i,rfl,List.prefix_rfl⟩
  | inl p =>
    obtain ⟨i,h⟩ := ((C.mem_branches p).mp p.property).1
    exact ⟨i,h.1,(List.prefix_append _ _).trans h.2⟩

theorem not_short_leaf (i : Fin m) (x : C.Node) : ¬ Short (C.leaf i) (C.mark x) := by
  intro h
  obtain ⟨j,t⟩ := C.extends_leaf x
  have ij := pre_trans h.1 t
  have eq := C.free i j ij.1 ij.2
  subst j
  exact (Nat.not_le_of_gt h.2) t.2.length_le

theorem mark_injective : Function.Injective C.mark := by
  intro x y e
  cases x with
  | inl p =>
    cases y with
    | inl q => exact congrArg Sum.inl (Subtype.ext e)
    | inr j =>
      exfalso
      obtain ⟨i,h⟩ := ((C.mem_branches p).mp p.property).1
      apply C.not_short_leaf j (.inr i)
      change Short (C.leaf j) (C.leaf i)
      change p.val = C.leaf j at e
      rw [← e]
      exact ⟨⟨h.1,(List.prefix_append _ _).trans h.2⟩,by
        have le := h.2.length_le
        simpa using le⟩
  | inr i =>
    cases y with
    | inl q =>
      exfalso
      obtain ⟨j,h⟩ := ((C.mem_branches q).mp q.property).1
      apply C.not_short_leaf i (.inr j)
      change Short (C.leaf i) (C.leaf j)
      change C.leaf i = q.val at e
      rw [e]
      exact ⟨⟨h.1,(List.prefix_append _ _).trans h.2⟩,by
        have le := h.2.length_le
        simpa using le⟩
    | inr j =>
      change C.leaf i = C.leaf j at e
      have e' : Pre (C.leaf i) (C.leaf j) := e ▸ ⟨rfl,List.prefix_rfl⟩
      exact congrArg Sum.inr (C.free i j e'.1 e'.2)

theorem common {x y : C.Node} (head : (C.mark x).1 = (C.mark y).1)
    (nx : ¬ Pre (C.mark x) (C.mark y)) (ny : ¬ Pre (C.mark y) (C.mark x)) :
    ∃ p : C.Branch, Short p.val (C.mark x) ∧ Short p.val (C.mark y) ∧
      ∀ z : Mark b, Pre z (C.mark x) → Pre z (C.mark y) → z.2.length ≤ p.val.2.length := by
  obtain ⟨p,e,hx,hy⟩ := separate (fun h => nx ⟨head,h⟩) (fun h => ny ⟨head.symm,h⟩)
  obtain ⟨i,hi⟩ := C.extends_leaf x
  obtain ⟨j,hj⟩ := C.extends_leaf y
  let root : Mark b := ((C.mark x).1,p)
  have fork : C.forks root := by
    cases e
    · exact ⟨⟨i,hi.1,hx.trans hi.2⟩,⟨j,head.trans hj.1,hy.trans hj.2⟩⟩
    · exact ⟨⟨j,head.trans hj.1,hy.trans hj.2⟩,⟨i,hi.1,hx.trans hi.2⟩⟩
  refine ⟨⟨root,(C.mem_branches _).2 fork⟩,
    ⟨⟨rfl,(List.prefix_append _ _).trans hx⟩,?_⟩,
    ⟨⟨head,(List.prefix_append _ _).trans hy⟩,?_⟩,?_⟩
  · have le := hx.length_le
    simpa [root] using le
  · have le := hy.length_le
    simpa [root] using le
  · intro z hzx hzy
    exact shared_le hx hy hzx.2 hzy.2

theorem branch_middle {x y : C.Node} (h : Pre (C.mark x) (C.mark y)) (ne : x ≠ y) :
    ∃ p : C.Branch, x = .inl p ∧ Short p.val (C.mark y) := by
  have lt : (C.mark x).2.length < (C.mark y).2.length := by
    by_contra! le
    exact ne (C.mark_injective (pre_eq h le))
  cases x with
  | inl p => exact ⟨p,rfl,h,lt⟩
  | inr i => exact False.elim (C.not_short_leaf i y ⟨h,lt⟩)

noncomputable def ancestors (x : C.Node) : Finset C.Branch :=
  open scoped Classical in
  Finset.univ.filter fun p => Short p.val (C.mark x)

theorem mem_anc {x : C.Node} {p : C.Branch} :
    p ∈ C.ancestors x ↔ Short p.val (C.mark x) := by
  classical
  simp [ancestors]

theorem same_ancestor {x : C.Node} {p q : C.Branch}
    (hp : p ∈ C.ancestors x) (hq : q ∈ C.ancestors x) (eq : p.val.2.length=q.val.2.length) :
    p = q := by
  apply Subtype.ext
  apply pre_eq (pre_le (C.mem_anc.mp hp).1 (C.mem_anc.mp hq).1 eq.le) eq.ge

noncomputable def parent (x : C.Node) : Option C.Branch := by
  classical
  exact if h : (C.ancestors x).Nonempty then
    some (Classical.choose (Finset.exists_max_image (C.ancestors x) (fun p => p.val.2.length) h))
  else none

theorem parent_none {x : C.Node} : C.parent x = none ↔ C.ancestors x = ∅ := by
  classical
  by_cases h : (C.ancestors x).Nonempty
  · simp [parent,h,h.ne_empty]
  · simp [parent,Finset.not_nonempty_iff_eq_empty.mp h]

theorem parent_some {x : C.Node} {p : C.Branch} :
    C.parent x = some p ↔ p ∈ C.ancestors x ∧ ∀ q ∈ C.ancestors x, q.val.2.length ≤ p.val.2.length := by
  classical
  by_cases h : (C.ancestors x).Nonempty
  · let q := Classical.choose (Finset.exists_max_image (C.ancestors x) (fun p => p.val.2.length) h)
    have hq := Classical.choose_spec (Finset.exists_max_image (C.ancestors x) (fun p => p.val.2.length) h)
    change q ∈ C.ancestors x ∧ ∀ s ∈ C.ancestors x, s.val.2.length ≤ q.val.2.length at hq
    have par : C.parent x = some q := by simp [parent,h,q]
    rw [par,Option.some.injEq]
    refine ⟨fun e => e ▸ hq,fun hp => ?_⟩
    exact C.same_ancestor hq.1 hp.1 (Nat.le_antisymm (hp.2 q hq.1) (hq.2 p hp.1))
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    simp [parent,hempty]

theorem ancestor_eq {x : C.Node} {p : C.Branch} (h : C.parent x = some p) :
    C.ancestors x = insert p (C.ancestors (.inl p)) := by
  classical
  obtain ⟨hp,maximal⟩ := C.parent_some.mp h
  have lead := C.mem_anc.mp hp
  ext q
  rw [Finset.mem_insert]
  constructor
  · intro hq
    have le := maximal q hq
    by_cases eq : q.val.2.length = p.val.2.length
    · exact Or.inl (C.same_ancestor hq hp eq)
    · exact Or.inr (C.mem_anc.mpr ⟨pre_le (C.mem_anc.mp hq).1 lead.1 le,
        Nat.lt_of_le_of_ne le eq⟩)
  · rintro (rfl | hq)
    · exact hp
    · have step := C.mem_anc.mp hq
      exact C.mem_anc.mpr ⟨pre_trans step.1 lead.1,step.2.trans lead.2⟩

noncomputable def depth (x : C.Node) : ℕ := (C.ancestors x).card

theorem depth_root {x : C.Node} (e : C.parent x = none) : C.depth x = 0 := by
  simp [depth,C.parent_none.mp e]

theorem depth_child {x : C.Node} {p : C.Branch} (e : C.parent x = some p) :
    C.depth x = C.depth (.inl p) + 1 := by
  classical
  have abs : p ∉ C.ancestors (.inl p) :=
    fun h => (Nat.lt_irrefl _) (C.mem_anc.mp h).2
  rw [depth,C.ancestor_eq e,Finset.card_insert_of_notMem abs]
  rfl

theorem depth_le (x : C.Node) : C.depth x ≤ (C.mark x).2.length := by
  classical
  unfold depth
  rw [← Finset.card_range (C.mark x).2.length]
  apply Finset.card_le_card_of_injOn (fun (p : C.Branch) => p.val.2.length)
  · exact fun _ h => Finset.mem_range.mpr (C.mem_anc.mp h).2
  · exact fun _ hp _ hq eq => C.same_ancestor hp hq eq

noncomputable def children (p : Option C.Branch) : Finset C.Node :=
  open scoped Classical in
  Finset.univ.filter fun x => C.parent x = p

theorem mem_children {x : C.Node} {p : Option C.Branch} :
    x ∈ C.children p ↔ C.parent x = p := by
  classical
  simp [children]

theorem siblings_incomparable {x y : C.Node} (samePar : C.parent x = C.parent y)
    (ne : x ≠ y) : ¬ Pre (C.mark x) (C.mark y) := by
  intro pr
  obtain ⟨p,e,pr⟩ := C.branch_middle pr ne
  have hp := C.mem_anc.mpr pr
  cases hx : C.parent x with
  | none =>
    rw [hx] at samePar
    simp [C.parent_none.mp samePar.symm] at hp
  | some q =>
    rw [hx] at samePar
    have hQ := C.parent_some.mp hx
    have mx := (C.parent_some.mp samePar.symm).2 p hp
    rw [e] at hQ
    exact (Nat.not_lt_of_ge mx) (C.mem_anc.mp hQ.1).2

theorem root_count : (C.children none).card ≤ b := by
  classical
  have bCard : (Finset.univ : Finset (Fin b)).card = b := by simp
  calc
    (C.children none).card ≤ (Finset.univ : Finset (Fin b)).card := ?_
    _ = b := bCard
  apply Finset.card_le_card_of_injOn (fun x => (C.mark x).1)
  · intro x _
    exact Finset.mem_univ _
  · intro x hx y hy e
    have ha := C.mem_children.mp hx
    have hb := C.mem_children.mp hy
    by_contra ne
    have same := ha.trans hb.symm
    obtain ⟨p,pr,_,_⟩ :=
      C.common e (C.siblings_incomparable same ne) (C.siblings_incomparable same.symm (fun e => ne e.symm))
    have hh := C.mem_anc.mpr pr
    simp [C.parent_none.mp ha] at hh

private def extend (p : Mark b) (bit : Bool) : Mark b := (p.1,p.2 ++ [bit])

noncomputable def direction (p : C.Branch) (x : C.Node) : Bool := by
  classical
  exact if h : Short p.val (C.mark x) then Classical.choose (next_bit h.1.2 h.2) else false

theorem direction_pre {p : C.Branch} {x : C.Node} (h : x ∈ C.children (some p)) :
    Pre (extend p.val (C.direction p x)) (C.mark x) := by
  classical
  have s := C.mem_anc.mp (C.parent_some.mp (C.mem_children.mp h)).1
  refine ⟨s.1.1,?_⟩
  simpa [direction,s,extend] using Classical.choose_spec (next_bit s.1.2 s.2)

theorem branch_count_le (p : C.Branch) : (C.children (some p)).card ≤ 2 := by
  classical
  have bound : (C.children (some p)).card ≤ (Finset.univ : Finset Bool).card := by
    apply Finset.card_le_card_of_injOn (C.direction p)
    · intro x _
      exact Finset.mem_univ _
    · intro x hx y hy e
      have hx' := C.direction_pre hx
      have hy' := C.direction_pre hy
      rw [← e] at hy'
      have h1 := C.mem_children.mp hx
      have h2 := C.mem_children.mp hy
      have same := h1.trans h2.symm
      by_contra ne
      obtain ⟨q,hq,_,maxLen⟩ := C.common (hx'.1.symm.trans hy'.1)
        (C.siblings_incomparable same ne) (C.siblings_incomparable same.symm (fun e => ne e.symm))
      have too := maxLen _ hx' hy'
      change (p.val.2 ++ [C.direction p x]).length ≤ q.val.2.length at too
      have max := (C.parent_some.mp h1).2 q (C.mem_anc.mpr hq)
      simp at too
      omega
  simpa using bound

theorem branch_child (p : C.Branch) (bit : Bool) :
    ∃ x ∈ C.children (some p), Pre (extend p.val bit) (C.mark x) := by
  classical
  let side := Finset.univ.filter fun x : C.Node => Pre (extend p.val bit) (C.mark x)
  have nonempty : side.Nonempty := by
    have fork := (C.mem_branches p).mp p.property
    obtain ⟨i,hi⟩ : ∃ i, Pre (extend p.val bit) (C.leaf i) := by
      cases bit
      · exact fork.1
      · exact fork.2
    exact ⟨.inr i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨x,hx,shortest⟩ := Finset.exists_min_image side (fun x => (C.mark x).2.length) nonempty
  have hpre := (Finset.mem_filter.mp hx).2
  refine ⟨x,C.mem_children.mpr (C.parent_some.mpr ⟨?_,?_⟩),hpre⟩
  · have le := hpre.2.length_le
    exact C.mem_anc.mpr ⟨⟨hpre.1,(List.prefix_append _ _).trans hpre.2⟩,by simpa [extend] using le⟩
  · intro q hq
    by_contra! le
    have pre_q := pre_le hpre (C.mem_anc.mp hq).1 (by
      change (p.val.2 ++ [bit]).length ≤ q.val.2.length
      simp
      omega)
    have hq' : Sum.inl q ∈ side := Finset.mem_filter.mpr ⟨Finset.mem_univ _,pre_q⟩
    exact (Nat.not_le_of_gt (C.mem_anc.mp hq).2) (shortest _ hq')

theorem branch_count (p : C.Branch) : (C.children (some p)).card = 2 := by
  classical
  obtain ⟨x,hx,pf⟩ := C.branch_child p false
  obtain ⟨y,hy,pt⟩ := C.branch_child p true
  have ps : ({x,y} : Finset C.Node) ⊆ C.children (some p) := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have ne : x ≠ y := by
    rintro rfl
    exact clash pf.2 pt.2
  have lb := Finset.card_le_card ps
  simp [ne] at lb
  exact Nat.le_antisymm (C.branch_count_le p) lb

theorem total_branches : Fintype.card C.Branch ≤ m := by
  classical
  have cardinal := Finset.card_eq_sum_card_fiberwise (f := C.parent)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change Fintype.card C.Node = ∑ p : Option C.Branch, (C.children p).card at cardinal
  rw [Fintype.sum_option] at cardinal
  simp only [Fintype.card_sum,Fintype.card_fin,C.branch_count,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ] at cardinal
  change Fintype.card C.Branch + m = (C.children none).card + Fintype.card C.Branch * 2 at cardinal
  omega

end Code

end PEqualNP.Outside.L_meta_61147.Trie

namespace PEqualNP.Outside.L_meta_61147

theorem forestOfCode {m b : ℕ} {a : Fin m → ℕ} (C : Trie.Code m b)
    (len : ∀ i, (C.word i).length ≤ a i) : ∃ q ≤ m, Nonempty (Forest m q b a) := by
  classical
  let q := Fintype.card C.Branch
  let lookup : C.Branch ≃ Fin q := Fintype.equivFin C.Branch
  let place : Node m q ≃ C.Node := Equiv.sumCongr lookup.symm (Equiv.refl _)
  let choice : Option C.Branch ≃ Option (Fin q) := Equiv.optionCongr lookup
  let par (x : Node m q) : Option (Fin q) := choice (C.parent (place x))
  have tag (x : Node m q) (v : Option C.Branch) :
      par x = choice v ↔ C.parent (place x) = v := choice.apply_eq_iff_eq
  have counts (v : Option C.Branch) : (Finset.univ.filter fun x => par x = choice v).card =
      (C.children v).card := by
    have eq : (Finset.univ.filter fun x => par x = choice v).map place.toEmbedding =
        C.children v := by
      ext y
      simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
        Equiv.toEmbedding_apply,C.mem_children,tag]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        refine ⟨place.symm y,?_,place.apply_symm_apply y⟩
        simpa using hy
    rw [← eq,Finset.card_map]
  refine ⟨q,C.total_branches,⟨{
    parent := par
    depth := fun x => C.depth (place x)
    atRoot := fun x h => C.depth_root ((tag x none).mp h)
    atNode := ?_
    leafDepth := fun i => (C.depth_le (.inr i)).trans (len i)
    rootCard := (counts none).trans_le C.root_count
    nodeCard := ?_ }⟩⟩
  · intro x v h
    have e : choice (some (lookup.symm v)) = some v := by
      change some (lookup (lookup.symm v)) = some v
      rw [lookup.apply_symm_apply]
    have hp := (tag x (some (lookup.symm v))).mp (h.trans e.symm)
    exact C.depth_child hp
  · intro v
    have e : choice (some (lookup.symm v)) = some v := by
      change some (lookup (lookup.symm v)) = some v
      rw [lookup.apply_symm_apply]
    have h := counts (some (lookup.symm v))
    rw [e] at h
    exact h.trans_le (C.branch_count_le _)

end PEqualNP.Outside.L_meta_61147

open PEqualNP.Outside.L_meta_61147 in
theorem PEqualNP.Outside.L_meta_61147 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m H b : Nat) (a : Fin m → Nat), 0 < b → b ≤ 3 → (∀ r, a r ≤ H) →
  let T := Fin 3 → Nat
  let deg := fun (W : Finset T) (i : Fin 3) (j : Nat) => (W.filter (fun t => t i = j)).card
  let sparse := fun (B : Finset T) => deg B 0 0 ≤ b ∧ ∀ i j, deg B i j ≤ 3
  let pack := fun (W : Finset T) => ∀ i j, deg W i j ≤ 1
  let dist := fun (U W : Finset T) => (U \ W).card + (W \ U).card
  let bound := (Finset.univ.sum (fun r => 2^(H-a r)) : Nat) ≤ b*2^H
  let loose := ∃ B U : Finset T, sparse B ∧ U ⊆ B ∧ pack U ∧
    ∀ r : Fin m, ∃ W : Finset T, W ⊆ B ∧ pack W ∧ dist U W ≤ 2*a r+1 ∧
      ∀ i j, deg W i j = deg U i j + (if j = (if i = 0 then 0 else r.val) then 1 else 0)
  (loose → bound) ∧ (bound →
    ∃ (q : Nat) (B U : Finset T) (L : Fin m → Finset T),
      q ≤ m ∧ B.card = 2*q+m ∧ sparse B ∧ (∀ t ∈ B, ∀ i, t i < m+1+q) ∧
      (∀ r, dist U (L r) ≤ 2*a r+1) ∧
      ∀ (on : Bool) (X Y : Finset (Fin m)) (W : Finset T),
        let active := fun (i : Fin 3) (j : Nat) =>
          (m+1 ≤ j ∧ j < m+1+q) ∨
          (if i = 0 then on = true ∧ j = 0 else ∃ r ∈ (if i = 1 then X else Y), r.val = j)
        (W ⊆ B ∧ ∀ i j, deg W i j = if active i j then 1 else 0) ↔
          (on = false ∧ X = ∅ ∧ Y = ∅ ∧ W = U) ∨
          (on = true ∧ ∃ r, X = {r} ∧ Y = {r} ∧ W = L r))) := by
  classical
  dsimp only
  intro m H b a positive small boundA
  constructor
  · intro loose
    have verifiedLoose : Loose b a := by
      unfold Loose Sparse Pack Adds distance degree fiber
      convert loose using 1
      all_goals congr! 40
    obtain ⟨head,word,len,free⟩ := looseStarCode verifiedLoose
    exact Kraft.necessary boundA head word len free
  · intro capacity
    obtain ⟨head,word,len,free⟩ := Kraft.sufficient boundA capacity
    obtain ⟨q,hq,⟨F⟩⟩ :=
      forestOfCode ⟨head,word,free⟩ (fun i => (len i).le)
    obtain ⟨B,U,L,size,sparse,dims,dist,masks⟩ := strictOfForest F small
    refine ⟨q,B,U,L,hq,size,?_,dims,?_,?_⟩
    · unfold Sparse degree fiber at sparse
      convert sparse using 1
      all_goals congr! 12
    · unfold distance at dist
      convert dist using 1 <;> congr! 12
    · intro on X Y W
      have valid := masks on X Y W
      unfold Valid Active degree fiber at valid
      convert valid using 1
      all_goals congr! 12
