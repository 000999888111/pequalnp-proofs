import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98169
-- Credit: backward-rise Plan/degree lower-bound framework by odinfree (L-meta-98181, PR #98064); certificate generated for table 12144141665741348864, input 2, adapted via input symmetry 3<->2.
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

def proper {n : Nat} (v : BitVec n) := v ≠ 0 ∧ v ≠ BitVec.allOnes n

def joinWord {n : Nat} (d : Bool) (a b : BitVec n) :=
  if d then a ||| b else a &&& b

inductive Plan {n : Nat} (goals : Finset (BitVec n)) : Nat → Finset (BitVec n) → Prop
  | stop : Plan goals 0 goals
  | step {k U a b d} (pa : proper a) (pb : proper b) (ab : a ≠ b)
      (fresh : joinWord d a b ∉ insert a (insert b U))
      (tail : Plan goals k (insert (joinWord d a b) U)) :
      Plan goals (k+1) (insert a (insert b U))

theorem planProper {n k} {G S : Finset (BitVec n)} (hg : ∀ v ∈ G, proper v)
    (p : Plan G k S) : ∀ v ∈ S, proper v := by
  induction p with
  | stop => exact hg
  | step ha hb ab hf tail ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun v hv => ih v (Finset.mem_insert_of_mem hv)⟩

theorem planSize {n k} {G S : Finset (BitVec n)} (p : Plan G k S) : S.card ≤ k + G.card := by
  induction p with
  | stop => simp
  | @step k U a b d pa pb ab fresh tail ih =>
    have hn : joinWord d a b ∉ U := fun h => fresh (by simp [h])
    rw [Finset.card_insert_of_notMem hn] at ih
    have := Finset.card_insert_le (a := a) (s := insert b U)
    have := Finset.card_insert_le (a := b) (s := U)
    omega

theorem getMem {n} (bank : List (BitVec n)) (j : Nat) :
    bank.getD j 0 = 0 ∨ bank.getD j 0 ∈ bank := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : bank[j]? with
  | none => simp
  | some a => exact Or.inr (List.mem_of_getElem? h)

theorem binaryInputs {n} (bank : List (BitVec n)) (g : Gate)
    (hm : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (hcsGateVal bank g)) (new : hcsGateVal bank g ∉ bank) :
    ∃ a ∈ bank, ∃ b ∈ bank, ∃ d, proper a ∧ proper b ∧ a ≠ b ∧ hcsGateVal bank g = joinWord d a b := by
  obtain ⟨op,ins⟩ := g
  obtain ⟨hop,hlen⟩ := hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  cases ins with
  | nil =>
    rcases hop with rfl | rfl <;> simp [proper,hcsGateVal] at hp
  | cons i rest =>
    cases rest with
    | nil =>
      rcases hop with rfl | rfl <;> simp [hcsGateVal] at hp new <;>
        rcases getMem bank i with h | h <;> simp_all [proper]
    | cons j rest =>
      cases rest with
      | cons h t => simp at hlen
      | nil =>
        let a := bank.getD i 0
        let b := bank.getD j 0
        have classify (d : Bool) (eq : hcsGateVal bank ⟨op,[i,j]⟩ = joinWord d a b) :
            ∃ a ∈ bank, ∃ b ∈ bank, ∃ d, proper a ∧ proper b ∧ a ≠ b ∧ hcsGateVal bank ⟨op,[i,j]⟩ = joinWord d a b := by
          rw [eq] at new hp
          have ha : a = 0 ∨ a ∈ bank := getMem bank i
          have hb : b = 0 ∨ b ∈ bank := getMem bank j
          have pa : proper a := by
            constructor <;> intro h <;> cases d <;> rcases hb with hb | hb <;> simp_all [proper,joinWord]
          have pb : proper b := by
            constructor <;> intro h <;> cases d <;> rcases ha with ha | ha <;> simp_all [proper,joinWord]
          have am := ha.resolve_left pa.1
          have bm := hb.resolve_left pb.1
          exact ⟨a,am,b,bm,d,pa,pb,by intro h; cases d <;> simp_all [joinWord],eq⟩
        rcases hop with rfl | rfl
        · apply classify false; simp [a,b,hcsGateVal,joinWord]
        · apply classify true; simp [a,b,hcsGateVal,joinWord]

theorem extract {n} (G : Finset (BitVec n)) (good : ∀ v ∈ G, proper v)
    (bank : List (BitVec n)) (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (goals : ∀ v ∈ G, v ∈ gs.foldl hcsStep bank) :
    ∃ k S, k ≤ gs.length ∧ Plan G k S ∧ ∀ v ∈ S, v ∈ bank := by
  induction gs generalizing bank with
  | nil => exact ⟨0,G,by simp,.stop,goals⟩
  | cons g gs ih =>
    let z := hcsGateVal bank g
    obtain ⟨k,S,hk,tail,hs⟩ := ih (hcsStep bank g) (fun t h => legal t (List.mem_cons_of_mem _ h)) goals
    have members (v) (h : v ∈ S) : v ∈ bank ∨ v = z := by simpa [hcsStep,z] using hs v h
    by_cases needed : z ∈ S
    swap
    · exact ⟨k,S,by simp; omega,tail,fun v h => (members v h).resolve_right (fun eq => needed (eq ▸ h))⟩
    by_cases old : z ∈ bank
    · exact ⟨k,S,by simp; omega,tail,fun v h => (members v h).elim id (fun eq => eq ▸ old)⟩
    obtain ⟨a,ha,b,hb,d,pa,pb,ab,eq⟩ := binaryInputs bank g (legal g List.mem_cons_self)
      (planProper good tail z needed) old
    let U := S.erase z
    have sub (v) (h : v ∈ U) : v ∈ bank :=
      (members _ (Finset.mem_erase.mp h).2).resolve_right (Finset.mem_erase.mp h).1
    have undo : insert (joinWord d a b) U = S := by rw [← eq]; exact Finset.insert_erase needed
    have bank' : ∀ v ∈ insert a (insert b U), v ∈ bank := by simpa using ⟨ha,hb,sub⟩
    exact ⟨k+1,_,by simp; omega,Plan.step pa pb ab (fun h => old (by rw [show z = joinWord d a b from eq]; exact bank' _ h)) (undo ▸ tail),bank'⟩

def rise {n : Nat} (w : BitVec n) (i j : Nat) := w.getLsbD i = false ∧ w.getLsbD j = true

theorem riseJoin {n i j} {a b : BitVec n} {d} (h : rise (joinWord d a b) i j) :
    rise a i j ∨ rise b i j := by
  cases d <;> simp only [rise,joinWord,Bool.false_eq_true,ite_false,ite_true,BitVec.getLsbD_or,BitVec.getLsbD_and] at h ⊢ <;> grind

theorem backwardRise {n k i j} {G S : Finset (BitVec n)} (p : Plan G k S)
    (hit : ∃ w ∈ G, rise w i j) : ∃ w ∈ S, rise w i j := by
  induction p with
  | stop => exact hit
  | @step k U a b d pa pb ab fresh tail ih =>
    obtain ⟨w,hw,h⟩ := ih
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases riseJoin h with ha | hb
      · exact ⟨a,by simp,ha⟩
      · exact ⟨b,by simp,hb⟩
    · exact ⟨w,by simp [hw],h⟩

def uniqueAt {n} (S : Finset (BitVec n)) (x w : BitVec n) : Prop :=
  ∃ i j, rise w i j ∧ ∀ z ∈ S, rise z i j → z = x

def tripleAt {n} (G S : Finset (BitVec n)) (x y : BitVec n) : Prop :=
  ∃ i j l, (∃ w ∈ G, rise w i j) ∧ (∃ w ∈ G, rise w j l) ∧
    ∀ z ∈ S, rise z i j ∨ rise z j l → z = x ∨ z = y

theorem degree {n : Nat} {g h : BitVec n} (different : g ≠ h)
    {k : Nat} {S F : Finset (BitVec n)} (p : Plan {g,h} k S)
    (single : ∀ x ∈ F, ∀ w ∈ ({g,h} : Finset _), uniqueAt S x w)
    (pairs : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → tripleAt {g,h} S x y) :
    F.card + S.card ≤ k + 2 := by
  induction p generalizing F with
  | stop =>
    have empty : F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,_,hg,one⟩ := single x hx g (by simp)
      obtain ⟨_,_,hh,two⟩ := single x hx h (by simp)
      exact different ((one g (by simp) hg).trans (two h (by simp) hh).symm)
    simp [empty,different]
  | @step k U a b d pa pb ab fresh tail ih =>
    classical
    let P : Finset (BitVec n) := {a,b}
    let kept := P ∩ U
    let E := F \ kept
    let z := joinWord d a b
    let tag (x : BitVec n) := if x ∈ P then z else x
    have fsub {x} (hx : x ∈ E) : x ∈ F := (Finset.mem_sdiff.mp hx).1
    have pass {w i j} (hw : w ∈ insert z U) (up : rise w i j) :
        ∃ v ∈ insert a (insert b U), rise v i j ∧ ∀ x ∈ E, v = x → w = tag x := by
      rcases Finset.mem_insert.mp hw with rfl | hu
      · rcases riseJoin up with ha | hb
        · exact ⟨a,by simp,ha,fun x _ eq => by subst x; simp [tag,P]⟩
        · exact ⟨b,by simp,hb,fun x _ eq => by subst x; simp [tag,P]⟩
      · refine ⟨w,by simp [hu],up,?_⟩
        intro x hx eq
        subst x
        have hP : w ∉ P := fun hp => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨hp,hu⟩)
        simp [tag,hP]
    have one {x goal} (hx : x ∈ E) (req : uniqueAt (insert a (insert b U)) x goal) :
        uniqueAt (insert z U) (tag x) goal := by
      obtain ⟨i,j,hg,only⟩ := req
      refine ⟨i,j,hg,?_⟩
      intro w hw hup
      obtain ⟨v,hv,up,route⟩ := pass hw hup
      exact route x hx (only v hv up)
    have two {x y} (hx : x ∈ E) (hy : y ∈ E) (ne : x ≠ y) :
        tripleAt {g,h} (insert z U) (tag x) (tag y) := by
      obtain ⟨i,j,l,first,last,both⟩ := pairs x (fsub hx) y (fsub hy) ne
      refine ⟨i,j,l,first,last,?_⟩
      intro w hw hup
      rcases hup with f | s
      · obtain ⟨v,hv,up,route⟩ := pass hw f
        exact (both v hv (Or.inl up)).imp (route x hx) (route y hy)
      · obtain ⟨v,hv,up,route⟩ := pass hw s
        exact (both v hv (Or.inr up)).imp (route x hx) (route y hy)
    have inj : Set.InjOn tag E := by
      intro x hx y hy eq
      by_contra ne
      obtain ⟨i,j,l,first,last,both⟩ := two hx hy ne
      obtain ⟨v,hv,up⟩ := backwardRise tail first
      obtain ⟨w,hw,dn⟩ := backwardRise tail last
      have ev := both v hv (Or.inl up)
      have ew := both w hw (Or.inr dn)
      have vw : v = w := by grind
      subst w
      exact Bool.noConfusion (up.2.symm.trans dn.1)
    have next := ih (F := E.image tag) (by
      intro v hv w hw
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact one hx (single x (fsub hx) w hw)) (by
      intro v hv w hw ne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
      exact two hx hy (fun e => ne (congrArg tag e)))
    have cardTag : (E.image tag).card = E.card := Finset.card_image_of_injOn inj
    have hzu : z ∉ U := fun hz => fresh (by simp [z] at hz; simp [hz])
    rw [cardTag,Finset.card_insert_of_notMem hzu] at next
    have split := Finset.card_sdiff_add_card_inter F kept
    have small : (F ∩ kept).card ≤ kept.card := Finset.card_le_card Finset.inter_subset_right
    have both := Finset.card_union_add_card_inter P U
    have pc : P.card = 2 := by simp [P,ab]
    have eq : P ∪ U = insert a (insert b U) := by ext; simp [P,or_assoc]
    change E.card + (F ∩ kept).card = F.card at split
    change (P ∪ U).card + kept.card = P.card + U.card at both
    rw [eq,pc] at both
    omega
def kept {n} (a b : BitVec n) (ka kb : Bool) (xs : List (BitVec n)) :=
  xs.filter fun x => (ka || x != a) && (kb || x != b)

theorem keptSet {n} {a b : BitVec n} {U : Finset (BitVec n)} {xs : List (BitVec n)}
    (eq : xs.toFinset = insert a (insert b U)) (ab : a ≠ b) :
    (kept a b (decide (a ∈ U)) (decide (b ∈ U)) xs).toFinset = U := by
  ext x
  simp only [kept,List.mem_toFinset,List.mem_filter,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,bne_iff_ne]
  have hx : x ∈ xs ↔ x = a ∨ x = b ∨ x ∈ U := by rw [← List.mem_toFinset,eq]; simp
  grind

def branchChoices {n} (xs : List (BitVec n)) (visit : BitVec n → BitVec n → Bool → Bool → Bool → List (BitVec n) → Bool) :=
  xs.any fun a => xs.any fun b => a.toNat < b.toNat &&
    [false,true].any fun d =>
      let z := joinWord d a b
      !(xs.contains z) && (z != 0 && z != BitVec.allOnes n) &&
      [false,true].any fun ka => [false,true].any fun kb =>
        visit a b d ka kb (z :: kept a b ka kb xs)

theorem joinComm {n} (d : Bool) (a b : BitVec n) : joinWord d a b = joinWord d b a := by
  cases d <;> simp [joinWord,BitVec.and_comm,BitVec.or_comm]

theorem stepBranches {n k} {G : Finset (BitVec n)} {xs : List (BitVec n)}
    (p : Plan G (k+1) xs.toFinset) (good : ∀ w ∈ G, proper w) (nd : xs.Nodup)
    (visit : BitVec n → BitVec n → Bool → Bool → Bool → List (BitVec n) → Bool)
    (ih : ∀ a b d ka kb ys, ys.Nodup → Plan G k ys.toFinset → visit a b d ka kb ys = true) :
    branchChoices xs visit = true := by
  generalize heq : xs.toFinset = S at p
  cases p with
  | @step _ U a b d pa pb ab fresh tail =>
    have advance (a b : BitVec n) (ab : a.toNat < b.toNat) (eq : xs.toFinset = insert a (insert b U))
        (fresh : joinWord d a b ∉ insert a (insert b U))
        (tail : Plan G k (insert (joinWord d a b) U)) : branchChoices xs visit = true := by
      let z := joinWord d a b
      have hp := planProper good tail z (Finset.mem_insert_self ..)
      have xa : a ∈ xs := by rw [← List.mem_toFinset,eq]; simp
      have xb : b ∈ xs := by rw [← List.mem_toFinset,eq]; simp
      have hz : z ∉ xs := by simpa only [← List.mem_toFinset,eq] using fresh
      simp only [branchChoices,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        Bool.not_eq_true',bne_iff_ne]
      have hzf : xs.contains (joinWord d a b) = false := by simpa [z] using hz
      have ne : a ≠ b := fun e => (ne_of_lt ab) (congrArg BitVec.toNat e)
      refine ⟨a,xa,b,xb,ab,d,by cases d <;> simp,⟨hzf,hp⟩,decide (a ∈ U),by cases h : decide (a ∈ U) <;> simp,
        decide (b ∈ U),by cases h : decide (b ∈ U) <;> simp,?_⟩
      apply ih
      · apply List.nodup_cons.mpr
        exact ⟨fun h => hz (List.mem_filter.mp h).1,nd.filter _⟩
      · simpa only [List.toFinset_cons,keptSet eq ne] using tail
    have abn : a.toNat ≠ b.toNat := fun e => ab (BitVec.eq_of_toNat_eq e)
    rcases lt_or_gt_of_ne abn with h | h
    · exact advance a b h heq fresh tail
    · apply advance b a h
      · simpa [Finset.insert_comm] using heq
      · simpa only [joinComm d b a,Finset.insert_comm b a] using fresh
      · rwa [joinComm d b a]

theorem stopWords {n} {g h : BitVec n} {xs : List (BitVec n)} (p : Plan {g,h} 0 xs.toFinset) :
    (xs.contains g && xs.contains h) = true := by
  generalize eq : xs.toFinset = S at p
  cases p
  simp only [Bool.and_eq_true,List.contains_iff_mem,← List.mem_toFinset,eq]; simp

def field (w offset width : Nat) := (w >>> offset) % (2^width)

def riseB {n} (w : BitVec n) (i j : Nat) := !w.getLsbD i && w.getLsbD j

theorem riseSpec {n} {w : BitVec n} {i j} : riseB w i j = true ↔ rise w i j := by
  simp [riseB,rise]

def singleOK {n} (xs : List (BitVec n)) (x g : BitVec n) (code : Nat) :=
  let i := field code 0 6
  let j := field code 6 6
  riseB g i j && xs.all (fun w => !(riseB w i j) || w == x)

theorem singleSound {n xs x g c} (ok : @singleOK n xs x g c = true) :
    uniqueAt xs.toFinset x g := by
  simp only [singleOK,Bool.and_eq_true,riseSpec,List.all_eq_true] at ok
  refine ⟨_,_,ok.1,?_⟩
  intro w hw up
  have test := ok.2 w (List.mem_toFinset.mp hw)
  simpa [riseSpec.mpr up] using test

def tripleOK {n} (xs : List (BitVec n)) (x y g h : BitVec n) (code : Nat) :=
  let i := field code 0 6
  let j := field code 6 6
  let l := field code 12 6
  (riseB g i j || riseB h i j) && (riseB g j l || riseB h j l) &&
    xs.all (fun w => !(riseB w i j || riseB w j l) || (w == x || w == y))

theorem tripleSound {n xs x y g h c} (ok : @tripleOK n xs x y g h c = true) :
    tripleAt {g,h} xs.toFinset x y := by
  simp only [tripleOK,Bool.and_eq_true,Bool.or_eq_true,riseSpec,List.all_eq_true] at ok
  refine ⟨field c 0 6,field c 6 6,field c 12 6,?_,?_,?_⟩
  · exact ok.1.1.elim (fun h => ⟨g,by simp,h⟩) (fun e => ⟨h,by simp,e⟩)
  · exact ok.1.2.elim (fun h => ⟨g,by simp,h⟩) (fun e => ⟨h,by simp,e⟩)
  · intro w hw up
    have H := ok.2 w (List.mem_toFinset.mp hw)
    rcases up with up | up <;> simpa [riseSpec.mpr up] using H

def pairIndex (i j : Nat) := (max i j) * ((max i j)-1) / 2 + min i j

def rejected {n} (g h : BitVec n) (fuel : Nat) (xs : List (BitVec n)) (c : Nat) :=
  if xs.length > fuel + 2 then true
  else if c % 4 == 1 then
    let i := field c 2 6
    let j := field c 8 6
    (riseB g i j || riseB h i j) && xs.all (fun w => !(riseB w i j))
  else if c % 4 == 2 then
    let fs := xs.filter (fun w => c.testBit (2 + xs.idxOf w))
    (fs.length + xs.length > fuel+2) &&
      (fs.all fun w =>
        let i := fs.idxOf w
        singleOK xs w g (c >>> (18 + i*24)) && singleOK xs w h (c >>> (30+i*24))) &&
      (fs.all fun x => fs.all fun y =>
        x == y || tripleOK xs x y g h (c >>> (18+24*fs.length+18*pairIndex (fs.idxOf x) (fs.idxOf y))))
  else false

theorem rejectSound {n} {g h : BitVec n} {xs : List (BitVec n)} {k cap c : Nat}
    (ne : g ≠ h) (nd : xs.Nodup) (hk : k ≤ cap) (p : Plan {g,h} k xs.toFinset) :
    rejected g h cap xs c = false := by
  have size := planSize p
  have gc : ({g,h} : Finset _).card ≤ 2 := Finset.card_le_two
  rw [List.toFinset_card_of_nodup nd] at size
  unfold rejected
  split
  · omega
  split
  · apply Bool.eq_false_iff.mpr
    intro check
    simp only [Bool.and_eq_true,Bool.or_eq_true,riseSpec,List.all_eq_true,Bool.not_eq_true'] at check
    obtain ⟨hit,absent⟩ := check
    have reach := backwardRise p (hit.elim (fun hg => ⟨g,by simp,hg⟩) (fun hh => ⟨h,by simp,hh⟩))
    obtain ⟨w,hw,up⟩ := reach
    simpa [absent w (List.mem_toFinset.mp hw)] using riseSpec.mpr up
  split
  · apply Bool.eq_false_iff.mpr
    intro check
    let fs := xs.filter fun w => c.testBit (2 + xs.idxOf w)
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at check
    obtain ⟨⟨excess,each⟩,two⟩ := check
    have proof := degree (F := fs.toFinset) ne p (by
      intro x hx w hw
      have checks := each x (List.mem_toFinset.mp hx)
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact singleSound checks.1
      · obtain rfl := Finset.mem_singleton.mp hw
        exact singleSound checks.2) (by
      intro x hx y hy hxy
      exact tripleSound ((two x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)).resolve_left hxy))
    rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup (nd.filter _)] at proof
    change fs.length + xs.length > cap+2 at excess
    change fs.length + xs.length ≤ k+2 at proof
    omega
  · rfl

def Excluded {n} (g h : BitVec n) (fuel : Nat) (xs : List (BitVec n)) :=
  ∀ k, k ≤ fuel → Plan {g,h} k xs.toFinset → False

def branchKey {n} (xs : List (BitVec n)) (a b : BitVec n) (d ka kb : Bool) :=
  (((xs.idxOf a * xs.length + xs.idxOf b)*2 + d.toNat)*2 + ka.toNat)*2 + kb.toNat

def scan {n} (g h : BitVec n) (cap : Nat) (xs : List (BitVec n)) (data : Array Nat)
    (known : List (List (BitVec n))) :=
  branchChoices xs (fun a b d ka kb ys =>
    !(rejected g h cap ys (data[branchKey xs a b d ka kb]?.getD 0)) && !(known.contains ys))

theorem nodeExcluded {n} {g h : BitVec n} {cap : Nat} {xs : List (BitVec n)} {data known}
    (ne : g ≠ h) (good : ∀ v ∈ ({g,h} : Finset _), proper v) (nd : xs.Nodup)
    (stop : (xs.contains g && xs.contains h) = false)
    (next : ∀ ys ∈ known, Excluded g h cap ys)
    (checked : scan g h cap xs data known = false) : Excluded g h (cap+1) xs := by
  intro k hk run
  cases k with
  | zero => have := stopWords run; simp_all
  | succ k =>
    have search := stepBranches run good nd
      (fun a b d ka kb ys => !(rejected g h cap ys (data[branchKey xs a b d ka kb]?.getD 0)) && !(known.contains ys))
      (by
        intro a b d ka kb ys hnd hp
        have no := rejectSound (c := (data[branchKey xs a b d ka kb]?.getD 0)) ne hnd (by omega : k ≤ cap) hp
        have absent : ys ∉ known := fun mem => next _ mem k (by omega) hp
        simp [no,absent])
    change scan g h cap xs data known = true at search
    simp_all


def goal : BitVec 64 := 0xa888a880a888a000
def restricted : BitVec 64 := 0x8888880088880000
def raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem different : goal ≠ restricted := by decide
theorem properGoals : ∀ v ∈ ({goal,restricted} : Finset _), proper v := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro v (rfl|rfl) <;> unfold proper <;> decide

def bank0 : List (BitVec 64) := [0xffffff00ffffff00, 0xa0a0a0a0a0a0a0a0, 0x8888888888888888, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x13413400012,0x271d,0,0x2b2d,0x13413400012,0x2b2d,0,0x278d,0x278d,0x13413400012,0,0xd21,0xd21,0x13413400012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8eb8c000a,0,0xd21,0xd21,0xd55,0,0xd21,0xd21,0x132d,0,0x133d,0xd61,0x133d,0,0xd21,0xd21,0x2b2d,0,0x271d,0x278d,0x271d,0,0x2795,0x2795,0x132d32c0042,0,0x1341,0x1341,0x13413400012,0,0xd21,0x1341,0xd21,0,0xd2d,0x1355,0xd2d,0,0,0,0,0,0,0,0,0,0x1341,0x1341,0xd55,0,0x1361,0x1361,0x2b8cd1c000a,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0,0,0,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c000e,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded0 : Excluded goal restricted 5 bank0 := by
  apply nodeExcluded (data := codes0) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank1 : List (BitVec 64) := [0x8888888888880000, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes1 : Array Nat := #[0,0,0,0,0,0,0,0,0xd21,0x2b21,0xd21,0x2b22b20000a,0x2715,0x2715,0x278d,0x2b36714000a,0xd15,0x2715,0xd15,0x1342714000a,0x2b21,0x2b21,0x2b8d,0x2b22b20000a,0x2715,0x2715,0x4e716b2271538d38c000e,0x2b22714000a,0x1341,0x1341,0x138d,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0x2b22714000a,0xd15,0xd21,0xd15,0x2b22714000a,0xd21,0xd21,0x138d,0x2b22714000a,0xd61,0xd61,0x139d,0x2b22714000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x2b22714000a,0xd55,0xd55,0x4e71532271538d38c000e,0x2b22714000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded1 : Excluded goal restricted 4 bank1 := by
  apply nodeExcluded (data := codes1) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank2 : List (BitVec 64) := [0xffffffffffff0000, 0xa0a0a0a0a0a0a0a0, 0x8888888888888888, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd21,0xd21,0x2b2d,0x2b2eb2c000a,0x271d,0xd61,0x271d,0x2b3e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0x2b2e71c000a,0xd15,0xd21,0xd15,0x2b2e71c000a,0xd21,0xd21,0x138d,0x2b2e71c000a,0xd61,0xd61,0x139d,0x2b2e71c000a,0,0x4dd56b8cd153413400026,0xacf1eb8cd16b2e71c0026,0x2b8cd140042,0x271d,0x1341,0x271d,0x2b2e71c000a,0xd21,0x1341,0xd21,0x2b2e71c000a,0xd2d,0x1355,0xd2d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0xd15,0x1341,0xd15,0x2b2e71c000a,0xd1d,0x1361,0xd1d,0x2b2e71c000a,0x2755,0x2755,0x4e71eb2e71d38d38c000e,0x2b2e71c000a,0x1341,0x1341,0x138d,0x2b2e71c000a,0xd15,0xd15,0x271d,0x13413400022,0x2b2d,0xd55,0x2b2d,0x2b2eb2c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x2b2e71c000a,0xd55,0xd55,0x4e71d32e71d38d38c000e,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded2 : Excluded goal restricted 5 bank2 := by
  apply nodeExcluded (data := codes2) (known := [bank1]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded1
  · decide +kernel

def bank3 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a0, 0x8888888888888888, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0xae796b8eb8d3413400032,0xd15,0xd21,0xd15,0x4dd56b9cd153413400032,0x130d,0xd21,0x130d,0x4dd56b8cd153413400032,0x131d,0xd61,0x131d,0x4dd56b8cd153413400032,0xd21,0xd21,0x2b2d,0x4dd56b8cd153413400032,0x271d,0x278d,0x271d,0x4dd56b8cd153413400032,0xd21,0x1341,0xd21,0x4dd56b8cd153413400032,0xd2d,0x1355,0xd2d,0x4dd56b8cd153553540032,0,0,0,0,0,0,0,0,0xd15,0x1341,0xd15,0x4e79530d30d3413400052,0xd1d,0x1361,0xd1d,0x4cf1d30d30eb8cd1c0062,0x2795,0x2795,0xae79533c74e796b8cd16ba279530d30c0036,0xae796b8cd16ba27940032,0x130d,0x1341,0x130d,0x4dd56b8cd153413400032,0x1341,0x1341,0x4cf1d39c7acf1d30d30eb8cd16b2e71c0066,0x4dd56b8cd153413400032,0x271d,0x2795,0x271d,0xae796b8cd16ba27940032,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0xd15,0x130d,0xae796b8cd153413400032,0x132d,0xd55,0x132d,0,0xd15,0xd15,0x271d,0x4e79530d30d3413400052,0x2b2d,0x2b8d,0x2b2d,0x4ddd6b8eb8d3413400032,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0x130d,0x271d,0x4dd56b8cd153413400032,0x138d,0x138d,0,0x4dd56b8cd153413400032,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded3 : Excluded goal restricted 6 bank3 := by
  apply nodeExcluded (data := codes3) (known := [bank0, bank2]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded0
    · exact excluded2
  · decide +kernel

def bank4 : List (BitVec 64) := [0xffffaa00ffffaa00, 0xaa00aa00aa00aa00, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x13413400012,0x271d,0,0x2b2d,0x2b8cd50000a,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x2b8eb8c000a,0x278d,0,0xd25,0xd51,0xd25,0,0x132d,0xd51,0x132d,0,0,0,0,0,0x271d,0xd51,0x271d,0,0x2b2d,0xdd1,0x2b2d,0,0x2791,0x2791,0x132d32c0042,0,0x1341,0x1341,0x2b8cd1c000a,0,0x1341,0x1341,0xd51,0,0x1365,0x1365,0x2b8cd1c000a,0,0,0,0,0,0,0,0,0,0xd25,0x1341,0xd25,0,0xd2d,0x1351,0xd2d,0,0x2791,0x2791,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2791,0x271d,0,0x278d,0x278d,0x2b8cd50000a,0,0xd25,0xd25,0x2b9cd10000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c000e,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded4 : Excluded goal restricted 5 bank4 := by
  apply nodeExcluded (data := codes4) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank5 : List (BitVec 64) := [0x8888888888880000, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes5 : Array Nat := #[0,0,0,0,0,0,0,0,0xd11,0x2711,0xd11,0x1342710000a,0x2b25,0x2b25,0x2b8d,0x2b26b24000a,0xd25,0x2b25,0xd25,0x2b26b24000a,0x2711,0x2711,0x278d,0x2b36710000a,0x2711,0x2711,0x4e712b2671138d38c000e,0x2b26710000a,0x1341,0x1341,0x138d,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x2b8d,0x278d,0x2b26710000a,0xd11,0xd11,0xd25,0x2b26710000a,0xd11,0xd11,0x138d,0x2b26710000a,0xd51,0xd51,0x4e71132671138d38c000e,0x2b26710000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x138d,0x2b26710000a,0xd65,0xd65,0x139d,0x2b26710000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded5 : Excluded goal restricted 4 bank5 := by
  apply nodeExcluded (data := codes5) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank6 : List (BitVec 64) := [0xffffffffffff0000, 0xaa00aa00aa00aa00, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd11,0xd11,0x271d,0x13413400022,0x2b2d,0xd51,0x2b2d,0x2b2eb2c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x2b8d,0x278d,0x2b2e71c000a,0xd11,0xd11,0xd25,0x2b2e71c000a,0xd11,0xd11,0x138d,0x2b2e71c000a,0xd51,0xd51,0x4e71d32e71d38d38c000e,0x2b2e71c000a,0,0x4dd52b8cd113413400016,0xacf1eb8cd12b2e71c000e,0x2b8cd100012,0x271d,0x1341,0x271d,0x2b2e71c000a,0xd11,0x1341,0xd11,0x2b2e71c000a,0xd1d,0x1365,0xd1d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0xd25,0x1341,0xd25,0x2b2e71c000a,0xd2d,0x1351,0xd2d,0x2b2e71c000a,0x2751,0x2751,0x4e71eb2e71d38d38c000e,0x2b2e71c000a,0x1341,0x1341,0x138d,0x2b2e71c000a,0xd25,0xd25,0x2b2d,0x2b2eb2c000a,0x271d,0xd65,0x271d,0x2b3e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x138d,0x2b2e71c000a,0xd65,0xd65,0x139d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded6 : Excluded goal restricted 5 bank6 := by
  apply nodeExcluded (data := codes6) (known := [bank5]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded5
  · decide +kernel

def bank7 : List (BitVec 64) := [0xaa00aa00aa00aa00, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes7 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x2b8d,0x278d,0xae791341342b8eb8c001a,0xd11,0xd11,0xd25,0x4dd51341342b9cd10001a,0x130d,0xd11,0x130d,0xae791341342b8cd10001a,0x132d,0xd51,0x132d,0,0xd11,0xd11,0x271d,0x4e79130d30d3413400052,0x2b2d,0x2b8d,0x2b2d,0x4ddd1341342b8eb8c001a,0xd11,0x1341,0xd11,0x4e79130d30d3413400052,0xd1d,0x1365,0xd1d,0x4cf1d30d30eb8cd1c004a,0,0,0,0,0,0,0,0,0xd25,0x1341,0xd25,0x4dd51341342b8cd10001a,0xd2d,0x1351,0xd2d,0x4dd51351352b8cd10001a,0x2791,0x2791,0xae79139e44cf1eba6792b8cd1130d30c001e,0xae792ba6792b8cd10001a,0x130d,0x1341,0x130d,0x4dd51341342b8cd10001a,0x1341,0x1341,0x4cf1d39c7acf1d30d30eb8cd12b2e71c004e,0x4dd51341342b8cd10001a,0x271d,0x2791,0x271d,0xae792ba6792b8cd10001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0xd25,0x130d,0x4dd51341342b8cd10001a,0x131d,0xd65,0x131d,0x4dd51341342b8cd10001a,0xd25,0xd25,0x2b2d,0x4dd51341342b8cd10001a,0x271d,0x278d,0x271d,0x4dd51341342b8cd10001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0x130d,0x271d,0x4dd51341342b8cd10001a,0x138d,0x138d,0,0x4dd51341342b8cd10001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded7 : Excluded goal restricted 6 bank7 := by
  apply nodeExcluded (data := codes7) (known := [bank4, bank6]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded4
    · exact excluded6
  · decide +kernel

def bank8 : List (BitVec 64) := [0xffffff00ffffff00, 0xaa00aa00aa00aa00, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x13413400012,0x271d,0,0x2b2d,0x2b8cd30000a,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x2b8eb8c000a,0x278d,0,0xd25,0xd31,0xd25,0,0x132d,0xd31,0x132d,0,0x132d,0xd51,0x132d,0,0x271d,0xd31,0x271d,0,0x2b2d,0xdb1,0x2b2d,0,0x2791,0x2791,0x132d32c0042,0,0x1341,0x1341,0x2b8cd1c000a,0,0xd31,0x1341,0xd31,0,0x1365,0x1365,0x2b8cd1c000a,0,0,0,0,0,0,0,0,0,0xd25,0x1341,0xd25,0,0xd2d,0x1351,0xd2d,0,0x2791,0x2791,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2791,0x271d,0,0x278d,0x278d,0x2b8cd30000a,0,0xd25,0xd25,0x2b9cd10000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c000e,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded8 : Excluded goal restricted 5 bank8 := by
  apply nodeExcluded (data := codes8) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank9 : List (BitVec 64) := [0xaa00aa00aa00aa00, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes9 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0xae792b8eb8d341340002a,0x278d,0x13413400012,0xd25,0xd31,0xd25,0x13413400012,0,0,0,0,0,0,0,0,0x130d,0xd31,0x130d,0x13413400012,0x132d,0xd71,0x132d,0x13413400012,0x271d,0xd31,0x271d,0x13413400012,0x2b2d,0xdb1,0x2b2d,0x13413400012,0xd31,0x1341,0xd31,0x13413400012,0x1365,0x1365,0x4cf1d30d30eb8cd1c0062,0x13653640012,0,0,0,0,0,0,0,0,0xd25,0x1341,0xd25,0x13413400012,0xd2d,0x1351,0xd2d,0x13513500012,0x1341,0x1341,0x4e79130d30d3413400052,0x13413400012,0x1361,0x1361,0x4dd71361362b8cd1c001a,0x13613600012,0x2791,0x2791,0x4e792ba679130d30c0016,0x2ba67900012,0x130d,0x1341,0x130d,0x13413400012,0x1341,0x1341,0x4e71d30d30eb2e71c0086,0x13413400012,0x271d,0x2791,0x271d,0x2ba67900012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x4dd71341342b8cd30001a,0x13413400012,0xd25,0xd25,0x4dd51341342b9cd10001a,0x13413400012,0x130d,0xd25,0x130d,0x13413400012,0x131d,0xd65,0x131d,0x13413400012,0xd25,0xd25,0x2b2d,0x13413400012,0x271d,0x278d,0x271d,0x13413400012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0x4dd71341342b8cd10001a,0x130d,0x13413400012,0x132d,0,0x132d,0x13413400012,0x271d,0x4e79130d30d3413400052,0x271d,0x13413400012,0x2b2d,0x4dd71341342b8cd30001a,0x2b2d,0x13413400012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0x130d,0x271d,0x13413400012,0x138d,0x138d,0x4e71d38d38eb2e71c0086,0x13413400012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded9 : Excluded goal restricted 6 bank9 := by
  apply nodeExcluded (data := codes9) (known := [bank8]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded8
  · decide +kernel

def bank10 : List (BitVec 64) := [0xaaaaaa00aaaaaa00, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes10 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x1341340000a,0x278d,0,0xd25,0xd31,0xd25,0,0x4dd51341342b8cd10000e,0x1341340000a,0x13453440012,0,0xd31,0xd31,0xd55,0,0xd31,0xd31,0x132d32c0006,0,0x132d,0xd71,0x132d,0,0x271d,0xd31,0x271d,0,0x2b2d,0xdb1,0x2b2d,0,0xd31,0x2791,0xd31,0,0x1345,0x1345,0x1345344000a,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0,0xd2d,0x1355,0xd2d,0,0x1345,0x1345,0xd55,0,0x1365,0x1365,0x2b8cd1c000a,0,0x2791,0x2791,0x132d32c0006,0,0x132d,0x1345,0x132d,0,0x1345,0x1345,0x2b2e71c0006,0,0x271d,0x2791,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8cd30000a,0,0xd25,0xd25,0xd55,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0x132d,0xd55,0x132d,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38cd3132e71c000e,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded10 : Excluded goal restricted 5 bank10 := by
  apply nodeExcluded (data := codes10) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank11 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a0, 0xffffff00ffffff00, 0x8888888888888888, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes11 : Array Nat := #[0,0,0,0,0,0,0,0,0x278d,0x278d,0x13413400012,0,0xd21,0xd21,0x13413400012,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8eb8c0012,0,0xd21,0xd21,0xd55,0,0xd21,0xd21,0x132d,0,0x133d,0xd61,0x133d,0,0xd21,0xd21,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x13413400012,0x271d,0,0x2b2d,0x13413400012,0x2b2d,0,0xd21,0x1341,0xd21,0,0xd2d,0x1355,0xd2d,0,0x2795,0x2795,0x132d32c0042,0,0x1341,0x1341,0x13413400012,0,0,0,0,0,0,0,0,0,0x1341,0x1341,0xd55,0,0x1361,0x1361,0x2b8cd1c0012,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0,0,0,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c0016,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded11 : Excluded goal restricted 5 bank11 := by
  apply nodeExcluded (data := codes11) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank12 : List (BitVec 64) := [0xaa00aa00aa00aa00, 0xffffff00ffffff00, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes12 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x2b8eb8c000a,0x278d,0,0xd25,0xd31,0xd25,0,0x132d,0xd31,0x132d,0,0x132d,0xd51,0x132d,0,0x271d,0xd31,0x271d,0,0x2b2d,0xdb1,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x13413400012,0x271d,0,0x2b2d,0x2b8cd30000a,0x2b2d,0,0xd31,0x1341,0xd31,0,0x1365,0x1365,0x2b8cd1c000a,0,0x2791,0x2791,0x132d32c0042,0,0x1341,0x1341,0x2b8cd1c000a,0,0,0,0,0,0,0,0,0,0xd25,0x1341,0xd25,0,0xd2d,0x1351,0xd2d,0,0x2791,0x2791,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2791,0x271d,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8cd30000a,0,0xd25,0xd25,0x2b9cd10000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c0016,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded12 : Excluded goal restricted 5 bank12 := by
  apply nodeExcluded (data := codes12) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank13 : List (BitVec 64) := [0xffffff00ffffff00, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes13 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x1345344000a,0x271d,0,0x2b2d,0x1345344000a,0x2b2d,0,0x2795,0x2795,0x132d32c0082,0,0x1345,0x1345,0x1345344000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0,0xd2d,0x1355,0xd2d,0,0x1345,0x1345,0xd55,0,0x1365,0x1365,0x2b8cd1c000a,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1345,0x132d,0,0x1345,0x1345,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0,0x13453440012,0x1345344000a,0,0xd31,0xd31,0x1345344000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x13413400012,0x13453440012,0,0xd25,0xd31,0xd25,0,0,0x13413400012,0x13453440012,0,0xd31,0xd31,0xd55,0,0xd31,0xd31,0x132d32c0006,0,0x132d,0xd71,0x132d,0,0xd31,0xd31,0x2b2e71c0006,0,0x271d,0xdb1,0x271d,0,0x278d,0x278d,0x1345344000a,0,0xd25,0xd25,0x1345344000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8eb8c000a,0,0xd25,0xd25,0xd55,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0,0,0,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c000e,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded13 : Excluded goal restricted 6 bank13 := by
  apply nodeExcluded (data := codes13) (known := [bank10, bank11, bank12]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact excluded10
    · exact excluded11
    · exact excluded12
  · decide +kernel

def bank14 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a0, 0x8888888888880000, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes14 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0x2b227140012,0xd15,0xd21,0xd15,0x2b227140012,0xd21,0xd21,0x138d,0x2b227140012,0xd61,0xd61,0x139d,0x2b227140012,0xd21,0x2b21,0xd21,0x2b22b200012,0x2715,0x2715,0x278d,0x2b367140012,0,0,0,0,0,0,0,0,0xd15,0x2715,0xd15,0x13427140012,0x2b21,0x2b21,0x2b8d,0x2b22b200012,0x2715,0x2715,0x4e716b2271538d38c0016,0x2b227140012,0x1341,0x1341,0x138d,0x13413400012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x2b227140012,0xd55,0xd55,0x4e71532271538d38c0016,0x2b227140012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded14 : Excluded goal restricted 4 bank14 := by
  apply nodeExcluded (data := codes14) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank15 : List (BitVec 64) := [0xaa00aa00aa00aa00, 0x8888888888880000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes15 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x2b8d,0x278d,0x2b8eb8c000a,0xd11,0xd11,0xd25,0x2b9cd10000a,0xd11,0xd11,0x138d,0x2b8cd10000a,0xd51,0xd51,0x4e71132671138d38c0016,0x2b267100012,0xd11,0x2711,0xd11,0x13427100012,0x2b25,0x2b25,0x2b8d,0x2b8eb8c000a,0,0,0,0,0,0,0,0,0xd25,0x2b25,0xd25,0x2b8cd10000a,0x2711,0x2711,0x278d,0x2b8cd10000a,0x2711,0x2711,0x4e712b2671138d38c0016,0x2b8cd10000a,0x1341,0x1341,0x138d,0x2b8cd10000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x138d,0x2b8cd10000a,0xd65,0xd65,0x139d,0x2b8cd10000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded15 : Excluded goal restricted 4 bank15 := by
  apply nodeExcluded (data := codes15) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank16 : List (BitVec 64) := [0x8888888888880000, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes16 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x2b25,0xd25,0x2b26b24000a,0x2715,0x2715,0x278d,0x2b36714000a,0xd15,0x2715,0xd15,0x1346714000a,0x2b25,0x2b25,0x2b8d,0x2b26b24000a,0x2715,0x2715,0x4e716b2671538d38c000e,0x2b26714000a,0x1345,0x1345,0x138d,0x1345344000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xacd16b8cd16b22714002a,0xacd16b8cd16b26714002a,0x2b26714000a,0xd25,0xd31,0xd25,0x2b26714000a,0,0x4e71138d38eb26710004a,0xacd16b26716b8cd14000e,0x2b26714000a,0xd15,0xd31,0xd15,0x2b26714000a,0xd31,0xd31,0x4e716b2671538d38c000e,0x2b26714000a,0xd71,0xd71,0x138d,0x2b26714000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0x2b26714000a,0xd15,0xd25,0xd15,0x2b26714000a,0xd25,0xd25,0x138d,0x2b26714000a,0xd65,0xd65,0x139d,0x2b26714000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x2b26714000a,0xd55,0xd55,0x4e71532671538d38c000e,0x2b26714000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded16 : Excluded goal restricted 5 bank16 := by
  apply nodeExcluded (data := codes16) (known := [bank14, bank15]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded14
    · exact excluded15
  · decide +kernel

def bank17 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a0, 0xffffffffffff0000, 0x8888888888888888, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes17 : Array Nat := #[0,0,0,0,0,0,0,0,0xd21,0xd21,0x2b2d,0x2b2eb2c0012,0x271d,0xd61,0x271d,0x2b3e71c0012,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0x2b2e71c0012,0xd15,0xd21,0xd15,0x2b2e71c0012,0xd21,0xd21,0x138d,0x2b2e71c0012,0xd61,0xd61,0x139d,0x2b2e71c0012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd21,0x1341,0xd21,0x2b2e71c0012,0xd2d,0x1355,0xd2d,0x2b2e71c0012,0,0x4dd56b8cd153413400026,0xacf1eb8cd16b2e71c0026,0x2b8cd140042,0x271d,0x1341,0x271d,0x2b2e71c0012,0,0,0,0,0,0,0,0,0xd15,0x1341,0xd15,0x2b2e71c0012,0xd1d,0x1361,0xd1d,0x2b2e71c0012,0x2755,0x2755,0x4e71eb2e71d38d38c0016,0x2b2e71c0012,0x1341,0x1341,0x138d,0x2b2e71c0012,0,0,0,0,0,0,0,0,0xd15,0xd15,0x271d,0x13413400022,0x2b2d,0xd55,0x2b2d,0x2b2eb2c0012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x2b2e71c0012,0xd55,0xd55,0x4e71d32e71d38d38c0016,0x2b2e71c0012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded17 : Excluded goal restricted 5 bank17 := by
  apply nodeExcluded (data := codes17) (known := [bank1]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded1
  · decide +kernel

def bank18 : List (BitVec 64) := [0xaa00aa00aa00aa00, 0xffffffffffff0000, 0x8888888888888888, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes18 : Array Nat := #[0,0,0,0,0,0,0,0,0xd11,0xd11,0x271d,0x13413400022,0x2b2d,0xd51,0x2b2d,0x2b8cd50000a,0,0,0,0,0,0,0,0,0x278d,0x2b8d,0x278d,0x2b8eb8c000a,0xd11,0xd11,0xd25,0x2b9cd10000a,0xd11,0xd11,0x138d,0x2b8cd10000a,0xd51,0xd51,0x4e71d32e71d38d38c0016,0x2b2e71c0012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd11,0x1341,0xd11,0x2b2e71c0012,0xd1d,0x1365,0xd1d,0x2b8cd1c000a,0,0x4dd52b8cd11341340000e,0xacf1eb8cd12b2e71c000e,0x2b8cd10000a,0x271d,0x1341,0x271d,0x2b8cd10000a,0,0,0,0,0,0,0,0,0xd25,0x1341,0xd25,0x2b8cd10000a,0xd2d,0x1351,0xd2d,0x2b8cd10000a,0x2751,0x2751,0x4e71eb2e71d38d38c0016,0x2b8cd10000a,0x1341,0x1341,0x138d,0x2b8cd10000a,0,0,0,0,0,0,0,0,0xd25,0xd25,0x2b2d,0x2b8cd10000a,0x271d,0xd65,0x271d,0x2b8cd10000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x138d,0x2b8cd10000a,0xd65,0xd65,0x139d,0x2b8cd10000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded18 : Excluded goal restricted 5 bank18 := by
  apply nodeExcluded (data := codes18) (known := [bank5]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded5
  · decide +kernel

def bank19 : List (BitVec 64) := [0xffffffffffff0000, 0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes19 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4dd56b8cd153453440046,0xacf1eb8cd16b2e71c0046,0x2b8cd140082,0x271d,0x1345,0x271d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0x2b2e71c000a,0xd2d,0x1355,0xd2d,0x2b2e71c000a,0xd15,0x1345,0xd15,0x2b2e71c000a,0xd1d,0x1365,0xd1d,0x2b2e71c000a,0x2755,0x2755,0x4e71eb2e71d38d38c000e,0x2b2e71c000a,0x1345,0x1345,0x138d,0x2b2e71c000a,0xd31,0xd31,0xacf1eb8cd16b2e71c0046,0x13453440012,0x271d,0xd71,0x271d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xacf1eb8cd16b2e71c004a,0xacf1eb8cd16b2e71c004a,0x2b2e71c000a,0xd25,0xd31,0xd25,0x2b2e71c000a,0,0x4e71d38d38eb2e71c008a,0xacf1eb2e71eb8cd14000e,0x2b2e71c000a,0xd15,0xd31,0xd15,0x2b2e71c000a,0xd31,0xd31,0x4e71eb2e71d38d38c000e,0x2b2e71c000a,0xd71,0xd71,0x138d,0x2b2e71c000a,0xd25,0xd25,0x2b2d,0x2b2eb2c000a,0x271d,0xd65,0x271d,0x2b3e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0x2b2e71c000a,0xd15,0xd25,0xd15,0x2b2e71c000a,0xd25,0xd25,0x138d,0x2b2e71c000a,0xd65,0xd65,0x139d,0x2b2e71c000a,0xd15,0xd15,0x271d,0x13453440012,0x2b2d,0xd55,0x2b2d,0x2b2eb2c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x2b2e71c000a,0xd55,0xd55,0x4e71d32e71d38d38c000e,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded19 : Excluded goal restricted 6 bank19 := by
  apply nodeExcluded (data := codes19) (known := [bank16, bank17, bank18]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact excluded16
    · exact excluded17
    · exact excluded18
  · decide +kernel

def bank20 : List (BitVec 64) := [0x8888888888888888, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes20 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0x4dd56b8cd15345344004a,0xd2d,0x1355,0xd2d,0x4dd56b8cd15355354004a,0xd15,0x1345,0xd15,0x4e79530d30d345344008a,0xd1d,0x1365,0xd1d,0x4cf1d30d30eb8cd1c00c2,0x2795,0x2795,0xae79533c74e796b8cd16ba679530d30c004e,0xae796b8cd16ba6794004a,0x130d,0x1345,0x130d,0x4dd56b8cd15345344004a,0x1345,0x1345,0x4cf1d39c7acf1d30d30eb8cd16b2e71c00c6,0x4dd56b8cd15345344004a,0x271d,0x2795,0x271d,0xae796b8cd16ba6794004a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4cf1d39e54dd5530d30eb8cd15341340006a,0x4cf1d39e54dd5530d30eb8cd15345344006a,0x4dd56b8cd15345344004a,0xd25,0xd31,0xd25,0x4dd56b8cd15345344004a,0,0,0x4e79533c74dd5530d30d345346b8cd14004e,0x4e79530d30d345344008a,0xd15,0xd31,0xd15,0x4dd56b8cd15345344004a,0xd31,0xd31,0x4dd5533c74e796b8cd1534534530d30c004e,0x4dd56b8cd15345344004a,0x130d,0xd71,0x130d,0x4dd56b8cd15345344004a,0xd31,0xd31,0x4cf1d39c7acf1d30d30eb8cd16b2e71c00c6,0x4dd56b8cd15345344004a,0x271d,0xdb1,0x271d,0x4dd56b8cd15345344004a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0xae796b8eb8d345344004a,0xd15,0xd25,0xd15,0x4dd56b9cd15345344004a,0x130d,0xd25,0x130d,0x4dd56b8cd15345344004a,0x131d,0xd65,0x131d,0x4dd56b8cd15345344004a,0xd25,0xd25,0x2b2d,0x4dd56b8cd15345344004a,0x271d,0x278d,0x271d,0x4dd56b8cd15345344004a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0xd15,0x130d,0xae796b8cd15345344004a,0x132d,0xd55,0x132d,0,0xd15,0xd15,0x271d,0x4e79530d30d345344008a,0x2b2d,0x2b8d,0x2b2d,0x4ddd6b8eb8d345344004a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0x130d,0x271d,0x4dd56b8cd15345344004a,0x138d,0x138d,0,0x4dd56b8cd15345344004a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded20 : Excluded goal restricted 7 bank20 := by
  apply nodeExcluded (data := codes20) (known := [bank3, bank7, bank9, bank13, bank19]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact excluded3
    · exact excluded7
    · exact excluded9
    · exact excluded13
    · exact excluded19
  · decide +kernel

def bank21 : List (BitVec 64) := [0xffffff00ffffff00, 0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes21 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x1341340000a,0x271d,0,0x2b2d,0x1341340000a,0x2b2d,0,0x2795,0x2795,0x132d32c0042,0,0x1341,0x1341,0x1341340000a,0,0,0,0,0,0,0,0,0,0xd21,0x1341,0xd21,0,0xd2d,0x1355,0xd2d,0,0x1341,0x1341,0xd55,0,0x1361,0x1361,0x2b8cd1c000a,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0x278d,0x278d,0x1341340000a,0,0xd21,0xd21,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8eb8c000a,0,0xd21,0xd21,0xd55,0,0xd21,0xd21,0x132d,0,0x133d,0xd61,0x133d,0,0xd21,0xd21,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0,0,0,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c000e,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded21 : Excluded goal restricted 5 bank21 := by
  apply nodeExcluded (data := codes21) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank22 : List (BitVec 64) := [0xffffffffffff0000, 0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes22 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4dd56b8cd153413400026,0xacf1eb8cd16b2e71c0026,0x2b8cd140042,0x271d,0x1341,0x271d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0xd21,0x1341,0xd21,0x2b2e71c000a,0xd2d,0x1355,0xd2d,0x2b2e71c000a,0xd15,0x1341,0xd15,0x2b2e71c000a,0xd1d,0x1361,0xd1d,0x2b2e71c000a,0x2755,0x2755,0x4e71eb2e71d38d38c000e,0x2b2e71c000a,0x1341,0x1341,0x138d,0x2b2e71c000a,0xd21,0xd21,0x2b2d,0x2b2eb2c000a,0x271d,0xd61,0x271d,0x2b3e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0x2b2e71c000a,0xd15,0xd21,0xd15,0x2b2e71c000a,0xd21,0xd21,0x138d,0x2b2e71c000a,0xd61,0xd61,0x139d,0x2b2e71c000a,0xd15,0xd15,0x271d,0x13413400012,0x2b2d,0xd55,0x2b2d,0x2b2eb2c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x2b2e71c000a,0xd55,0xd55,0x4e71d32e71d38d38c000e,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded22 : Excluded goal restricted 5 bank22 := by
  apply nodeExcluded (data := codes22) (known := [bank1]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded1
  · decide +kernel

def bank23 : List (BitVec 64) := [0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes23 : Array Nat := #[0,0,0,0,0,0,0,0,0xd21,0x1341,0xd21,0x4dd56b8cd15341340002a,0xd2d,0x1355,0xd2d,0x4dd56b8cd15355354002a,0xd15,0x1341,0xd15,0x4e79530d30d341340004a,0xd1d,0x1361,0xd1d,0x4cf1d30d30eb8cd1c0062,0x2795,0x2795,0xae79533c74e796b8cd16ba279530d30c002e,0xae796b8cd16ba2794002a,0x130d,0x1341,0x130d,0x4dd56b8cd15341340002a,0x1341,0x1341,0x4cf1d39c7acf1d30d30eb8cd16b2e71c0066,0x4dd56b8cd15341340002a,0x271d,0x2795,0x271d,0xae796b8cd16ba2794002a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0xae796b8eb8d341340002a,0xd15,0xd21,0xd15,0x4dd56b9cd15341340002a,0x130d,0xd21,0x130d,0x4dd56b8cd15341340002a,0x131d,0xd61,0x131d,0x4dd56b8cd15341340002a,0xd21,0xd21,0x2b2d,0x4dd56b8cd15341340002a,0x271d,0x278d,0x271d,0x4dd56b8cd15341340002a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0xd15,0x130d,0xae796b8cd15341340002a,0x132d,0xd55,0x132d,0,0xd15,0xd15,0x271d,0x4e79530d30d341340004a,0x2b2d,0x2b8d,0x2b2d,0x4ddd6b8eb8d341340002a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0x130d,0x271d,0x4dd56b8cd15341340002a,0x138d,0x138d,0,0x4dd56b8cd15341340002a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded23 : Excluded goal restricted 6 bank23 := by
  apply nodeExcluded (data := codes23) (known := [bank21, bank22]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded21
    · exact excluded22
  · decide +kernel

def bank24 : List (BitVec 64) := [0xaaaaaa00aaaaaa00, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes24 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2795,0x13493480006,0x2795,0,0x1345,0x1349,0x1345,0,0x1349,0x1349,0x1349348000a,0,0xd55,0x1369,0xd55,0,0x2ba9,0x2ba9,0x132d32c0006,0,0x132d,0x1349,0x132d,0,0x271d,0x1349,0x271d,0,0x2b2d,0x2ba9,0x2b2d,0,0x1349,0x2789,0x1349,0,0xd25,0xd25,0x13493480006,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x1345,0,0xd2d,0xd2d,0x1355,0,0x2789,0x2789,0x1349348000a,0,0xd25,0xd25,0xd55,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x2789,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1345,0x1345,0xd55,0,0x1365,0x1365,0x1348d1c000a,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1345,0x132d,0,0x1345,0x1345,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0x132d,0xd55,0x132d,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d34934932e71c000e,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded24 : Excluded goal restricted 5 bank24 := by
  apply nodeExcluded (data := codes24) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank25 : List (BitVec 64) := [0x8888888888888888, 0xffffff00ffffff00, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes25 : Array Nat := #[0,0,0,0,0,0,0,0,0x2795,0x2795,0x132d32c0042,0,0x1341,0x1341,0x1341340000a,0,0xd21,0x1341,0xd21,0,0xd2d,0x1355,0xd2d,0,0x1341,0x1341,0xd55,0,0x1361,0x1361,0x1361360000a,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x1341340000a,0x271d,0,0x2b2d,0x1341340000a,0x2b2d,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x1341340000a,0,0xd21,0xd21,0x1341340000a,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x1341340000a,0,0xd21,0xd21,0xd55,0,0xd21,0xd21,0x132d,0,0x133d,0xd61,0x133d,0,0xd21,0xd21,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0,0,0,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c0016,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded25 : Excluded goal restricted 5 bank25 := by
  apply nodeExcluded (data := codes25) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank26 : List (BitVec 64) := [0xffffff00ffffff00, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes26 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x13493480012,0x271d,0,0x2b2d,0x13493480012,0x2b2d,0,0x278d,0x278d,0x13493480012,0,0xd25,0xd25,0x13493480012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x1345,0,0xd2d,0xd2d,0x1355,0,0x278d,0x278d,0x2b8eb8c000a,0,0xd25,0xd25,0xd55,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0x13493480006,0x13453440022,0,0x1349,0x1349,0x13493480012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x13493480006,0x13453440006,0,0x1345,0x1349,0x1345,0,0x1349,0x1349,0x13493480022,0,0xd55,0x1369,0xd55,0,0x2ba9,0x2ba9,0x132d32c0006,0,0x132d,0x1349,0x132d,0,0x1349,0x1349,0x2b2e71c0006,0,0x271d,0x2ba9,0x271d,0,0x2795,0x2795,0x13493480012,0,0x1345,0x1345,0x13493480012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1345,0x1345,0xd55,0,0x1365,0x1365,0x2b8cd1c000a,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1345,0x132d,0,0x1345,0x1345,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0,0,0,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c000e,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded26 : Excluded goal restricted 6 bank26 := by
  apply nodeExcluded (data := codes26) (known := [bank24, bank25]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded24
    · exact excluded25
  · decide +kernel

def bank27 : List (BitVec 64) := [0xaaaaaaaaaaaa0000, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes27 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xacf1eb8cd16b2a71c0026,0x4dd56b8cd153453440026,0x2b8cd140042,0x271d,0x271d,0x1345,0x2b2a71c000a,0xd15,0x271d,0xd15,0x134a71c000a,0x2b29,0x2b29,0xd55,0x2b2ab28000a,0x271d,0x271d,0x4e71eb2a71d38d38c000e,0x2b2a71c000a,0x1349,0x1349,0x138d,0x1349348000a,0xd21,0xd21,0x2b29,0x2b2ab28000a,0x271d,0xd65,0x271d,0x2b3e71c000a,0,0,0,0,0,0,0,0,0xd21,0xd21,0x1345,0x2b2a71c000a,0xd29,0xd29,0x1355,0x2b2a71c000a,0x278d,0x278d,0x2b8d,0x2b2a71c000a,0xd15,0xd21,0xd15,0x2b2a71c000a,0xd21,0xd21,0x138d,0x2b2a71c000a,0xd61,0xd61,0x139d,0x2b2a71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0x1345,0xd15,0x2b2a71c000a,0xd1d,0x1365,0xd1d,0x2b2a71c000a,0x2755,0x2755,0x4e71eb2a71d38d38c000e,0x2b2a71c000a,0x1345,0x1345,0x138d,0x2b2a71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x2b2a71c000a,0xd55,0xd55,0x4e71d32a71d38d38c000e,0x2b2a71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded27 : Excluded goal restricted 5 bank27 := by
  apply nodeExcluded (data := codes27) (known := [bank1]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded1
  · decide +kernel

def bank28 : List (BitVec 64) := [0x8888888888888888, 0xffffffffffff0000, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes28 : Array Nat := #[0,0,0,0,0,0,0,0,0,0x4dd56b8cd153413400026,0xacf1eb8cd16b2e71c0026,0x2b8cd140042,0x271d,0x1341,0x271d,0x1341340000a,0xd21,0x1341,0xd21,0x1341340000a,0xd2d,0x1355,0xd2d,0x1355354000a,0xd15,0x1341,0xd15,0x1341340000a,0xd1d,0x1361,0xd1d,0x1361360000a,0x2755,0x2755,0x4e756b6275538d38c000e,0x2b62754000a,0x1341,0x1341,0x138d,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd21,0xd21,0x2b2d,0x1341340000a,0x271d,0xd61,0x271d,0x1341340000a,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0x1341340000a,0xd15,0xd21,0xd15,0x1341340000a,0xd21,0xd21,0x138d,0x1341340000a,0xd61,0xd61,0x139d,0x1341340000a,0,0,0,0,0,0,0,0,0xd15,0xd15,0x271d,0x1341340000a,0x2b2d,0xd55,0x2b2d,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x1341340000a,0xd55,0xd55,0x4e75534134138d38c000e,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded28 : Excluded goal restricted 5 bank28 := by
  apply nodeExcluded (data := codes28) (known := [bank1]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded1
  · decide +kernel

def bank29 : List (BitVec 64) := [0x8888888888880000, 0xcccccccccccc0000, 0xa0a0a0a0a0a0a0a0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes29 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd21,0x1349,0xd21,0,0x278d,0x13493480006,0x278d,0,0xd15,0x1349,0xd15,0,0x1369,0x1369,0x2b8d,0,0x2b69,0x2b69,0x138d38c0006,0,0x1349,0x1349,0x138d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0x1342714000a,0xd15,0,0x2b8d,0x2b22b20000a,0x2b8d,0,0x4e716b2271538d38c000e,0x2b22714000a,0x138d38c0006,0,0x138d,0x1341340000a,0x138d,0,0,0,0,0,0,0,0,0,0xd21,0xd21,0x2b22b20000a,0,0xd69,0xd69,0x2b36714000a,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0,0xd15,0xd21,0xd15,0,0xd21,0xd21,0x138d,0,0xd61,0xd61,0x139d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0,0xd55,0xd55,0x138d38c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded29 : Excluded goal restricted 4 bank29 := by
  apply nodeExcluded (data := codes29) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank30 : List (BitVec 64) := [0xcccccccccccc0000, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes30 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0x2715,0xd15,0x1346714000a,0x2b25,0x2b25,0x2b8d,0x2b26b24000a,0x2715,0x2715,0x4e716b2671538d38c000e,0x2b26714000a,0x1345,0x1345,0x138d,0x1345344000a,0xd25,0xd25,0x2b25,0x2b26b24000a,0x2715,0x278d,0x2715,0x2b36714000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0x2b26714000a,0xd15,0xd25,0xd15,0x2b26714000a,0xd25,0xd25,0x138d,0x2b26714000a,0xd65,0xd65,0x139d,0x2b26714000a,0,0,0xacd16b8cd16b267140026,0x2b8cd140042,0x2715,0x1349,0x2715,0x2b26714000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1349,0x1349,0xacd16b26716b8cd14000e,0x2b26714000a,0xd15,0x1369,0xd15,0x2b26714000a,0x2b69,0x2b69,0x4e716b2671538d38c000e,0x2b26714000a,0x1349,0x1349,0x138d,0x2b26714000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x2b26714000a,0xd55,0xd55,0x4e71532671538d38c000e,0x2b26714000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded30 : Excluded goal restricted 5 bank30 := by
  apply nodeExcluded (data := codes30) (known := [bank1, bank29]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded1
    · exact excluded29
  · decide +kernel

def bank31 : List (BitVec 64) := [0xffffffffffff0000, 0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes31 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x2b2d,0x2b2eb2c000a,0x271d,0xd65,0x271d,0x2b3e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x1345,0x2b2e71c000a,0xd2d,0xd2d,0x1355,0x2b2e71c000a,0x278d,0x278d,0x2b8d,0x2b2e71c000a,0xd15,0xd25,0xd15,0x2b2e71c000a,0xd25,0xd25,0x138d,0x2b2e71c000a,0xd65,0xd65,0x139d,0x2b2e71c000a,0,0x4dd56b8cd153453440062,0xacf1eb8cd16b2e71c0046,0x13453440042,0x271d,0x1349,0x271d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xacf1eb8cd16b2e71c004a,0x4dd56b8cd153453440046,0x2b2e71c000a,0x1345,0x1349,0x1345,0x2b2e71c000a,0x1349,0x1349,0xacf1eb2e71eb8cd14000e,0x2b2e71c000a,0xd15,0x1369,0xd15,0x2b2e71c000a,0x2b69,0x2b69,0x4e71eb2e71d38d38c000e,0x2b2e71c000a,0x1349,0x1349,0x138d,0x2b2e71c000a,0,0x4dd56b8cd153453440046,0xacf1eb8cd16b2e71c0046,0x13493480022,0x271d,0x1345,0x271d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0x1345,0xd15,0x2b2e71c000a,0xd1d,0x1365,0xd1d,0x2b2e71c000a,0x2755,0x2755,0x4e71eb2e71d38d38c000e,0x2b2e71c000a,0x1345,0x1345,0x138d,0x2b2e71c000a,0xd15,0xd15,0x271d,0x13493480022,0x2b2d,0xd55,0x2b2d,0x2b2eb2c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x2b2e71c000a,0xd55,0xd55,0x4e71d32e71d38d38c000e,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded31 : Excluded goal restricted 6 bank31 := by
  apply nodeExcluded (data := codes31) (known := [bank27, bank28, bank30]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact excluded27
    · exact excluded28
    · exact excluded30
  · decide +kernel

def bank32 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes32 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x1345,0x4dd56b8cd153453440062,0xd2d,0xd2d,0x1355,0x4dd56b8cd153553540062,0x278d,0x278d,0x2b8d,0xae796b8eb8d3453440062,0xd15,0xd25,0xd15,0x4dd56b9cd153453440062,0x130d,0xd25,0x130d,0x4dd56b8cd153453440062,0x131d,0xd65,0x131d,0x4dd56b8cd153453440062,0xd25,0xd25,0x2b2d,0x4dd56b8cd153453440062,0x271d,0x278d,0x271d,0x4dd56b8cd153453440062,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4e71eb3c74cf1eb2e71d30d30eb8cd1400e2,0x4cf1d39e54dd5530d30eb8cd153453440066,0x4cf1d30d30eb8cd1400c2,0x1345,0x1349,0x1345,0x4dd56b8cd153453440062,0x1349,0x1349,0x4e79533c74dd5530d30d345346b8cd140066,0x4e79530d30d34534400a2,0xd15,0x1369,0xd15,0x4dd56b8cd153453440062,0x2ba9,0x2ba9,0x4dd5533c74e796b8cd1534534530d30c0066,0x4dd56b8cd153453440062,0x130d,0x1349,0x130d,0x4dd56b8cd153453440062,0x1349,0x1349,0x4cf1d39c7acf1d30d30eb8cd16b2e71c00c6,0x4dd56b8cd153453440062,0x271d,0x2ba9,0x271d,0x4dd56b8cd153453440062,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0x1345,0xd15,0x4e79530d30d34534400a2,0xd1d,0x1365,0xd1d,0x4cf1d30d30eb8cd1c00c2,0x2795,0x2795,0xae79533c74e796b8cd16ba679530d30c0066,0xae796b8cd16ba67940062,0x130d,0x1345,0x130d,0x4dd56b8cd153453440062,0x1345,0x1345,0x4cf1d39c7acf1d30d30eb8cd16b2e71c00c6,0x4dd56b8cd153453440062,0x271d,0x2795,0x271d,0xae796b8cd16ba67940062,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0xd15,0x130d,0xae796b8cd153453440062,0x132d,0xd55,0x132d,0,0xd15,0xd15,0x271d,0x4e79530d30d34534400a2,0x2b2d,0x2b8d,0x2b2d,0x4ddd6b8eb8d3453440062,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0x130d,0x271d,0x4dd56b8cd153453440062,0x138d,0x138d,0,0x4dd56b8cd153453440062,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded32 : Excluded goal restricted 7 bank32 := by
  apply nodeExcluded (data := codes32) (known := [bank23, bank26, bank31]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact excluded23
    · exact excluded26
    · exact excluded31
  · decide +kernel

def bank33 : List (BitVec 64) := [0x8888888888888888, 0xffffaa00ffffaa00, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes33 : Array Nat := #[0,0,0,0,0,0,0,0,0x2791,0x2791,0x132d32c0042,0,0x1341,0x1341,0x1341340000a,0,0x1341,0x1341,0xd51,0,0x1365,0x1365,0x1365364000a,0,0xd25,0x1341,0xd25,0,0xd2d,0x1351,0xd2d,0,0x2791,0x2791,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2791,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x1341340000a,0x271d,0,0x2b2d,0x1341340000a,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x1341340000a,0x278d,0,0xd25,0xd51,0xd25,0,0x132d,0xd51,0x132d,0,0,0,0,0,0x271d,0xd51,0x271d,0,0x2b2d,0xdd1,0x2b2d,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x1341340000a,0,0xd25,0xd25,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c0016,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded33 : Excluded goal restricted 5 bank33 := by
  apply nodeExcluded (data := codes33) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank34 : List (BitVec 64) := [0xffffaa00ffffaa00, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes34 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x13493480012,0x271d,0,0x2b2d,0x2b8cd54000a,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1345,0xd55,0x1345,0,0x1365,0x2b8cd1c000a,0x1365,0,0x278d,0x2b8eb8c000a,0x278d,0,0xd25,0xd55,0xd25,0,0x132d,0xd55,0x132d,0,0,0,0,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0x2799,0x2799,0x13453440022,0,0x1349,0x1349,0x2b8cd14000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x13493480006,0x13453440006,0,0x1345,0x1349,0x1345,0,0x1349,0x1349,0x13493480022,0,0xd25,0x1359,0xd25,0,0x2799,0x2799,0x132d32c0006,0,0x132d,0x1349,0x132d,0,0x1349,0x1349,0x2b2e71c0006,0,0x271d,0x2799,0x271d,0,0x2795,0x2795,0x13493480012,0,0x1345,0x1345,0x2b8cd1c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0,0xd2d,0x1355,0xd2d,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1345,0x132d,0,0x1345,0x1345,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0x278d,0x278d,0x2b8cd54000a,0,0xd25,0xd25,0x2b9cd14000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c000e,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded34 : Excluded goal restricted 6 bank34 := by
  apply nodeExcluded (data := codes34) (known := [bank33]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded33
  · decide +kernel

def bank35 : List (BitVec 64) := [0xffffaa00ffffaa00, 0x8888888888888888, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes35 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x1341340000a,0x271d,0,0x2b2d,0x1341340000a,0x2b2d,0,0x2791,0x2791,0x132d32c0042,0,0x1341,0x1341,0x1341340000a,0,0,0,0,0,0,0,0,0,0x1341,0x1341,0xd51,0,0x1365,0x1365,0x2b8cd1c000a,0,0xd25,0x1341,0xd25,0,0xd2d,0x1351,0xd2d,0,0x2791,0x2791,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2791,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x2b8eb8c000a,0x278d,0,0xd25,0xd51,0xd25,0,0x132d,0xd51,0x132d,0,0,0,0,0,0x271d,0xd51,0x271d,0,0x2b2d,0xdd1,0x2b2d,0,0x278d,0x278d,0x1341340000a,0,0xd25,0xd25,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c000e,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded35 : Excluded goal restricted 5 bank35 := by
  apply nodeExcluded (data := codes35) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank36 : List (BitVec 64) := [0xffffffffffff0000, 0x8888888888888888, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes36 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4dd52b8cd113413400016,0xacf1eb8cd12b2e71c0016,0x2b8cd100022,0x271d,0x1341,0x271d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0xd11,0x1341,0xd11,0x2b2e71c000a,0xd1d,0x1365,0xd1d,0x2b2e71c000a,0xd25,0x1341,0xd25,0x2b2e71c000a,0xd2d,0x1351,0xd2d,0x2b2e71c000a,0x2751,0x2751,0x4e71eb2e71d38d38c000e,0x2b2e71c000a,0x1341,0x1341,0x138d,0x2b2e71c000a,0xd11,0xd11,0x271d,0x13413400012,0x2b2d,0xd51,0x2b2d,0x2b2eb2c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x2b8d,0x278d,0x2b2e71c000a,0xd11,0xd11,0xd25,0x2b2e71c000a,0xd11,0xd11,0x138d,0x2b2e71c000a,0xd51,0xd51,0x4e71d32e71d38d38c000e,0x2b2e71c000a,0xd25,0xd25,0x2b2d,0x2b2eb2c000a,0x271d,0xd65,0x271d,0x2b3e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x138d,0x2b2e71c000a,0xd65,0xd65,0x139d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded36 : Excluded goal restricted 5 bank36 := by
  apply nodeExcluded (data := codes36) (known := [bank5]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded5
  · decide +kernel

def bank37 : List (BitVec 64) := [0x8888888888888888, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes37 : Array Nat := #[0,0,0,0,0,0,0,0,0xd11,0x1341,0xd11,0x4e79130d30d341340004a,0xd1d,0x1365,0xd1d,0x4cf1d30d30eb8cd1c0052,0xd25,0x1341,0xd25,0x4dd52b8cd11341340001a,0xd2d,0x1351,0xd2d,0x4dd52b8cd11351350001a,0x2791,0x2791,0xae79133c74e792b8cd12ba679130d30c001e,0xae792b8cd12ba6790001a,0x130d,0x1341,0x130d,0x4dd52b8cd11341340001a,0x1341,0x1341,0x4cf1d39c7acf1d30d30eb8cd12b2e71c0056,0x4dd52b8cd11341340001a,0x271d,0x2791,0x271d,0xae792b8cd12ba6790001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x2b8d,0x278d,0xae792b8eb8d341340001a,0xd11,0xd11,0xd25,0x4dd52b9cd11341340001a,0x130d,0xd11,0x130d,0xae792b8cd11341340001a,0x132d,0xd51,0x132d,0,0xd11,0xd11,0x271d,0x4e79130d30d341340004a,0x2b2d,0x2b8d,0x2b2d,0x4ddd2b8eb8d341340001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0xd25,0x130d,0x4dd52b8cd11341340001a,0x131d,0xd65,0x131d,0x4dd52b8cd11341340001a,0xd25,0xd25,0x2b2d,0x4dd52b8cd11341340001a,0x271d,0x278d,0x271d,0x4dd52b8cd11341340001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0x130d,0x271d,0x4dd52b8cd11341340001a,0x138d,0x138d,0,0x4dd52b8cd11341340001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded37 : Excluded goal restricted 6 bank37 := by
  apply nodeExcluded (data := codes37) (known := [bank35, bank36]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded35
    · exact excluded36
  · decide +kernel

def bank38 : List (BitVec 64) := [0xaaaaaaaaaaaa0000, 0xaa00aa00aa00aa00, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes38 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xacf1ab8cd12b2e718000e,0x4dd56b8cd113453440016,0x2b8cd100012,0x2719,0x2719,0x1345,0x2b2e718000a,0xd25,0x2b2d,0xd25,0x2b2eb2c000a,0x2719,0x2719,0xd65,0x2b3e718000a,0x2719,0x2719,0x4e71ab2e71938d38c000e,0x2b2e718000a,0x1349,0x1349,0x138d,0x1349348000a,0xd11,0xd11,0x2719,0x134a718000a,0x2b2d,0xd55,0x2b2d,0x2b2eb2c000a,0,0,0,0,0,0,0,0,0xd11,0xd11,0x1345,0x2b2e718000a,0xd19,0xd19,0x1365,0x2b2e718000a,0x278d,0x2b8d,0x278d,0x2b2e718000a,0xd11,0xd11,0xd25,0x2b2e718000a,0xd11,0xd11,0x138d,0x2b2e718000a,0xd51,0xd51,0x4e71932e71938d38c000e,0x2b2e718000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0x2b2e718000a,0xd2d,0x1355,0xd2d,0x2b2e718000a,0x2755,0x2755,0x4e71ab2e71938d38c000e,0x2b2e718000a,0x1345,0x1345,0x138d,0x2b2e718000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x138d,0x2b2e718000a,0xd65,0xd65,0x139d,0x2b2e718000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded38 : Excluded goal restricted 5 bank38 := by
  apply nodeExcluded (data := codes38) (known := [bank5]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded5
  · decide +kernel

def bank39 : List (BitVec 64) := [0x8888888888888888, 0xffffffffffff0000, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes39 : Array Nat := #[0,0,0,0,0,0,0,0,0,0x4dd52b8cd113413400016,0xacf1eb8cd12b2e71c0016,0x2b8cd100022,0x271d,0x1341,0x271d,0x1341340000a,0xd11,0x1341,0xd11,0x1341340000a,0xd1d,0x1365,0xd1d,0x1365364000a,0xd25,0x1341,0xd25,0x1341340000a,0xd2d,0x1351,0xd2d,0x1351350000a,0x2751,0x2751,0x4e752b6675138d38c000e,0x2b66750000a,0x1341,0x1341,0x138d,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd11,0xd11,0x271d,0x1341340000a,0x2b2d,0xd51,0x2b2d,0x1341340000a,0,0,0,0,0,0,0,0,0x278d,0x2b8d,0x278d,0x1341340000a,0xd11,0xd11,0xd25,0x1341340000a,0xd11,0xd11,0x138d,0x1341340000a,0xd51,0xd51,0x4e75134134138d38c000e,0x1341340000a,0,0,0,0,0,0,0,0,0xd25,0xd25,0x2b2d,0x1341340000a,0x271d,0xd65,0x271d,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x138d,0x1341340000a,0xd65,0xd65,0x139d,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded39 : Excluded goal restricted 5 bank39 := by
  apply nodeExcluded (data := codes39) (known := [bank5]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded5
  · decide +kernel

def bank40 : List (BitVec 64) := [0xcccccccccccc0000, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes40 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x2b25,0xd25,0x2b26b24000a,0x2715,0x2715,0x278d,0x2b36714000a,0x2715,0x2715,0x4e716b2671538d38c000e,0x2b26714000a,0x1345,0x1345,0x138d,0x1345344000a,0xd15,0xd15,0x2715,0x1346714000a,0x2b25,0x2b8d,0x2b25,0x2b26b24000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x2b8d,0x278d,0x2b26714000a,0xd15,0xd15,0xd25,0x2b26714000a,0xd15,0xd15,0x138d,0x2b26714000a,0xd55,0xd55,0x4e71532671538d38c000e,0x2b26714000a,0,0xae75ab8cd113493480016,0xacd16b8cd16b26714000e,0x2b8cd140012,0x2715,0x1349,0x2715,0x2b26714000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1349,0x1349,0xacd16b8cd16b26714001a,0x2b26714000a,0xd25,0x1359,0xd25,0x2b26714000a,0x2759,0x2759,0x4e716b2671538d38c000e,0x2b26714000a,0x1349,0x1349,0x138d,0x2b26714000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x138d,0x2b26714000a,0xd65,0xd65,0x139d,0x2b26714000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded40 : Excluded goal restricted 5 bank40 := by
  apply nodeExcluded (data := codes40) (known := [bank5]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded5
  · decide +kernel

def bank41 : List (BitVec 64) := [0xffffffffffff0000, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes41 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x271d,0x13493480022,0x2b2d,0xd55,0x2b2d,0x2b2eb2c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x1345,0x2b2e71c000a,0xd1d,0xd1d,0x1365,0x2b2e71c000a,0x278d,0x2b8d,0x278d,0x2b2e71c000a,0xd15,0xd15,0xd25,0x2b2e71c000a,0xd15,0xd15,0x138d,0x2b2e71c000a,0xd55,0xd55,0x4e71d32e71d38d38c000e,0x2b2e71c000a,0,0xae75ab8cd113493480016,0xacf1eb8cd16b2e71c000e,0x2b8cd140012,0x271d,0x1349,0x271d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xae75ab8cd113493480016,0x4dd56b8cd153453440016,0x2b2e71c000a,0x1345,0x1349,0x1345,0x2b2e71c000a,0x1349,0x1349,0xacf1eb8cd16b2e71c001a,0x2b2e71c000a,0xd25,0x1359,0xd25,0x2b2e71c000a,0x2759,0x2759,0x4e71eb2e71d38d38c000e,0x2b2e71c000a,0x1349,0x1349,0x138d,0x2b2e71c000a,0,0x4dd56b8cd153453440016,0xacf1eb8cd16b2e71c000e,0x2b8cd140012,0x271d,0x1345,0x271d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0x2b2e71c000a,0xd2d,0x1355,0xd2d,0x2b2e71c000a,0x2755,0x2755,0x4e71eb2e71d38d38c000e,0x2b2e71c000a,0x1345,0x1345,0x138d,0x2b2e71c000a,0xd25,0xd25,0x2b2d,0x2b2eb2c000a,0x271d,0xd65,0x271d,0x2b3e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x138d,0x2b2e71c000a,0xd65,0xd65,0x139d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded41 : Excluded goal restricted 6 bank41 := by
  apply nodeExcluded (data := codes41) (known := [bank38, bank39, bank40]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact excluded38
    · exact excluded39
    · exact excluded40
  · decide +kernel

def bank42 : List (BitVec 64) := [0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes42 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x1345,0x4e79930d30d3493480092,0xd1d,0xd1d,0x1365,0xae79934934ab8cd1c001a,0x278d,0x2b8d,0x278d,0xae79934934ab8eb8c001a,0xd15,0xd15,0xd25,0xae79934934ab9cd14001a,0x130d,0xd15,0x130d,0xae79934934ab8cd14001a,0x132d,0xd55,0x132d,0,0xd15,0xd15,0x271d,0x4e79930d30d3493480092,0x2b2d,0x2b8d,0x2b2d,0xae79934934ab8eb8c001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4cf1d39e6ae79930d30eb8cd11349348004e,0x4cf1d39e54dd5530d30eb8cd15345344004e,0x4cf1d30d30eb8cd14008a,0x1345,0x1349,0x1345,0xae79934934ab8cd14001a,0x1349,0x1349,0x4e79533c74dd5530d30d345346b8cd14006a,0x4dd55345346b8cd14002a,0xd25,0x1359,0xd25,0xae79935935ab8cd14001a,0x2799,0x2799,0x4dd5539e54cf1d345346b8cd1530d30c002e,0x4dd55345346b8cd14002a,0x130d,0x1349,0x130d,0xae7d934934ab8cd14001a,0x1349,0x1349,0x4cf1d39c7acf1d30d30eb8cd16b2e71c008e,0x4dd55345346b8cd14002a,0x271d,0x2799,0x271d,0xae7993ca79ab8cd14001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0xae79934934ab8cd14001a,0xd2d,0x1355,0xd2d,0xae79934934ab8cd14001a,0x2795,0x2795,0xae79939e64cf1d34934ab8cd1530d30c001e,0xae79934934ab8cd14001a,0x130d,0x1345,0x130d,0xae79934934ab8cd14001a,0x1345,0x1345,0x4cf1d39c7acf1d30d30eb8cd16b2e71c008e,0xae79934934ab8cd14001a,0x271d,0x2795,0x271d,0xae79934934ab8cd14001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0xd25,0x130d,0xae79934934ab8cd14001a,0x131d,0xd65,0x131d,0xae79934934ab8cd14001a,0xd25,0xd25,0x2b2d,0xae79934934ab8cd14001a,0x271d,0x278d,0x271d,0xae79934934ab8cd14001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0x130d,0x271d,0xae79934934ab8cd14001a,0x138d,0x138d,0,0xae79934934ab8cd14001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded42 : Excluded goal restricted 7 bank42 := by
  apply nodeExcluded (data := codes42) (known := [bank34, bank37, bank41]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact excluded34
    · exact excluded37
    · exact excluded41
  · decide +kernel

def bank43 : List (BitVec 64) := [0xffffff00ffffff00, 0x8888888888888888, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes43 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x1341340000a,0x271d,0,0x2b2d,0x1341340000a,0x2b2d,0,0x2791,0x2791,0x132d32c0042,0,0x1341,0x1341,0x1341340000a,0,0,0,0,0,0,0,0,0,0xd31,0x1341,0xd31,0,0x1365,0x1365,0x2b8cd1c000a,0,0xd25,0x1341,0xd25,0,0xd2d,0x1351,0xd2d,0,0x2791,0x2791,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2791,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x2b8eb8c000a,0x278d,0,0xd25,0xd31,0xd25,0,0x132d,0xd31,0x132d,0,0x132d,0xd51,0x132d,0,0x271d,0xd31,0x271d,0,0x2b2d,0xdb1,0x2b2d,0,0x278d,0x278d,0x1341340000a,0,0xd25,0xd25,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c000e,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded43 : Excluded goal restricted 5 bank43 := by
  apply nodeExcluded (data := codes43) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank44 : List (BitVec 64) := [0x8888888888888888, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes44 : Array Nat := #[0,0,0,0,0,0,0,0,0xd31,0x1341,0xd31,0x1341340000a,0x1365,0x1365,0x4cf1d30d30eb8cd1c0062,0x1365364000a,0xd25,0x1341,0xd25,0x1341340000a,0xd2d,0x1351,0xd2d,0x1351350000a,0x1341,0x1341,0x4e79130d30d341340004a,0x1341340000a,0x1361,0x1361,0x4dd72b8cd1d361360001a,0x1361360000a,0x2791,0x2791,0x4e792ba679130d30c000e,0x2ba6790000a,0x130d,0x1341,0x130d,0x1341340000a,0x1341,0x1341,0x4e71d30d30eb2e71c0086,0x1341340000a,0x271d,0x2791,0x271d,0x2ba6790000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0xae792b8eb8d341340002a,0x278d,0x1341340000a,0xd25,0xd31,0xd25,0x1341340000a,0,0,0,0,0,0,0,0,0x130d,0xd31,0x130d,0x1341340000a,0x132d,0xd71,0x132d,0x1341340000a,0x271d,0xd31,0x271d,0x1341340000a,0x2b2d,0xdb1,0x2b2d,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x4dd72b8cd31341340001a,0x1341340000a,0xd25,0xd25,0x4dd52b9cd11341340001a,0x1341340000a,0x130d,0xd25,0x130d,0x1341340000a,0x131d,0xd65,0x131d,0x1341340000a,0xd25,0xd25,0x2b2d,0x1341340000a,0x271d,0x278d,0x271d,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0x4dd72b8cd11341340001a,0x130d,0x1341340000a,0x132d,0,0x132d,0x1341340000a,0x271d,0x4e79130d30d341340004a,0x271d,0x1341340000a,0x2b2d,0x4dd72b8cd31341340001a,0x2b2d,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0x130d,0x271d,0x1341340000a,0x138d,0x138d,0x4e71d38d38eb2e71c0086,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded44 : Excluded goal restricted 6 bank44 := by
  apply nodeExcluded (data := codes44) (known := [bank43]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded43
  · decide +kernel

def bank45 : List (BitVec 64) := [0x8888888888888888, 0xffffff00ffffff00, 0xaa00aa00aa00aa00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes45 : Array Nat := #[0,0,0,0,0,0,0,0,0x2791,0x2791,0x132d32c0042,0,0x1341,0x1341,0x1341340000a,0,0xd31,0x1341,0xd31,0,0x1365,0x1365,0x1365364000a,0,0xd25,0x1341,0xd25,0,0xd2d,0x1351,0xd2d,0,0x2791,0x2791,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2791,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x1341340000a,0x271d,0,0x2b2d,0x1341340000a,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x1341340000a,0x278d,0,0xd25,0xd31,0xd25,0,0x132d,0xd31,0x132d,0,0x132d,0xd51,0x132d,0,0x271d,0xd31,0x271d,0,0x2b2d,0xdb1,0x2b2d,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x1341340000a,0,0xd25,0xd25,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c0016,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded45 : Excluded goal restricted 5 bank45 := by
  apply nodeExcluded (data := codes45) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank46 : List (BitVec 64) := [0xffffff00ffffff00, 0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes46 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x13493480012,0x271d,0,0x2b2d,0x2b8cd54000a,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1345,0xd55,0x1345,0,0x1365,0x2b8cd1c000a,0x1365,0,0x278d,0x2b8eb8c000a,0x278d,0,0xd25,0xd55,0xd25,0,0x132d,0xd55,0x132d,0,0x132d,0xd55,0x132d,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0x2799,0x2799,0x13453440022,0,0x1349,0x1349,0x2b8cd14000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x13493480006,0x13453440006,0,0x1345,0x1349,0x1345,0,0x1349,0x1349,0x13493480022,0,0xd25,0x1359,0xd25,0,0x2799,0x2799,0x132d32c0006,0,0x132d,0x1349,0x132d,0,0x1349,0x1349,0x2b2e71c0006,0,0x271d,0x2799,0x271d,0,0x2795,0x2795,0x13493480012,0,0x1345,0x1345,0x2b8cd1c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0,0xd2d,0x1355,0xd2d,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1345,0x132d,0,0x1345,0x1345,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0x278d,0x278d,0x2b8cd54000a,0,0xd25,0xd25,0x2b9cd14000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c000e,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded46 : Excluded goal restricted 6 bank46 := by
  apply nodeExcluded (data := codes46) (known := [bank45]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded45
  · decide +kernel

def bank47 : List (BitVec 64) := [0xaa00aa00aa00aa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes47 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1345,0x4dd71345345348d30001a,0x1345,0x13493480012,0x1365,0x4dd79365365348d38001a,0x1365,0x13493480012,0x278d,0xae79ab8eb8d349348004a,0x278d,0x13493480012,0xd25,0x4dd71345345348d30001a,0xd25,0x13493480012,0,0,0,0,0,0,0,0,0x130d,0xaedb1345345348d30001a,0x130d,0x13493480012,0x132d,0x4dd71345345349348001a,0x132d,0x13493480012,0x271d,0x4dd71345345348d30001a,0x271d,0x13493480012,0x2b2d,0x4ddf1345345349348001a,0x2b2d,0x13493480012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4e79930d30d3493480086,0x4e79530d30d3453440086,0x130d30c0102,0x1345,0x1349,0x1345,0x13493480012,0x1349,0x1349,0x4e79530d30d34534400a2,0x13493480012,0xd25,0x1359,0xd25,0x13593580012,0,0,0,0,0x1369,0x1369,0xae7b936936ab8cd14001a,0x13693680012,0x2799,0x2799,0x4e79534534530d30c0026,0x13453440022,0x130d,0x1349,0x130d,0x13493480012,0x1349,0x1349,0x4e71d30d30eb2e71c0106,0x13493480012,0x271d,0x2799,0x271d,0x13ca7980012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0x13493480012,0xd2d,0x1355,0xd2d,0x13493480012,0x1345,0x1345,0x4e79930d30d3493480092,0x13493480012,0x1365,0x1365,0xae79934934ab8cd1c001a,0x13493480012,0x2795,0x2795,0x4e79934934930d30c0016,0x13493480012,0x130d,0x1345,0x130d,0x13493480012,0x1345,0x1345,0x4e71d30d30eb2e71c0106,0x13493480012,0x271d,0x2795,0x271d,0x13493480012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0xae79934934ab8eb8c001a,0x13493480012,0xd25,0xd25,0xae79934934ab9cd14001a,0x13493480012,0x130d,0xd25,0x130d,0x13493480012,0x131d,0xd65,0x131d,0x13493480012,0xd25,0xd25,0x2b2d,0x13493480012,0x271d,0x278d,0x271d,0x13493480012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0xae79934934ab8cd14001a,0x130d,0x13493480012,0x132d,0,0x132d,0x13493480012,0x271d,0x4e79930d30d3493480092,0x271d,0x13493480012,0x2b2d,0xae79934934ab8eb8c001a,0x2b2d,0x13493480012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0x130d,0x271d,0x13493480012,0x138d,0x138d,0x4e71d38d38eb2e71c0106,0x13493480012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded47 : Excluded goal restricted 7 bank47 := by
  apply nodeExcluded (data := codes47) (known := [bank44, bank46]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded44
    · exact excluded46
  · decide +kernel

def bank48 : List (BitVec 64) := [0xaaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes48 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1345,0x4cf3939c7acf3930d30d348d32b2e71c008e,0x1345,0x4dd71345345348d300032,0x271d,0x271d,0x2795,0xacf39348d32b2e71c001a,0xd25,0x2b2d,0xd25,0xacf39348d32b2eb2c001a,0x271d,0x271d,0x278d,0xacf39348d32b3e71c001a,0xd15,0x271d,0xd15,0x4dd71345345348d300032,0x2b2d,0x2b2d,0x2b8d,0xacf39348d32b2eb2c001a,0x130d,0x271d,0x130d,0xacf39348d32b2e71c001a,0x138d,0xae75ab3c7acf3ab8cd15348d32b2e71c004e,0x138d,0x4dd71345345348d300032,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd31,0xd31,0x4cf1d39e54dd5530d30eb8cd1534534400c6,0xacf1eb8cd16b2e71c008a,0xd39,0xd39,0x1345,0xacf39348d3ab2e71c001a,0x1349,0x1349,0x4cf1d39c7acf1d30d30eb8cd16b2e71c00ca,0xacf1eb8cd16b2e71c008a,0xd25,0xd31,0xd25,0xacf39358d32b2e71c001a,0x1349,0x1349,0x4e71d33c7acf1d30d30eb2e71eb8cd14008e,0x4e71d30d30eb2e71c010a,0xd15,0xd31,0xd15,0xacf39368d32b2e71c001a,0xd31,0xd31,0xacf1d33c74e71eb8cd16b2e71d30d30c008e,0xacf1eb8cd16b2e71c008a,0x130d,0x1349,0x130d,0xacf7934934ab2e71c001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0xacf39348d32b2e71c001a,0xd2d,0x1355,0xd2d,0xacf39348d32b2e71c001a,0xd15,0x1345,0xd15,0xacf39348d32b2e71c001a,0xd1d,0x1365,0xd1d,0xacf39348d32b2e71c001a,0x2795,0x2795,0xacf3933ce4e71d348d32b2e71d30d30c001e,0xacf39348d32b2e71c001a,0x130d,0x1345,0x130d,0xacf39348d32b2e71c001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0xacf39348d32b2e71c001a,0xd15,0xd25,0xd15,0xacf39348d32b2e71c001a,0x130d,0xd25,0x130d,0xacf39348d32b2e71c001a,0x131d,0xd65,0x131d,0xacf39348d32b2e71c001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0xd15,0x130d,0xacf39348d32b2e71c001a,0x132d,0xd55,0x132d,0xacf39348d32b2e71c001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded48 : Excluded goal restricted 7 bank48 := by
  apply nodeExcluded (data := codes48) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank49 : List (BitVec 64) := [0x8888888888888888, 0xaaaaaa00aaaaaa00, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes49 : Array Nat := #[0,0,0,0,0,0,0,0,0xd31,0x2791,0xd31,0,0x1345,0x1345,0x1345344000a,0,0xd25,0x1345,0xd25,0,0xd2d,0x1355,0xd2d,0,0x1345,0x1345,0xd55,0,0x1365,0x1365,0x1365364000a,0,0x2791,0x2791,0x132d32c0006,0,0x132d,0x1345,0x132d,0,0x1345,0x1345,0x2b2e71c0006,0,0x271d,0x2791,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x1341340000a,0x278d,0,0xd25,0xd31,0xd25,0,0x4dd51341342b8cd10000e,0x1341340000a,0x1345344000a,0,0xd31,0xd31,0xd55,0,0xd31,0xd31,0x132d32c0006,0,0x132d,0xd71,0x132d,0,0x271d,0xd31,0x271d,0,0x2b2d,0xdb1,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x1345344000a,0,0xd25,0xd25,0xd55,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0x132d,0xd55,0x132d,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38cd3132e71c0016,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded49 : Excluded goal restricted 5 bank49 := by
  apply nodeExcluded (data := codes49) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank50 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a0, 0xaaaaaa00aaaaaa00, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes50 : Array Nat := #[0,0,0,0,0,0,0,0,0x1349,0x2789,0x1349,0,0xd25,0xd25,0x13493480006,0,0xd25,0xd25,0x1345,0,0xd2d,0xd2d,0x1355,0,0x2789,0x2789,0x13493480012,0,0xd25,0xd25,0xd55,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x2789,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2795,0x13493480006,0x2795,0,0x1345,0x1349,0x1345,0,0x1349,0x1349,0x13493480012,0,0xd55,0x1369,0xd55,0,0x2ba9,0x2ba9,0x132d32c0006,0,0x132d,0x1349,0x132d,0,0x271d,0x1349,0x271d,0,0x2b2d,0x2ba9,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1345,0x1345,0xd55,0,0x1365,0x1365,0x1348d1c0012,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1345,0x132d,0,0x1345,0x1345,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0x132d,0xd55,0x132d,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d34934932e71c0016,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded50 : Excluded goal restricted 5 bank50 := by
  apply nodeExcluded (data := codes50) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank51 : List (BitVec 64) := [0xaaaaaa00aaaaaa00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes51 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2795,0x132d32c0082,0x2795,0,0x1345,0x1348d38000a,0x1345,0,0x278d,0x1349348000a,0x278d,0,0xd25,0x1358d30000a,0xd25,0,0xae79934934ab8cd14000e,0x1349348000a,0x13453440022,0,0xd55,0x1368d30000a,0xd55,0,0x4cf3aba8d3130d30c000e,0x2ba8d30000a,0x132d32c0006,0,0x132d,0x1349348000a,0x132d,0,0x271d,0x1348d30000a,0x271d,0,0x2b2d,0x2baa798000a,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d32c0082,0x13453440006,0,0x1345,0x2799,0x1345,0,0,0x1349348000a,0x13453440022,0,0xd25,0x2799,0xd25,0,0x2799,0x2799,0x13453440022,0,0xd55,0x27b9,0xd55,0,0x2799,0x2799,0x132d32c0006,0,0x132d,0x27d9,0x132d,0,0xacf39348d32b2e718000e,0x1348d30000a,0x2b2e71c0006,0,0x271d,0x2799,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0,0xd2d,0x1355,0xd2d,0,0x1345,0x1345,0xd55,0,0x1365,0x1365,0x2b8cd1c000a,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1345,0x132d,0,0x1345,0x1345,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8eb8c000a,0,0xd25,0xd25,0xd55,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0x132d,0xd55,0x132d,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c000e,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded51 : Excluded goal restricted 6 bank51 := by
  apply nodeExcluded (data := codes51) (known := [bank49, bank50]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded49
    · exact excluded50
  · decide +kernel

def bank52 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a0, 0x8888888888888888, 0xffffff00ffffff00, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes52 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x13413400012,0,0xd21,0xd21,0x13413400012,0,0x278d,0x278d,0x13413400012,0,0xd21,0xd21,0xd55,0,0xd21,0xd21,0x132d,0,0x133d,0xd61,0x133d,0,0xd21,0xd21,0x2b2d,0,0x271d,0x278d,0x271d,0,0xd21,0x1341,0xd21,0,0xd2d,0x1355,0xd2d,0,0,0,0,0,0,0,0,0,0x2795,0x2795,0x132d32c0042,0,0x1341,0x1341,0x13413400012,0,0x1341,0x1341,0xd55,0,0x1361,0x1361,0x13613600012,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x13413400012,0x271d,0,0x2b2d,0x13413400012,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0,0,0,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c0026,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded52 : Excluded goal restricted 5 bank52 := by
  apply nodeExcluded (data := codes52) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank53 : List (BitVec 64) := [0xaa00aa00aa00aa00, 0x8888888888888888, 0xffffff00ffffff00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes53 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x1341340000a,0x278d,0,0xd25,0xd31,0xd25,0,0x132d,0xd31,0x132d,0,0x132d,0xd51,0x132d,0,0x271d,0xd31,0x271d,0,0x2b2d,0xdb1,0x2b2d,0,0xd31,0x1341,0xd31,0,0x1365,0x1365,0x1365364000a,0,0,0,0,0,0,0,0,0,0x2791,0x2791,0x132d32c0042,0,0x1341,0x1341,0x2b8cd1c000a,0,0xd25,0x1341,0xd25,0,0xd2d,0x1351,0xd2d,0,0x2791,0x2791,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2791,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x13413400012,0x271d,0,0x2b2d,0x2b8cd30000a,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8cd30000a,0,0xd25,0xd25,0x2b9cd10000a,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c0026,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded53 : Excluded goal restricted 5 bank53 := by
  apply nodeExcluded (data := codes53) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank54 : List (BitVec 64) := [0x8888888888888888, 0xffffff00ffffff00, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes54 : Array Nat := #[0,0,0,0,0,0,0,0,0x2795,0x2795,0x132d32c0082,0,0x1345,0x1345,0x1345344000a,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0,0xd2d,0x1355,0xd2d,0,0x1345,0x1345,0xd55,0,0x1365,0x1365,0x1365364000a,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1345,0x132d,0,0x1345,0x1345,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x1345344000a,0x271d,0,0x2b2d,0x1345344000a,0x2b2d,0,0,0,0,0,0,0,0,0,0,0x1345344000a,0x1345344000a,0,0xd31,0xd31,0x1345344000a,0,0,0,0,0,0,0,0,0,0,0x1341340000a,0x1345344000a,0,0xd25,0xd31,0xd25,0,0,0x1341340000a,0x1345344000a,0,0xd31,0xd31,0xd55,0,0xd31,0xd31,0x132d32c0006,0,0x132d,0xd71,0x132d,0,0xd31,0xd31,0x2b2e71c0006,0,0x271d,0xdb1,0x271d,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x1345344000a,0,0xd25,0xd25,0x1345344000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x1345344000a,0,0xd25,0xd25,0xd55,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0,0,0,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c0016,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded54 : Excluded goal restricted 6 bank54 := by
  apply nodeExcluded (data := codes54) (known := [bank10, bank52, bank53]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact excluded10
    · exact excluded52
    · exact excluded53
  · decide +kernel

def bank55 : List (BitVec 64) := [0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xffffff00ffffff00, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes55 : Array Nat := #[0,0,0,0,0,0,0,0,0xd21,0x1341,0xd21,0,0xd2d,0x1355,0xd2d,0,0x2795,0x2795,0x132d32c0042,0,0x1341,0x1341,0x1341340000a,0,0x1341,0x1341,0xd55,0,0x1361,0x1361,0x1361360000a,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x1341340000a,0,0xd21,0xd21,0x1341340000a,0,0x278d,0x278d,0x1341340000a,0,0xd21,0xd21,0xd55,0,0xd21,0xd21,0x132d,0,0x133d,0xd61,0x133d,0,0xd21,0xd21,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x1341340000a,0x271d,0,0x2b2d,0x1341340000a,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0,0,0,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c0026,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded55 : Excluded goal restricted 5 bank55 := by
  apply nodeExcluded (data := codes55) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank56 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a0, 0xffffff00ffffff00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes56 : Array Nat := #[0,0,0,0,0,0,0,0,0x278d,0x278d,0x13493480012,0,0xd25,0xd25,0x13493480012,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x1345,0,0xd2d,0xd2d,0x1355,0,0x278d,0x278d,0x2b8eb8c0012,0,0xd25,0xd25,0xd55,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x13493480012,0x271d,0,0x2b2d,0x13493480012,0x2b2d,0,0,0,0,0,0,0,0,0,0,0x13493480006,0x13453440022,0,0x1349,0x1349,0x13493480012,0,0,0,0,0,0,0,0,0,0,0x13493480006,0x13453440006,0,0x1345,0x1349,0x1345,0,0x1349,0x1349,0x13493480022,0,0xd55,0x1369,0xd55,0,0x2ba9,0x2ba9,0x132d32c0006,0,0x132d,0x1349,0x132d,0,0x1349,0x1349,0x2b2e71c0006,0,0x271d,0x2ba9,0x271d,0,0,0,0,0,0,0,0,0,0x2795,0x2795,0x13493480012,0,0x1345,0x1345,0x13493480012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1345,0x1345,0xd55,0,0x1365,0x1365,0x2b8cd1c0012,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1345,0x132d,0,0x1345,0x1345,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0,0,0,0,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c0016,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded56 : Excluded goal restricted 6 bank56 := by
  apply nodeExcluded (data := codes56) (known := [bank24, bank55]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded24
    · exact excluded55
  · decide +kernel

def bank57 : List (BitVec 64) := [0x8888888888888888, 0xaa00aa00aa00aa00, 0xffffff00ffffff00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes57 : Array Nat := #[0,0,0,0,0,0,0,0,0xd31,0x1341,0xd31,0,0x1365,0x1365,0x1365364000a,0,0x2791,0x2791,0x132d32c0042,0,0x1341,0x1341,0x1341340000a,0,0xd25,0x1341,0xd25,0,0xd2d,0x1351,0xd2d,0,0x2791,0x2791,0x132d32c0006,0,0x132d,0x1341,0x132d,0,0x1341,0x1341,0x2b2e71c0006,0,0x271d,0x2791,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x1341340000a,0x278d,0,0xd25,0xd31,0xd25,0,0x132d,0xd31,0x132d,0,0x132d,0xd51,0x132d,0,0x271d,0xd31,0x271d,0,0x2b2d,0xdb1,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x1341340000a,0x271d,0,0x2b2d,0x1341340000a,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x1341340000a,0,0xd25,0xd25,0x1341340000a,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c0026,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded57 : Excluded goal restricted 5 bank57 := by
  apply nodeExcluded (data := codes57) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank58 : List (BitVec 64) := [0xaa00aa00aa00aa00, 0xffffff00ffffff00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes58 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1345,0xd55,0x1345,0,0x1365,0x2b8cd1c000a,0x1365,0,0x278d,0x2b8eb8c000a,0x278d,0,0xd25,0xd55,0xd25,0,0x132d,0xd55,0x132d,0,0x132d,0xd55,0x132d,0,0x271d,0xd55,0x271d,0,0x2b2d,0xdd5,0x2b2d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x13493480012,0x271d,0,0x2b2d,0x2b8cd54000a,0x2b2d,0,0,0,0,0,0,0,0,0,0x2799,0x2799,0x13453440022,0,0x1349,0x1349,0x2b8cd14000a,0,0,0,0,0,0,0,0,0,0,0x13493480006,0x13453440006,0,0x1345,0x1349,0x1345,0,0x1349,0x1349,0x13493480022,0,0xd25,0x1359,0xd25,0,0x2799,0x2799,0x132d32c0006,0,0x132d,0x1349,0x132d,0,0x1349,0x1349,0x2b2e71c0006,0,0x271d,0x2799,0x271d,0,0,0,0,0,0,0,0,0,0x2795,0x2795,0x13493480012,0,0x1345,0x1345,0x2b8cd1c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0,0xd2d,0x1355,0xd2d,0,0x2795,0x2795,0x132d32c0006,0,0x132d,0x1345,0x132d,0,0x1345,0x1345,0x2b2e71c0006,0,0x271d,0x2795,0x271d,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8cd54000a,0,0xd25,0xd25,0x2b9cd14000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x132d,0,0x133d,0xd65,0x133d,0,0xd25,0xd25,0x2b2d,0,0x271d,0x278d,0x271d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0,0x4e71d38d38d32e71c0016,0x132d32c0006,0x2b2e71c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded58 : Excluded goal restricted 6 bank58 := by
  apply nodeExcluded (data := codes58) (known := [bank57]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded57
  · decide +kernel

def bank59 : List (BitVec 64) := [0xffffff00ffffff00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes59 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x4dd71345345348d30001a,0x271d,0x1348d300012,0x2b2d,0x4dd71345345348d30001a,0x2b2d,0x1348d300012,0x2799,0x2799,0,0x13453440022,0xd31,0xd31,0x4dd71345345348d30001a,0x1348d300012,0,0,0,0,0,0,0,0,0xd31,0xd31,0,0x132d32c0102,0xd39,0xd39,0x1345,0x1348d380012,0x1349,0x1349,0,0x13493480012,0xd25,0xd31,0xd25,0x1358d300012,0x1349,0x1349,0,0x13493480012,0xd31,0xd31,0xd55,0x1368d300012,0xd31,0xd31,0x4cf3aba8d3132d32c0016,0x2ba8d300012,0x132d,0x1349,0x132d,0x13493480012,0xd31,0xd31,0xacf39348d32b2e71c0016,0x1348d300012,0x271d,0x2799,0x271d,0x2baa7980012,0x2795,0x2795,0x4cf3932d32d348d30008a,0x1348d300012,0x1345,0x1345,0x4dd71345345348d30001a,0x1348d300012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0x1348d300012,0xd2d,0x1355,0xd2d,0x1348d300012,0x1345,0x1345,0xd55,0x1348d300012,0x1365,0x1365,0xae799348d32b8cd1c001a,0x1348d300012,0x2795,0x2795,0x4cf39348d3132d32c0016,0x1348d300012,0x132d,0x1345,0x132d,0x1348d300012,0x1345,0x1345,0xacf39348d32b2e71c0016,0x1348d300012,0x271d,0x2795,0x271d,0x1348d300012,0x278d,0x278d,0x4dd71345345348d30001a,0x1348d300012,0xd25,0xd25,0x4dd71345345348d30001a,0x1348d300012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0xae799348d32b8eb8c001a,0x1348d300012,0xd25,0xd25,0xd55,0x1348d300012,0xd25,0xd25,0x132d,0x1348d300012,0x133d,0xd65,0x133d,0x1348d300012,0xd25,0xd25,0x2b2d,0x1348d300012,0x271d,0x278d,0x271d,0x1348d300012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x132d,0xd55,0x132d,0x1348d300012,0,0,0,0,0x271d,0xd55,0x271d,0x1348d300012,0x2b2d,0xdd5,0x2b2d,0x1348d300012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x271d,0x132d,0x271d,0x1348d300012,0x4e75933ce4e71d348d3138d38d32e71c001e,0x4cf39348d3132d32c0016,0xacf39348d32b2e71c0016,0x1348d300012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded59 : Excluded goal restricted 7 bank59 := by
  apply nodeExcluded (data := codes59) (known := [bank51, bank54, bank56, bank58]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact excluded51
    · exact excluded54
    · exact excluded56
    · exact excluded58
  · decide +kernel

def bank60 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaa0000, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes60 : Array Nat := #[0,0,0,0,0,0,0,0,0xd21,0xd21,0x2b29,0x2b2ab280012,0x271d,0xd65,0x271d,0x2b3e71c0012,0xd21,0xd21,0x1345,0x2b2a71c0012,0xd29,0xd29,0x1355,0x2b2a71c0012,0x278d,0x278d,0x2b8d,0x2b2a71c0012,0xd15,0xd21,0xd15,0x2b2a71c0012,0xd21,0xd21,0x138d,0x2b2a71c0012,0xd61,0xd61,0x139d,0x2b2a71c0012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xacf1eb8cd16b2a71c0026,0x4dd56b8cd153453440026,0x2b8cd140042,0x271d,0x271d,0x1345,0x2b2a71c0012,0xd15,0x271d,0xd15,0x134a71c0012,0x2b29,0x2b29,0xd55,0x2b2ab280012,0x271d,0x271d,0x4e71eb2a71d38d38c0016,0x2b2a71c0012,0x1349,0x1349,0x138d,0x13493480012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0x1345,0xd15,0x2b2a71c0012,0xd1d,0x1365,0xd1d,0x2b2a71c0012,0x2755,0x2755,0x4e71eb2a71d38d38c0016,0x2b2a71c0012,0x1345,0x1345,0x138d,0x2b2a71c0012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x2b2a71c0012,0xd55,0xd55,0x4e71d32a71d38d38c0016,0x2b2a71c0012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded60 : Excluded goal restricted 5 bank60 := by
  apply nodeExcluded (data := codes60) (known := [bank1]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded1
  · decide +kernel

def bank61 : List (BitVec 64) := [0xaa00aa00aa00aa00, 0xaaaaaaaaaaaa0000, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes61 : Array Nat := #[0,0,0,0,0,0,0,0,0xd11,0xd11,0x2719,0x134a7180012,0x2b2d,0xd55,0x2b2d,0x2b8cd54000a,0xd11,0xd11,0x1345,0x2b2e7180012,0xd19,0xd19,0x1365,0x2b8cd18000a,0x278d,0x2b8d,0x278d,0x2b8eb8c000a,0xd11,0xd11,0xd25,0x2b9cd10000a,0xd11,0xd11,0x138d,0x2b8cd10000a,0xd51,0xd51,0x4e71932e71938d38c0016,0x2b2e7180012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xacf1ab8cd12b2e718000e,0x4dd56b8cd11345344000e,0x2b8cd10000a,0x2719,0x2719,0x1345,0x2b8cd10000a,0xd25,0x2b2d,0xd25,0x2b8cd10000a,0x2719,0x2719,0xd65,0x2b8cd10000a,0x2719,0x2719,0x4e71ab2e71938d38c0016,0x2b8cd10000a,0x1349,0x1349,0x138d,0x2b8cd10000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0x2b8cd10000a,0xd2d,0x1355,0xd2d,0x2b8cd10000a,0x2755,0x2755,0x4e71ab2e71938d38c0016,0x2b8cd10000a,0x1345,0x1345,0x138d,0x2b8cd10000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x138d,0x2b8cd10000a,0xd65,0xd65,0x139d,0x2b8cd10000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded61 : Excluded goal restricted 5 bank61 := by
  apply nodeExcluded (data := codes61) (known := [bank5]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded5
  · decide +kernel

def bank62 : List (BitVec 64) := [0xaaaaaaaaaaaa0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes62 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xacf1eb8cd16b2e71c0046,0x4dd56b8cd153453440046,0x2b8cd140082,0x271d,0x271d,0x1345,0x2b2e71c000a,0xd25,0x2b2d,0xd25,0x2b2eb2c000a,0x271d,0x271d,0xd65,0x2b3e71c000a,0xd15,0x271d,0xd15,0x13453440022,0x2b2d,0x2b2d,0xd55,0x2b2eb2c000a,0x271d,0x271d,0x4e71eb2e71d38d38c000e,0x2b2e71c000a,0x138d,0xacf39348d32b2e71c000e,0x138d,0x13453440022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd31,0xd31,0x4dd56b8cd153453440046,0x2b2e71c000a,0xd39,0xd39,0x1345,0x2b2e71c000a,0,0xacf1eb8cd16b2a71c004a,0xacf1eb8cd16b2e71c004a,0x2b2e71c000a,0xd25,0xd31,0xd25,0x2b2e71c000a,0,0x4e71938d38eb2e718008a,0xacf1eb2e71eb8cd14000e,0x2b2e71c000a,0xd15,0xd31,0xd15,0x2b2e71c000a,0xd31,0xd31,0x4e71eb2e71d38d38c000e,0x2b2e71c000a,0xd71,0xd71,0x138d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0x2b2e71c000a,0xd2d,0x1355,0xd2d,0x2b2e71c000a,0xd15,0x1345,0xd15,0x2b2e71c000a,0xd1d,0x1365,0xd1d,0x2b2e71c000a,0x2755,0x2755,0x4e71eb2e71d38d38c000e,0x2b2e71c000a,0x1345,0x1345,0x138d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0x2b2e71c000a,0xd15,0xd25,0xd15,0x2b2e71c000a,0xd25,0xd25,0x138d,0x2b2e71c000a,0xd65,0xd65,0x139d,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x2b2e71c000a,0xd55,0xd55,0x4e71d32e71d38d38c000e,0x2b2e71c000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded62 : Excluded goal restricted 6 bank62 := by
  apply nodeExcluded (data := codes62) (known := [bank16, bank60, bank61]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact excluded16
    · exact excluded60
    · exact excluded61
  · decide +kernel

def bank63 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a0, 0x8888888888888888, 0xffffffffffff0000, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes63 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd21,0xd21,0x2b2d,0x13413400012,0x271d,0xd61,0x271d,0x13413400012,0x278d,0x278d,0x2b8d,0x13413400012,0xd15,0xd21,0xd15,0x13413400012,0xd21,0xd21,0x138d,0x13413400012,0xd61,0xd61,0x139d,0x13413400012,0xd21,0x1341,0xd21,0x13413400012,0xd2d,0x1355,0xd2d,0x13553540012,0,0,0,0,0,0,0,0,0,0x4dd56b8cd153413400026,0xacf1eb8cd16b2e71c0026,0x2b8cd140042,0x271d,0x1341,0x271d,0x13413400012,0xd15,0x1341,0xd15,0x13413400012,0xd1d,0x1361,0xd1d,0x13613600012,0x2755,0x2755,0x4e756b6275538d38c0016,0x2b627540012,0x1341,0x1341,0x138d,0x13413400012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x271d,0x13413400012,0x2b2d,0xd55,0x2b2d,0x13413400012,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x13413400012,0xd55,0xd55,0x4e75534134138d38c0016,0x13413400012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded63 : Excluded goal restricted 5 bank63 := by
  apply nodeExcluded (data := codes63) (known := [bank1]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded1
  · decide +kernel

def bank64 : List (BitVec 64) := [0xaa00aa00aa00aa00, 0x8888888888888888, 0xffffffffffff0000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes64 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd11,0xd11,0x271d,0x13413400012,0x2b2d,0xd51,0x2b2d,0x2b8cd50000a,0x278d,0x2b8d,0x278d,0x2b8eb8c000a,0xd11,0xd11,0xd25,0x2b9cd10000a,0xd11,0xd11,0x138d,0x2b8cd10000a,0xd51,0xd51,0x4e75134134138d38c0016,0x13413400012,0xd11,0x1341,0xd11,0x13413400012,0xd1d,0x1365,0xd1d,0x2b8cd1c000a,0,0,0,0,0,0,0,0,0,0x4dd52b8cd11341340000e,0xacf1eb8cd12b2e71c000e,0x2b8cd10000a,0x271d,0x1341,0x271d,0x2b8cd10000a,0xd25,0x1341,0xd25,0x2b8cd10000a,0xd2d,0x1351,0xd2d,0x2b8cd10000a,0x2751,0x2751,0x4e752b6675138d38c0016,0x2b8cd10000a,0x1341,0x1341,0x138d,0x2b8cd10000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x2b2d,0x2b8cd10000a,0x271d,0xd65,0x271d,0x2b8cd10000a,0,0,0,0,0,0,0,0,0xd25,0xd25,0x138d,0x2b8cd10000a,0xd65,0xd65,0x139d,0x2b8cd10000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded64 : Excluded goal restricted 5 bank64 := by
  apply nodeExcluded (data := codes64) (known := [bank5]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded5
  · decide +kernel

def bank65 : List (BitVec 64) := [0x8888888888888888, 0xffffffffffff0000, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes65 : Array Nat := #[0,0,0,0,0,0,0,0,0,0x4dd56b8cd153453440046,0xacf1eb8cd16b2e71c0046,0x2b8cd140082,0x271d,0x1345,0x271d,0x1345344000a,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0x1345344000a,0xd2d,0x1355,0xd2d,0x1355354000a,0xd15,0x1345,0xd15,0x1345344000a,0xd1d,0x1365,0xd1d,0x1365364000a,0x2755,0x2755,0x4e756b6675538d38c000e,0x2b66754000a,0x1345,0x1345,0x138d,0x1345344000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd31,0xd31,0xacf1eb8cd16b2e71c0046,0x1345344000a,0x271d,0xd71,0x271d,0x1345344000a,0,0,0,0,0,0,0,0,0,0x4dd56b8cd15341340004a,0x4dd56b8cd15345344004a,0x1345344000a,0xd25,0xd31,0xd25,0x1345344000a,0,0x4e75138d38d341340008a,0x4dd55345346b8cd14000e,0x1345344000a,0xd15,0xd31,0xd15,0x1345344000a,0xd31,0xd31,0x4e75534534538d38c000e,0x1345344000a,0xd71,0xd71,0x138d,0x1345344000a,0,0,0,0,0,0,0,0,0xd25,0xd25,0x2b2d,0x1345344000a,0x271d,0xd65,0x271d,0x1345344000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0x1345344000a,0xd15,0xd25,0xd15,0x1345344000a,0xd25,0xd25,0x138d,0x1345344000a,0xd65,0xd65,0x139d,0x1345344000a,0,0,0,0,0,0,0,0,0xd15,0xd15,0x271d,0x1345344000a,0x2b2d,0xd55,0x2b2d,0x1345344000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x1345344000a,0xd55,0xd55,0x4e75534534538d38c000e,0x1345344000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded65 : Excluded goal restricted 6 bank65 := by
  apply nodeExcluded (data := codes65) (known := [bank16, bank63, bank64]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact excluded16
    · exact excluded63
    · exact excluded64
  · decide +kernel

def bank66 : List (BitVec 64) := [0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xffffffffffff0000, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes66 : Array Nat := #[0,0,0,0,0,0,0,0,0xd21,0x1341,0xd21,0x1341340000a,0xd2d,0x1355,0xd2d,0x1355354000a,0,0x4dd56b8cd153413400026,0xacf1eb8cd16b2e71c0026,0x2b8cd140042,0x271d,0x1341,0x271d,0x1341340000a,0xd15,0x1341,0xd15,0x1341340000a,0xd1d,0x1361,0xd1d,0x1361360000a,0x2755,0x2755,0x4e756b6275538d38c000e,0x2b62754000a,0x1341,0x1341,0x138d,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd21,0xd21,0x2b2d,0x1341340000a,0x271d,0xd61,0x271d,0x1341340000a,0x278d,0x278d,0x2b8d,0x1341340000a,0xd15,0xd21,0xd15,0x1341340000a,0xd21,0xd21,0x138d,0x1341340000a,0xd61,0xd61,0x139d,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x271d,0x1341340000a,0x2b2d,0xd55,0x2b2d,0x1341340000a,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x1341340000a,0xd55,0xd55,0x4e75534134138d38c000e,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded66 : Excluded goal restricted 5 bank66 := by
  apply nodeExcluded (data := codes66) (known := [bank1]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded1
  · decide +kernel

def bank67 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a0, 0xffffffffffff0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes67 : Array Nat := #[0,0,0,0,0,0,0,0,0xd25,0xd25,0x2b2d,0x2b2eb2c0012,0x271d,0xd65,0x271d,0x2b3e71c0012,0,0,0,0,0,0,0,0,0xd25,0xd25,0x1345,0x2b2e71c0012,0xd2d,0xd2d,0x1355,0x2b2e71c0012,0x278d,0x278d,0x2b8d,0x2b2e71c0012,0xd15,0xd25,0xd15,0x2b2e71c0012,0xd25,0xd25,0x138d,0x2b2e71c0012,0xd65,0xd65,0x139d,0x2b2e71c0012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4dd56b8cd153453440062,0xacf1eb8cd16b2e71c0046,0x13453440042,0x271d,0x1349,0x271d,0x2b2e71c0012,0,0,0,0,0,0,0,0,0,0xacf1eb8cd16b2e71c0052,0x4dd56b8cd153453440046,0x2b2e71c0012,0x1345,0x1349,0x1345,0x2b2e71c0012,0x1349,0x1349,0xacf1eb2e71eb8cd140016,0x2b2e71c0012,0xd15,0x1369,0xd15,0x2b2e71c0012,0x2b69,0x2b69,0x4e71eb2e71d38d38c0016,0x2b2e71c0012,0x1349,0x1349,0x138d,0x2b2e71c0012,0,0,0,0,0,0,0,0,0,0x4dd56b8cd153453440046,0xacf1eb8cd16b2e71c0046,0x13493480022,0x271d,0x1345,0x271d,0x2b2e71c0012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0x1345,0xd15,0x2b2e71c0012,0xd1d,0x1365,0xd1d,0x2b2e71c0012,0x2755,0x2755,0x4e71eb2e71d38d38c0016,0x2b2e71c0012,0x1345,0x1345,0x138d,0x2b2e71c0012,0,0,0,0,0,0,0,0,0xd15,0xd15,0x271d,0x13493480022,0x2b2d,0xd55,0x2b2d,0x2b2eb2c0012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x2b2e71c0012,0xd55,0xd55,0x4e71d32e71d38d38c0016,0x2b2e71c0012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded67 : Excluded goal restricted 6 bank67 := by
  apply nodeExcluded (data := codes67) (known := [bank27, bank66, bank30]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact excluded27
    · exact excluded66
    · exact excluded30
  · decide +kernel

def bank68 : List (BitVec 64) := [0x8888888888888888, 0xaa00aa00aa00aa00, 0xffffffffffff0000, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes68 : Array Nat := #[0,0,0,0,0,0,0,0,0xd11,0x1341,0xd11,0x1341340000a,0xd1d,0x1365,0xd1d,0x1365364000a,0,0x4dd52b8cd11341340000e,0xacf1eb8cd12b2e71c0016,0x2b8cd100012,0x271d,0x1341,0x271d,0x1341340000a,0xd25,0x1341,0xd25,0x1341340000a,0xd2d,0x1351,0xd2d,0x1351350000a,0x2751,0x2751,0x4e752b6675138d38c000e,0x2b66750000a,0x1341,0x1341,0x138d,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd11,0xd11,0x271d,0x1341340000a,0x2b2d,0xd51,0x2b2d,0x1341340000a,0x278d,0x2b8d,0x278d,0x1341340000a,0xd11,0xd11,0xd25,0x1341340000a,0xd11,0xd11,0x138d,0x1341340000a,0xd51,0xd51,0x4e75134134138d38c000e,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x2b2d,0x1341340000a,0x271d,0xd65,0x271d,0x1341340000a,0,0,0,0,0,0,0,0,0xd25,0xd25,0x138d,0x1341340000a,0xd65,0xd65,0x139d,0x1341340000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded68 : Excluded goal restricted 5 bank68 := by
  apply nodeExcluded (data := codes68) (known := [bank5]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded5
  · decide +kernel

def bank69 : List (BitVec 64) := [0xaa00aa00aa00aa00, 0xffffffffffff0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes69 : Array Nat := #[0,0,0,0,0,0,0,0,0xd15,0xd15,0x271d,0x13493480022,0x2b2d,0xd55,0x2b2d,0x2b8cd54000a,0,0,0,0,0,0,0,0,0xd15,0xd15,0x1345,0x2b2e71c0012,0xd1d,0xd1d,0x1365,0x2b8cd1c000a,0x278d,0x2b8d,0x278d,0x2b8eb8c000a,0xd15,0xd15,0xd25,0x2b9cd14000a,0xd15,0xd15,0x138d,0x2b8cd14000a,0xd55,0xd55,0x4e71d32e71d38d38c0016,0x2b2e71c0012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xae75ab8cd11349348000e,0xacf1eb8cd16b2e71c000e,0x2b8cd14000a,0x271d,0x1349,0x271d,0x2b8cd14000a,0,0,0,0,0,0,0,0,0,0xae75ab8cd11349348000e,0x4dd56b8cd15345344000e,0x2b8cd14000a,0x1345,0x1349,0x1345,0x2b8cd14000a,0x1349,0x1349,0xacf1eb2e71eb8cd14001a,0x2b8cd14000a,0xd25,0x1359,0xd25,0x2b8cd14000a,0x2759,0x2759,0x4e71eb2e71d38d38c0016,0x2b8cd14000a,0x1349,0x1349,0x138d,0x2b8cd14000a,0,0,0,0,0,0,0,0,0,0x4dd56b8cd15345344000e,0xacf1eb8cd16b2e71c000e,0x2b8cd14000a,0x271d,0x1345,0x271d,0x2b8cd14000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0x2b8cd14000a,0xd2d,0x1355,0xd2d,0x2b8cd14000a,0x2755,0x2755,0x4e71eb2e71d38d38c0016,0x2b8cd14000a,0x1345,0x1345,0x138d,0x2b8cd14000a,0,0,0,0,0,0,0,0,0xd25,0xd25,0x2b2d,0x2b8cd14000a,0x271d,0xd65,0x271d,0x2b8cd14000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x138d,0x2b8cd14000a,0xd65,0xd65,0x139d,0x2b8cd14000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded69 : Excluded goal restricted 6 bank69 := by
  apply nodeExcluded (data := codes69) (known := [bank38, bank68, bank40]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact excluded38
    · exact excluded68
    · exact excluded40
  · decide +kernel

def bank70 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a0, 0x8888888888880000, 0xcccccccccccc0000, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes70 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd21,0xd21,0x2b22b200012,0,0xd69,0xd69,0x2b367140012,0,0x278d,0x278d,0x2b8d,0,0xd15,0xd21,0xd15,0,0xd21,0xd21,0x138d,0,0xd61,0xd61,0x139d,0,0xd21,0x1349,0xd21,0,0x278d,0x13493480006,0x278d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0x1349,0xd15,0,0x1369,0x1369,0x2b8d,0,0x2b69,0x2b69,0x138d38c0006,0,0x1349,0x1349,0x138d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0x13427140012,0xd15,0,0x2b8d,0x2b22b200012,0x2b8d,0,0x4e716b2271538d38c0016,0x2b227140012,0x138d38c0006,0,0x138d,0x13413400012,0x138d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0,0xd55,0xd55,0x138d38c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded70 : Excluded goal restricted 4 bank70 := by
  apply nodeExcluded (data := codes70) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank71 : List (BitVec 64) := [0x8888888888880000, 0xcccccccccccc0000, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes71 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x2b26b24000a,0xd25,0,0x278d,0x2b36714000a,0x278d,0,0xd15,0x1346714000a,0xd15,0,0x2b8d,0x2b26b24000a,0x2b8d,0,0x4e716b2671538d38c000e,0x2b26714000a,0x138d38c0006,0,0x138d,0x1345344000a,0x138d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x2b26b24000a,0xd25,0,0x278d,0x2b36714000a,0x278d,0,0xd15,0x1346714000a,0xd15,0,0x2b8d,0x2b26b24000a,0x2b8d,0,0x4e716b2671538d38c000e,0x2b26714000a,0x138d38c0006,0,0x138d,0x1345344000a,0x138d,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd79,0xd79,0x2b26714000a,0,0,0,0,0,0,0,0,0,0,0x1349348000a,0x2b8cd140042,0,0xd25,0xd31,0xd25,0,0xae75934934ab8cd10000e,0x1349348000a,0x2b8cd140006,0,0xd15,0xd31,0xd15,0,0xd31,0xd31,0x138d38c0006,0,0xd71,0xd71,0x138d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0,0xd15,0xd25,0xd15,0,0xd25,0xd25,0x138d,0,0xd65,0xd65,0x139d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0,0xd55,0xd55,0x138d38c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded71 : Excluded goal restricted 5 bank71 := by
  apply nodeExcluded (data := codes71) (known := [bank70]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded70
  · decide +kernel

def bank72 : List (BitVec 64) := [0x8888888888880000, 0xa0a0a0a0a0a0a0a0, 0xcccccccccccc0000, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes72 : Array Nat := #[0,0,0,0,0,0,0,0,0xd21,0x1349,0xd21,0,0x278d,0x13493480006,0x278d,0,0,0,0,0,0,0,0,0,0xd15,0x1349,0xd15,0,0x1369,0x1369,0x2b8d,0,0x2b69,0x2b69,0x138d38c0006,0,0x1349,0x1349,0x138d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd21,0xd21,0x2b22b20000a,0,0xd69,0xd69,0x2b36714000a,0,0x278d,0x278d,0x2b8d,0,0xd15,0xd21,0xd15,0,0xd21,0xd21,0x138d,0,0xd61,0xd61,0x139d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0x1342714000a,0xd15,0,0x2b8d,0x2b22b20000a,0x2b8d,0,0x4e716b2271538d38c000e,0x2b22714000a,0x138d38c0006,0,0x138d,0x1341340000a,0x138d,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0,0xd55,0xd55,0x138d38c0006,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded72 : Excluded goal restricted 4 bank72 := by
  apply nodeExcluded (data := codes72) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank73 : List (BitVec 64) := [0xa0a0a0a0a0a0a0a0, 0xcccccccccccc0000, 0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes73 : Array Nat := #[0,0,0,0,0,0,0,0,0xd25,0xd25,0x2b25,0x2b26b240012,0x2715,0x278d,0x2715,0x2b367140012,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0x2b267140012,0xd15,0xd25,0xd15,0x2b267140012,0xd25,0xd25,0x138d,0x2b267140012,0xd65,0xd65,0x139d,0x2b267140012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0x2715,0xd15,0x13467140012,0x2b25,0x2b25,0x2b8d,0x2b26b240012,0x2715,0x2715,0x4e716b2671538d38c0016,0x2b267140012,0x1345,0x1345,0x138d,0x13453440012,0,0,0,0,0,0,0,0,0,0,0xacd16b8cd16b267140026,0x2b8cd140042,0x2715,0x1349,0x2715,0x2b267140012,0,0,0,0,0,0,0,0,0x1349,0x1349,0xacd16b26716b8cd140016,0x2b267140012,0xd15,0x1369,0xd15,0x2b267140012,0x2b69,0x2b69,0x4e716b2671538d38c0016,0x2b267140012,0x1349,0x1349,0x138d,0x2b267140012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0x2b267140012,0xd55,0xd55,0x4e71532671538d38c0016,0x2b267140012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded73 : Excluded goal restricted 5 bank73 := by
  apply nodeExcluded (data := codes73) (known := [bank1, bank72]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded1
    · exact excluded72
  · decide +kernel

def bank74 : List (BitVec 64) := [0xaa00aa00aa00aa00, 0xcccccccccccc0000, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes74 : Array Nat := #[0,0,0,0,0,0,0,0,0xd15,0xd15,0x2715,0x13467140012,0x2b25,0x2b8d,0x2b25,0x2b8eb8c000a,0,0,0,0,0,0,0,0,0x278d,0x2b8d,0x278d,0x2b8eb8c000a,0xd15,0xd15,0xd25,0x2b9cd14000a,0xd15,0xd15,0x138d,0x2b8cd14000a,0xd55,0xd55,0x4e71532671538d38c0016,0x2b267140012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x2b25,0xd25,0x2b8cd14000a,0x2715,0x2715,0x278d,0x2b8cd14000a,0x2715,0x2715,0x4e716b2671538d38c0016,0x2b8cd14000a,0x1345,0x1345,0x138d,0x2b8cd14000a,0,0,0,0,0,0,0,0,0,0xae75ab8cd11349348000e,0xacd16b8cd16b26714000e,0x2b8cd14000a,0x2715,0x1349,0x2715,0x2b8cd14000a,0,0,0,0,0,0,0,0,0x1349,0x1349,0xacd16b26716b8cd14001a,0x2b8cd14000a,0xd25,0x1359,0xd25,0x2b8cd14000a,0x2759,0x2759,0x4e716b2671538d38c0016,0x2b8cd14000a,0x1349,0x1349,0x138d,0x2b8cd14000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0xd25,0x138d,0x2b8cd14000a,0xd65,0xd65,0x139d,0x2b8cd14000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded74 : Excluded goal restricted 5 bank74 := by
  apply nodeExcluded (data := codes74) (known := [bank5]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    exact excluded5
  · decide +kernel

def bank75 : List (BitVec 64) := [0xcccccccccccc0000, 0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes75 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x2b25,0xd25,0xacd31348d32b26b24001a,0x2715,0x2715,0x278d,0xacd31348d32b36714001a,0xd15,0x2715,0xd15,0x4dd71348d31346714001a,0x2b25,0x2b25,0x2b8d,0xacd31348d32b26b24001a,0x2715,0x2715,0xacd3139d64e715348d32b2671538d38c001e,0xacd31348d32b26714001a,0x1345,0x1345,0x138d,0x4dd71348d31345344001a,0xd31,0xd31,0,0,0x2715,0x1349,0x2715,0xacd7934934ab26714001a,0,0,0,0,0,0,0,0,0x1349,0x1349,0,0xacd16b8cd16b26714004a,0xd25,0xd31,0xd25,0xacd31358d32b26714001a,0x1349,0x1349,0,0x4e71538d38eb26714008a,0xd15,0xd31,0xd15,0xacd31368d32b26714001a,0xd31,0xd31,0xacd3139d64e716b68d32b2671538d38c001e,0xacd32b68d32b26714001a,0x1349,0x1349,0x138d,0xacd7134934ab26714001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0xacd31348d32b26714001a,0xd15,0xd25,0xd15,0xacd31348d32b26714001a,0xd25,0xd25,0x138d,0xacd31348d32b26714001a,0xd65,0xd65,0x139d,0xacd31348d32b26714001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0xacd31348d32b26714001a,0xd55,0xd55,0x4cd3139d64e715348d3132671538d38c001e,0xacd31348d32b26714001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded75 : Excluded goal restricted 6 bank75 := by
  apply nodeExcluded (data := codes75) (known := [bank16, bank71, bank73, bank74]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact excluded16
    · exact excluded71
    · exact excluded73
    · exact excluded74
  · decide +kernel

def bank76 : List (BitVec 64) := [0xffffffffffff0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes76 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd31,0xd31,0,0x4dd56b8cd1534534400a2,0x271d,0x1349,0x271d,0xacf7934934ab2e71c001a,0,0,0,0,0,0,0,0,0xd31,0xd31,0,0xacf1eb8cd16b2e71c008a,0xd39,0xd39,0x1345,0xacf39348d3ab2e71c001a,0x1349,0x1349,0,0xacf1eb8cd16b2e71c008a,0xd25,0xd31,0xd25,0xacf39358d32b2e71c001a,0x1349,0x1349,0,0x4e71d38d38eb2e71c010a,0xd15,0xd31,0xd15,0xacf39368d32b2e71c001a,0xd31,0xd31,0xacf3939d64e71eb68d32b2e71d38d38c001e,0xacf3ab68d32b2e71c001a,0x1349,0x1349,0x138d,0xacf7934934ab2e71c001a,0,0xae75937554dd72b8cd15348d313453440056,0xae75ab3c7acf3ab8cd15348d32b2e71c004e,0xae75ab8cd15348d300092,0x271d,0x1345,0x271d,0xacf39348d32b2e71c001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0xacf39348d32b2e71c001a,0xd2d,0x1355,0xd2d,0xacf39348d32b2e71c001a,0xd15,0x1345,0xd15,0xacf39348d32b2e71c001a,0xd1d,0x1365,0xd1d,0xacf39348d32b2e71c001a,0x2755,0x2755,0xacf3939d64e71d348d32b2e71d38d38c001e,0xacf39348d32b2e71c001a,0x1345,0x1345,0x138d,0xacf39348d32b2e71c001a,0xd25,0xd25,0x2b2d,0xacf39348d32b2eb2c001a,0x271d,0xd65,0x271d,0xacf39348d32b3e71c001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0xacf39348d32b2e71c001a,0xd15,0xd25,0xd15,0xacf39348d32b2e71c001a,0xd25,0xd25,0x138d,0xacf39348d32b2e71c001a,0xd65,0xd65,0x139d,0xacf39348d32b2e71c001a,0xd15,0xd15,0x271d,0x4dd71345345348d300032,0x2b2d,0xd55,0x2b2d,0xacf39348d32b2eb2c001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd15,0xd15,0x138d,0xacf39348d32b2e71c001a,0xd55,0xd55,0x4cf3939d64e71d348d3132e71d38d38c001e,0xacf39348d32b2e71c001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded76 : Excluded goal restricted 7 bank76 := by
  apply nodeExcluded (data := codes76) (known := [bank62, bank65, bank67, bank69, bank75]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact excluded62
    · exact excluded65
    · exact excluded67
    · exact excluded69
    · exact excluded75
  · decide +kernel

def bank77 : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes77 : Array Nat := #[0,0,0,0,0,0,0,0,0xd31,0xd31,0,0x4e71eb3c74cf1eb2e71d30d30eb8cd1401c2,0xd39,0xd39,0x1345,0x4dd56b9e64dd7ab8cd15345345348d38005a,0x1349,0x1349,0,0x4cf1d39e54dd5530d30eb8cd1534534400d2,0xd25,0xd31,0xd25,0x4dd56b9e64dd72b8cd15345345358d30005a,0x1349,0x1349,0,0,0xd15,0xd31,0xd15,0x4dd56b9ee4dd72b8cd15345345368d30005a,0xd31,0xd31,0x13755ae79933c7aedb139e54cf3ab8cd15345346ba8d3130d30c005e,0x4dd56b9e6aedb2b8cd15345346ba8d30005a,0x130d,0x1349,0x130d,0x4dd56b9f64dd72b8cd15345345349348005a,0xd31,0xd31,0,0x4e79533ce4dd7130d30d345345348d30009a,0x271d,0x2799,0x271d,0x4dd56b9e64ddf2b8cd15345346baa798005a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd25,0x1345,0xd25,0x4dd56b9e64dd72b8cd15345345348d30005a,0xd2d,0x1355,0xd2d,0x4dd56b9e64dd72b8cd15355355348d30005a,0xd15,0x1345,0xd15,0x4e79533ce4dd7130d30d345345348d30009a,0xd1d,0x1365,0xd1d,0x4cf1d33ceae79930d30eb8cd1d348d3000ca,0x2795,0x2795,0x2b9e5ae79933c7aedb139e54cf3ab8cd16ba6795348d3130d30c005e,0xae796b9e6aedb2b8cd16ba6795348d30005a,0x130d,0x1345,0x130d,0x4dd56b9e64dd72b8cd15345345348d30005a,0x1345,0x1345,0x133c74cf3939c7ae79ab3c7acf3930d30eb8cd15348d32b2e71c00ce,0x4dd56b9e64dd72b8cd15345345348d30005a,0x271d,0x2795,0x271d,0xae796b9e6aedb2b8cd16ba6795348d30005a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x278d,0x278d,0x2b8d,0xae796b9e64dd72b8eb8d345345348d30005a,0xd15,0xd25,0xd15,0x4dd56b9e64dd72b9cd15345345348d30005a,0x130d,0xd25,0x130d,0x4dd56b9e64dd72b8cd15345345348d30005a,0x131d,0xd65,0x131d,0x4dd56b9e64dd72b8cd15345345348d30005a,0xd25,0xd25,0x2b2d,0x4dd56b9e64dd72b8cd15345345348d30005a,0x271d,0x278d,0x271d,0x4dd56b9e64dd72b8cd15345345348d30005a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0xd15,0x130d,0xae796b9e64dd72b8cd15345345348d30005a,0x132d,0xd55,0x132d,0,0xd15,0xd15,0x271d,0x4e79533ce4dd7130d30d345345348d30009a,0x2b2d,0x2b8d,0x2b2d,0x4ddd6b9e64dd72b8eb8d345345348d30005a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x130d,0x130d,0x271d,0x4dd56b9e64dd72b8cd15345345348d30005a,0x138d,0x138d,0,0x4dd56b9e64dd72b8cd15345345348d30005a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded77 : Excluded goal restricted 8 bank77 := by
  apply nodeExcluded (data := codes77) (known := [bank20, bank32, bank42, bank47, bank48, bank59, bank76]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact excluded20
    · exact excluded32
    · exact excluded42
    · exact excluded47
    · exact excluded48
    · exact excluded59
    · exact excluded76
  · decide +kernel

def pins : List Nat := [844, 1233, 841, 837, 1219, 2503]
theorem pinOK : raw.all (fun w => singleOK raw w goal (pins.getD (raw.idxOf w) 0)) = true := by decide +kernel

end PEqualNP.Outside.L_meta_98169
open PEqualNP.Outside.L_meta_98169 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_98169 :
¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 12144141665741348864 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 3) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 12144141665741348864 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 3 then 2 ^ j.val else 0))) := by
  rintro ⟨C,o,legal,budget,works,_,_,rest⟩
  let rawP : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
  let final := C.gates.foldl hcsStep rawP
  have fan : ∀ t ∈ C.gates, t.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ t.inputs.length ≤ 2 := by
    intro t ht
    obtain ⟨hop,sz⟩ := legal t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop ⊢
    exact ⟨hop.imp_right Or.inl,sz⟩
  let perm : Fin 6 → ℕ := fun j : Fin 6 => if j.val = 3 then 2 else if j.val = 2 then 3 else j.val
  let input (i : Fin 64) (j : Fin 6) := i.val.testBit (perm j)
  have eqraw : ∀ i : Fin 64, rawP.map (fun w => w.getLsbD i.val) = List.ofFn (input i) := by decide +kernel
  have bits (i : Fin 64) : final.map (fun w => w.getLsbD i.val) = C.wires (List.ofFn (input i)) := by
    change (C.gates.foldl hcsStep rawP).map _ = _
    rw [hcsFoldBits rawP i C.gates fan,eqraw]
    rfl
  have gt : ∀ i : Fin 64, goal.getLsbD i.val = Nat.testBit 12144141665741348864 (Finset.univ.sum fun j : Fin 6 => if input i j = true then 2 ^ j.val else 0) := by decide +kernel
  have rt : ∀ i : Fin 64, restricted.getLsbD i.val = Nat.testBit 12144141665741348864 (Finset.univ.sum fun j : Fin 6 => if input i j = true ∧ j.val ≠ 3 then 2 ^ j.val else 0) := by decide +kernel
  have eqg : final.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hcsGetDBit,bits ⟨i,hi⟩,gt ⟨i,hi⟩]
    exact works (input ⟨i,hi⟩)
  have eqh : final.getD o 0 = restricted := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hcsGetDBit,bits ⟨i,hi⟩,rt ⟨i,hi⟩]
    exact rest (input ⟨i,hi⟩)
  have member (w : BitVec 64) (j : Nat) (nz : w ≠ 0) (eq : final.getD j 0 = w) : w ∈ final := by
    have h := getMem final j
    rwa [eq,or_iff_right nz] at h
  have present : ∀ v ∈ ({goal,restricted} : Finset _), v ∈ final := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro v (rfl|rfl)
    · exact member _ _ (by decide) eqg
    · exact member _ _ (by decide) eqh
  obtain ⟨k,S,hk,plan,subP⟩ := extract _ properGoals rawP C.gates legal present
  have hraw_eq : ∀ w, w ∈ rawP ↔ w ∈ raw := by
    intro w
    simp [rawP, raw]
    tauto
  have sub : ∀ v ∈ S, v ∈ raw := fun v hv => (hraw_eq v).mp (subP v hv)
  have start : S = raw.toFinset := by
    ext w
    constructor
    · exact fun hw => List.mem_toFinset.mpr (sub w hw)
    · intro hw
      obtain ⟨i,j,up,only⟩ := singleSound (List.all_eq_true.mp pinOK w (List.mem_toFinset.mp hw))
      obtain ⟨v,hv,changes⟩ := backwardRise plan (show ∃ x ∈ ({goal,restricted} : Finset _), rise x i j from ⟨goal,by simp,up⟩)
      simpa [only v (List.mem_toFinset.mpr (sub v hv)) changes] using hv
  exact excluded77 k (hk.trans budget) (start ▸ plan)
