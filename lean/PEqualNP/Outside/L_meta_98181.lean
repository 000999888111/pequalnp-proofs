import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98181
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

def goal : BitVec 64 := 0xa8a8a888a8888888
def restricted : BitVec 64 := 0xa888a88888888888
def raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem different : goal ≠ restricted := by decide
theorem properGoals : ∀ v ∈ ({goal,restricted} : Finset _), proper v := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro v (rfl|rfl) <;> unfold proper <;> decide

def bank0 : List (BitVec 64) := [0xffccffccffccffcc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0x3595,0xb75d030830ad96d94001a,0x1d35,0x1d55,0x1d35,0xb75d030830add5d54001a,0x1d55,0x1d55,0x3555,0xdd583243243083080032,0x2d35,0x2d95,0x2d35,0xb75d030830ad96d94001a,0x35d1,0x35d1,0xdd66dd710dd56da5d64324326d95d540036,0xdd66da5d643243240062,0x309,0x309,0x1d55,0xb75d830830ad95d54001a,0,0,0,0,0,0,0,0,0x1d59,0x1d59,0xb75d037560dd56d99d5ad95d54324324001e,0xb75d2d99d5ad95d54001a,0x309,0x309,0x325,0xb75d830830ad95d54001a,0x309,0x309,0xdd543759b75c4324326d95d56da5d64002e,0xdd54324326d95d54002a,0x319,0x319,0x1d65,0xb75d031831ad95d54001a,0x309,0x309,0xdd66dd710dd56da5d64324326d95d54006a,0xdd54324326d95d54002a,0x1d35,0x349,0x1d35,0xb75d034834ad95d54001a,0x309,0x309,0xb75c6d759b5d56da5d66d95d56d36d34004e,0xdd54324326d95d54002a,0x2d35,0x389,0x2d35,0xb75d038838ad95d54001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x325,0x325,0x1d65,0xb75d030830ad95d54001a,0x335,0x335,0xdd543759b75c4334336d95d56da5d64002e,0xb75d030830ad95d54001a,0x325,0x325,0x1d35,0xb75d030830ad95d54001a,0x365,0x365,0xdd183755b759836436430830ad95d54003a,0xb75d030830ad95d54001a,0x325,0x325,0x2d35,0xb75d030830ad95d54001a,0x3a5,0x3a5,0xb755ad756b5d5430830ad95d56d36d34001e,0xb75d030830ad95d54001a,0x35c5,0x35c5,0xdd583755b75d030430430830ad95d54001e,0xdd583243243083080032,0x1d55,0x1d65,0x1d55,0xb75d030830ad95d54001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2da5,0x2da5,0xdd583755b75d032432430830ad95d54003a,0xb75d030830ad95d54001a,0x1d35,0x1d65,0x1d35,0xb75d030830ad95d54001a,0x1d65,0x1d65,0xb75d2d756b5d5430830ad95d56d36d34001e,0xb75d030830ad95d54001a,0x2d35,0x2da5,0x2d35,0xb75d030830ad95d54001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x1d35,0x2d35,0xb75d030830ad95d54001a,0x3555,0x3595,0x3555,0xb75d030830ad95d54001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded0 : Excluded goal restricted 7 bank0 := by
  apply nodeExcluded (data := codes0) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank1 : List (BitVec 64) := [0xffccffccffccffcc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x3595,0xdd70304304308308001a,0x3595,0x3083080012,0x1d35,0xdd70324324308308001a,0x1d35,0x3083080012,0x3555,0xdd70304304308308001a,0x3555,0x3083080012,0x2d35,0xdd70324324308308001a,0x2d35,0x3083080012,0x35d1,0x35d1,0xdd66da5d643243240032,0x3243240022,0x309,0x309,0xdd70304304308308001a,0x3083080012,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd72db1d703243240016,0x2db1d700012,0x309,0x309,0x325,0x3083080012,0x309,0x309,0xdd64324326da5d640026,0x3083080012,0x319,0x319,0x1d65,0x3183180012,0x309,0x309,0xdd66da5d643243240062,0x3083080012,0x329,0x329,0xb75f032832ad95d54001a,0x3283280012,0x309,0x309,0xdd66da5d643243240062,0x3083080012,0x1d35,0x349,0x1d35,0x3483480012,0x309,0x309,0xb5d7030830ad36d340016,0x3083080012,0x2d35,0x389,0x2d35,0x3883880012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x325,0x325,0x1d65,0x3083080012,0x335,0x335,0xdd64334336da5d640026,0x3083080012,0x325,0x325,0xb75d030830ad95d54001a,0x3083080012,0,0,0,0,0x325,0x325,0x1d35,0x3083080012,0x365,0x365,0xdd383643643083080032,0x3083080012,0x325,0x325,0x2d35,0x3083080012,0x3a5,0x3a5,0xb5d7030830ad36d340016,0x3083080012,0x35c5,0x35c5,0xdd70304304308308001a,0x3083080012,0x1d65,0x1d65,0xdd70314314308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xdd703243243083080032,0x3083080012,0x1d65,0x1d65,0xb75d030830ad95d54001a,0x3083080012,0x2da5,0x2da5,0xdd703243243083080032,0x3083080012,0x1d35,0x1d65,0x1d35,0x3083080012,0x1d65,0x1d65,0xb5d7030830ad36d340016,0x3083080012,0x2d35,0x2da5,0x2d35,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x3595,0xb75d030830ad96d94001a,0x3595,0x3083080012,0x1d35,0xb75d030830add5d54001a,0x1d35,0x3083080012,0x3555,0xdd583243243083080032,0x3555,0x3083080012,0x2d35,0xb75d030830ad96d94001a,0x2d35,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x1d35,0x2d35,0x3083080012,0x3555,0x3595,0x3555,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded1 : Excluded goal restricted 7 bank1 := by
  apply nodeExcluded (data := codes1) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank2 : List (BitVec 64) := [0xffffffffcccccccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xf5c6d7590f556da5d64384386d36d340036,0xf5c6da5d643843840062,0x309,0x309,0x2d35,0xb5d7830830ad36d34001a,0,0,0,0,0,0,0,0,0x2d39,0x2d39,0xb5d703d560f556d3ad3ad36d34384384001e,0xb5d72d3ad3ad36d34001a,0x309,0x309,0x385,0xb5d7830830ad36d34001a,0x309,0x309,0xf5543d71b5d64384386d36d36da5d64002e,0xf554384386d36d34002a,0x319,0x319,0x1d65,0xb5d7031831ad36d34001a,0x309,0x309,0xb5d66dd71b5d56da5d66d36d36d95d54004e,0xf554384386d36d34002a,0x329,0x329,0x1d55,0xb5d7032832ad36d34001a,0x309,0x309,0xf5c6d7590f556da5d64384386d36d34006a,0xf554384386d36d34002a,0x1d35,0x349,0x1d35,0xb5d7034834ad36d34001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d65,0x385,0x1d65,0xb5d7030830ad36d34001a,0x395,0x395,0xf5543d71b5d64394396d36d36da5d64002e,0xb5d7030830ad36d34001a,0x1d55,0x385,0x1d55,0xb5d7030830ad36d34001a,0x3a5,0x3a5,0xb5d5add56b5d5430830ad36d36d95d54001e,0xb5d7030830ad36d34001a,0x1d35,0x385,0x1d35,0xb5d7030830ad36d34001a,0x3c5,0x3c5,0xf5183d55b5d383c43c430830ad36d34003a,0xb5d7030830ad36d34001a,0x1d65,0x1d65,0xdd703d55b5d7030430430830ad36d34001e,0xf5583843843083080032,0x2d35,0x2da5,0x2d35,0xb5d7030830ad36d34001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xb5d72dd56b5d5430830ad36d36d95d54001e,0xb5d7030830ad36d34001a,0x1d55,0x1d65,0x1d55,0xb5d7030830ad36d34001a,0x2da5,0x2da5,0xf5583d55b5d7038438430830ad36d34003a,0xb5d7030830ad36d34001a,0x1d35,0x1d65,0x1d35,0xb5d7030830ad36d34001a,0x1d55,0x1d55,0x3555,0xf5583843843083080032,0x2d35,0x2d95,0x2d35,0xb5d7030830ad36d34001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0x3595,0xb5d7030830ad36d34001a,0x1d35,0x1d55,0x1d35,0xb5d7030830ad36d34001a,0x1d35,0x1d35,0x2d35,0xb5d7030830ad36d34001a,0x3555,0x3595,0x3555,0xb5d7030830ad77554001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded2 : Excluded goal restricted 7 bank2 := by
  apply nodeExcluded (data := codes2) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank3 : List (BitVec 64) := [0xffffffffcccccccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xf5c6da5d643843840032,0x3843840022,0x309,0x309,0xdd78304304308308001a,0x3083080012,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xf5d2db1d703843840016,0x2db1d700012,0x309,0x309,0x385,0x3083080012,0x309,0x309,0xf5c4384386da5d640026,0x3083080012,0x319,0x319,0x1d65,0x3183180012,0x309,0x309,0xb75d030830ad95d540016,0x3083080012,0x329,0x329,0x1d55,0x3283280012,0x309,0x309,0xf5c6da5d643843840062,0x3083080012,0x1d35,0x349,0x1d35,0x3483480012,0x309,0x309,0xf5c6da5d643843840062,0x3083080012,0x389,0x389,0xb5df038838ad36d34001a,0x3883880012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d65,0x385,0x1d65,0x3083080012,0x395,0x395,0xf5c4394396da5d640026,0x3083080012,0x1d55,0x385,0x1d55,0x3083080012,0x3a5,0x3a5,0xb75d030830ad95d540016,0x3083080012,0x1d35,0x385,0x1d35,0x3083080012,0x3c5,0x3c5,0xf5983c43c43083080032,0x3083080012,0x385,0x385,0xb5d7030830ad36d34001a,0x3083080012,0,0,0,0,0x1d65,0x1d65,0xdd70304304308308001a,0x3083080012,0x2da5,0x2da5,0xdd70314314308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xb75d030830ad95d540016,0x3083080012,0x1d55,0x1d65,0x1d55,0x3083080012,0x2da5,0x2da5,0xf5d03843843083080032,0x3083080012,0x1d35,0x1d65,0x1d35,0x3083080012,0x1d65,0x1d65,0xf5d03843843083080032,0x3083080012,0x2da5,0x2da5,0xb5d7030830ad36d34001a,0x3083080012,0x1d55,0x1d55,0xdd70304304308308001a,0x3083080012,0x2d95,0x2d95,0xdd70324324308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0x3595,0x3083080012,0x1d35,0x1d55,0x1d35,0x3083080012,0x1d55,0x1d55,0xf5583843843083080032,0x3083080012,0x2d95,0x2d95,0xb5d7030830ad36d34001a,0x3083080012,0x1d35,0x1d35,0xdd70304304308308001a,0x3083080012,0x3595,0x3595,0xdd70344344308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x1d35,0xb5d7030830ad36d34001a,0x3083080012,0x3595,0x3595,0xb5d7030830ad77554001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded3 : Excluded goal restricted 7 bank3 := by
  apply nodeExcluded (data := codes3) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank4 : List (BitVec 64) := [0xffccffcccccccccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x308308000a,0x1d35,0,0xdd38344344308308001a,0x308308000a,0x3083080012,0,0x3555,0x308308000a,0x3555,0,0xb5d7030830ad36d34000e,0x308308000a,0x3083080012,0,0x1d71,0x1d71,0x3a43a40012,0,0x309,0x309,0x308308000a,0,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0x3a43a40006,0,0x309,0x309,0x3a5,0,0x309,0x309,0x2da5d640006,0,0x319,0x319,0x1d65,0,0x309,0x309,0x3083080012,0,0x329,0x329,0x1d55,0,0x309,0x309,0x3083080012,0,0x1d35,0x349,0x1d35,0,0x309,0x309,0x3083080012,0,0x3555,0x389,0x3555,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d65,0x3a5,0x1d65,0,0xdd643143143a5d64000e,0x3a43a40006,0x2da5d640006,0,0x1d55,0x3a5,0x1d55,0,0x3a5,0x3a5,0x3083080012,0,0x1d35,0x3a5,0x1d35,0,0x3e5,0x3e5,0x3083080012,0,0x3555,0x3a5,0x3555,0,0x3a5,0x3a5,0x3083080012,0,0x1d65,0x1d65,0x308308000a,0,0x2da5,0x2da5,0x308308000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0x3083080012,0,0x1d55,0x1d65,0x1d55,0,0x2da5,0x2da5,0x3083080012,0,0x1d35,0x1d65,0x1d35,0,0x1d65,0x1d65,0x3083080012,0,0x3555,0x2da5,0x3555,0,0x1d55,0x1d55,0x308308000a,0,0xb75d030830ad95d54000e,0x3083080012,0x308308000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x3595,0x2d96d94000a,0x3595,0,0x1d35,0x1d55,0x1d35,0,0x1d55,0x1d55,0x3555,0,0xb5d7030830ad36d34001a,0x2d96d94000a,0x2d36d34000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x1d35,0x2d36d34000a,0,0x3555,0x3595,0x3555,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded4 : Excluded goal restricted 6 bank4 := by
  apply nodeExcluded (data := codes4) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank5 : List (BitVec 64) := [0xf0f0f0f0f000f000, 0xff00ff0000000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
def codes5 : Array Nat := #[0,0,0,0,0,0,0,0,0x1d45,0x1d45,0xb5d7030830ad36d340016,0x3083080022,0x2d35,0x2da5,0x2d35,0x2da6da4000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2da5,0x2da5,0xb5d7030830ad36d340032,0x2da6da4000a,0x1d35,0x1d45,0x1d35,0x2de5d44000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x2d35,0x1d35,0x2da5d44000a,0x2d75,0x2d75,0xdd44304306da5d44004a,0x2da5d44000a,0x309,0x309,0xb5d46d36d36da5d44000e,0x2d36d340012,0x339,0x339,0x1d45,0x2da5d44000a,0x309,0x309,0xb5d46da5d46d36d34000e,0x2da5d44000a,0x2d35,0x3a9,0x2d35,0x2da5d44000a,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd46da5d44304304000e,0x2da5d44000a,0x305,0x309,0x305,0x2da5d44000a,0x309,0x309,0xb5d46d36d36da5d44001a,0x2da5d44000a,0x1d35,0x349,0x1d35,0x2da5d44000a,0x305,0x305,0x1d45,0x2da5d44000a,0x335,0x335,0xb5d46d36d36da5d44000e,0x2d36d340012,0x305,0x305,0x2d35,0x2da5d44000a,0x3a5,0x3a5,0xb5d46da5d46d36d34000e,0x2da5d44000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d35,0x2da5d44000a,0x345,0x345,0xb5d46d36d36da5d44001a,0x2da5d44000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded5 : Excluded goal restricted 5 bank5 := by
  apply nodeExcluded (data := codes5) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank6 : List (BitVec 64) := [0xffff0000ff000000, 0xff00ff0000000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
def codes6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d15,0x2d15,0x1d15,0x2d16d140012,0x2d75,0x2d75,0xdd703043043083080032,0x3083080022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x309,0x309,0xb5d66da5d66d16d14004a,0x2d16d140012,0x1d15,0x369,0x1d15,0x2d16d140012,0x309,0x309,0xb5d7030830ad16d140016,0x3083080022,0x2d15,0x3a9,0x2d15,0x2d16d140012,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd72db1d703043040026,0x2d16d140012,0x305,0x309,0x305,0x2d16d140012,0x309,0x309,0xb5d66d16d16da5d640016,0x2d16d140012,0x319,0x319,0x1d65,0x2d16d140012,0x305,0x305,0x1d15,0x2d16d140012,0x365,0x365,0xb5d1830830ad16d14001a,0x2d16d140012,0x305,0x305,0x2d15,0x2d16d140012,0x3a5,0x3a5,0xb5d7030830ad16d140016,0x3083080022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0x2d16d140012,0x315,0x315,0xb5d66d16d16da5d640016,0x2d16d140012,0x2da5,0x2da5,0xb5d7030830ad16d14001a,0x2d16d140012,0x1d15,0x1d65,0x1d15,0x2d16d140012,0x1d65,0x1d65,0xb5d7030830ad16d140016,0x3083080022,0x2d15,0x2da5,0x2d15,0x2d16d140012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded6 : Excluded goal restricted 5 bank6 := by
  apply nodeExcluded (data := codes6) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank7 : List (BitVec 64) := [0xffffffffff00ff00, 0xff00ff0000000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes7 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x2d35,0x1d35,0x2d36d340012,0x2d75,0x2d75,0xdd703043043083080062,0x3083080022,0x309,0x309,0xb5d66da5d66d36d34004a,0x2d36d340012,0x329,0x329,0x1d55,0x2d36d340012,0x309,0x309,0xb5d7030830ad36d340016,0x3083080022,0x2d35,0x3a9,0x2d35,0x2d36d340012,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd72db1d703043040026,0x2d36d340012,0x305,0x309,0x305,0x2d36d340012,0x309,0x309,0xb5d66d36d36da5d640016,0x2d36d340012,0x319,0x319,0x1d65,0x2d36d340012,0x309,0x309,0xb5d66da5d66d36d340092,0x2d36d340012,0x1d35,0x349,0x1d35,0x2d36d340012,0x305,0x305,0x1d55,0x2d36d340012,0x325,0x325,0xb5d5830830ad36d34001a,0x2d36d340012,0x305,0x305,0x2d35,0x2d36d340012,0x3a5,0x3a5,0xb5d7030830ad36d340016,0x3083080022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0x2d36d340012,0x315,0x315,0xb5d66d36d36da5d640016,0x2d36d340012,0x305,0x305,0x1d35,0x2d36d340012,0x345,0x345,0xb5d3830830ad36d340032,0x2d36d340012,0,0xb5d66d36d36da5d640016,0xb5d7030830ad36d34001a,0x2d36d340012,0x1d55,0x1d65,0x1d55,0x2d36d340012,0x1d65,0x1d65,0xb5d7030830ad36d340016,0x3083080022,0x2d35,0x2da5,0x2d35,0x2d36d340012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2da5,0x2da5,0xb5d7030830ad36d340032,0x2d36d340012,0x1d35,0x1d65,0x1d35,0x2d36d340012,0,0xb5d7030830ad36d340032,0xb5d7030830ad16d14001a,0x2d36d340012,0x1d35,0x1d35,0x1d55,0x2d36d340012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded7 : Excluded goal restricted 6 bank7 := by
  apply nodeExcluded (data := codes7) (known := [bank5, bank6]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded5
    · exact excluded6
  · decide +kernel

def bank8 : List (BitVec 64) := [0xff00ff0000000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0xdd70304304308308001a,0x1d35,0x3083080012,0xdd56dd6c0dd72dd5d54304304308308005a,0xdd70304304308308001a,0xdd703043043083080032,0x3083080012,0,0,0,0,0,0,0,0,0x309,0x309,0xdd70304304308308001a,0x3083080012,0x3a9,0x3a9,0xddf03043043a83a8001a,0x3a83a80012,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd72db1d703043040016,0x2db1d700012,0x305,0x309,0x305,0x3083080012,0x309,0x309,0xdd64304306da5d640026,0x3083080012,0x319,0x319,0x1d65,0x3183180012,0x309,0x309,0xf5d03043043083080032,0x3083080012,0x329,0x329,0x1d55,0x3283280012,0x309,0x309,0xdd66da5d643043040062,0x3083080012,0x1d35,0x349,0x1d35,0x3483480012,0x309,0x309,0xdd703043043083080032,0x3083080012,0x3555,0x389,0x3555,0x3883880012,0x305,0x305,0xdd70304304308308001a,0x3083080012,0x3a5,0x3a5,0,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0x3083080012,0x315,0x315,0xdd64314316da5d640026,0x3083080012,0x305,0x305,0x1d55,0x3083080012,0x325,0x325,0xdd583243243083080032,0x3083080012,0x305,0x305,0x1d35,0x3083080012,0x345,0x345,0xdd383443443083080032,0x3083080012,0x305,0x305,0x3555,0x3083080012,0x385,0x385,0xf5583843843083080032,0x3083080012,0x1d65,0x1d65,0xdd70304304308308001a,0x3083080012,0x2da5,0x2da5,0xdd70304304308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xdd703043043083080032,0x3083080012,0x1d55,0x1d65,0x1d55,0x3083080012,0x2da5,0x2da5,0xdd703043043083080032,0x3083080012,0x1d35,0x1d65,0x1d35,0x3083080012,0x1d65,0x1d65,0xdd703043043083080032,0x3083080012,0x3555,0x2da5,0x3555,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x3595,0xb75d030830ad96d94001a,0x3595,0x3083080012,0x1d35,0x1d55,0x1d35,0x3083080012,0,0,0,0,0,0xb75d030830ad96d94001a,0xb5d7030830ad36d34001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x1d35,0xb5d7030830ad36d34001a,0x3083080012,0x3555,0x3595,0x3555,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded8 : Excluded goal restricted 7 bank8 := by
  apply nodeExcluded (data := codes8) (known := [bank4, bank7]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded4
    · exact excluded7
  · decide +kernel

def bank9 : List (BitVec 64) := [0xff00ff0000000000, 0xf0f0f0f0f000f000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
def codes9 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x2d35,0x1d35,0x2d36d34000a,0x2d75,0x2d75,0xdd44304306da5d440052,0x2da5d440012,0x1d45,0x1d45,0xb5d7030830ad36d340016,0x3083080022,0x2d35,0x2da5,0x2d35,0x2d36d34000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2da5,0x2da5,0xb5d7030830ad36d34002a,0x2d36d34000a,0x1d35,0x1d45,0x1d35,0x2d36d34000a,0x309,0x309,0xb5d46da5d46d36d34000e,0x2da5d440012,0x2d35,0x3a9,0x2d35,0x2d36d34000a,0x309,0x309,0xb5d46d36d36da5d44000e,0x2d36d34000a,0x339,0x339,0x1d45,0x2d36d34000a,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd46da5d443043040016,0x2d36d34000a,0x305,0x309,0x305,0x2d36d34000a,0x309,0x309,0xb5d46da5d46d36d34001a,0x2d36d34000a,0x1d35,0x349,0x1d35,0x2d36d34000a,0x305,0x305,0x2d35,0x2d36d34000a,0x3a5,0x3a5,0xb5d46da5d46d36d34000e,0x2da5d440012,0x305,0x305,0x1d45,0x2d36d34000a,0x335,0x335,0xb5d46d36d36da5d44000e,0x2d36d34000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d35,0x2d36d34000a,0x345,0x345,0xb5d46da5d46d36d34001a,0x2d36d34000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded9 : Excluded goal restricted 5 bank9 := by
  apply nodeExcluded (data := codes9) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank10 : List (BitVec 64) := [0xf0f0f0f0f000f000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes10 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xb75d030830ad96d940016,0x3083080012,0x1d65,0x1d65,0x2d95,0x2da5d64000a,0x2da5,0x2da5,0xdd703043043083080032,0x2da6da4000a,0x1d35,0x1d65,0x1d35,0x2de5d64000a,0x1d65,0x1d65,0xb5d7030830ad36d340016,0x3083080012,0x2d35,0x2da5,0x2d35,0x2da6da4000a,0x309,0x309,0xdd64304306da5d640016,0x3083080012,0x339,0x339,0x1d65,0x2da5d64000a,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd66da5d64304304000e,0x2da5d64000a,0x305,0x309,0x305,0x2da5d64000a,0x309,0x309,0xb75c6da5d66d96d94000e,0x2da5d64000a,0x329,0x329,0x2d95,0x2da5d64000a,0x309,0x309,0xdd64304306da5d64002a,0x2da5d64000a,0x1d35,0x349,0x1d35,0x2da5d64000a,0x309,0x309,0xb5d66da5d66d36d34000e,0x2da5d64000a,0x2d35,0x389,0x2d35,0x2da5d64000a,0x305,0x305,0x1d65,0x2da5d64000a,0x335,0x335,0xdd64334336da5d640016,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x2d95,0x2da5d64000a,0x325,0x325,0xb75c6da5d66d96d94000e,0x2da5d64000a,0x305,0x305,0x1d35,0x2da5d64000a,0x345,0x345,0xdd64344346da5d64002a,0x2da5d64000a,0x305,0x305,0x2d35,0x2da5d64000a,0x385,0x385,0xb5d66da5d66d36d34000e,0x2da5d64000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0x3595,0x2da5d64000a,0x1d35,0x2dd5,0x1d35,0x2da5d64000a,0,0xb75c6da5d46d96d94000e,0xb5d66da7546d36d34000e,0x2da5d64000a,0x2d35,0x2d95,0x2d35,0x2da5d64000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x1d35,0x2d35,0x2da5d64000a,0x2d75,0x3595,0x2d75,0x2da5d64000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded10 : Excluded goal restricted 6 bank10 := by
  apply nodeExcluded (data := codes10) (known := [bank9]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    · exact excluded9
  · decide +kernel

def bank11 : List (BitVec 64) := [0xff00ff0000000000, 0xffffffffff00ff00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
def codes11 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x2d35,0x1d35,0x2d36d34000a,0x2d75,0x2d75,0xdd703043043083080062,0x3083080022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x309,0x309,0xb5d7030830ad36d340016,0x3083080022,0x2d35,0x3a9,0x2d35,0x2d36d34000a,0x309,0x309,0xb5d66da5d66d36d34004a,0x2d36d34000a,0x329,0x329,0x1d55,0x2d36d34000a,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd72db1d703043040026,0x2d36d34000a,0x305,0x309,0x305,0x2d36d34000a,0x309,0x309,0xb5d66d36d36da5d64000e,0x2d36d34000a,0x319,0x319,0x1d65,0x2d36d34000a,0x309,0x309,0xb5d66da5d66d36d34008a,0x2d36d34000a,0x1d35,0x349,0x1d35,0x2d36d34000a,0x305,0x305,0x2d35,0x2d36d34000a,0x3a5,0x3a5,0xb5d7030830ad36d340016,0x3083080022,0x305,0x305,0x1d55,0x2d36d34000a,0x325,0x325,0xb5d5830830ad36d34001a,0x2d36d34000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0x2d36d34000a,0x315,0x315,0xb5d66d36d36da5d64000e,0x2d36d34000a,0x305,0x305,0x1d35,0x2d36d34000a,0x345,0x345,0xb5d3830830ad36d34002a,0x2d36d34000a,0x1d65,0x1d65,0xb5d7030830ad36d340016,0x3083080022,0x2d35,0x2da5,0x2d35,0x2d36d34000a,0,0xb5d66d36d36da5d64000e,0xb5d7030830ad36d34001a,0x2d36d34000a,0x1d55,0x1d65,0x1d55,0x2d36d34000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2da5,0x2da5,0xb5d7030830ad36d34002a,0x2d36d34000a,0x1d35,0x1d65,0x1d35,0x2d36d34000a,0,0,0,0,0,0,0,0,0,0xb5d7030830ad36d34002a,0xb5d7030830ad16d14001a,0x2d36d34000a,0x1d35,0x1d35,0x1d55,0x2d36d34000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded11 : Excluded goal restricted 6 bank11 := by
  apply nodeExcluded (data := codes11) (known := [bank5, bank6]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded5
    · exact excluded6
  · decide +kernel

def bank12 : List (BitVec 64) := [0xff00ff0000000000, 0xffff0000ff000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
def codes12 : Array Nat := #[0,0,0,0,0,0,0,0,0x1d15,0x2d15,0x1d15,0x2d16d14000a,0x2d75,0x2d75,0xdd703043043083080032,0x3083080022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x309,0x309,0xb5d7030830ad16d140016,0x3083080022,0x2d15,0x3a9,0x2d15,0x2d16d14000a,0x309,0x309,0xb5d66da5d66d16d14004a,0x2d16d14000a,0x1d15,0x369,0x1d15,0x2d16d14000a,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd72db1d703043040026,0x2d16d14000a,0x305,0x309,0x305,0x2d16d14000a,0x309,0x309,0xb5d66d16d16da5d64000e,0x2d16d14000a,0x319,0x319,0x1d65,0x2d16d14000a,0x305,0x305,0x2d15,0x2d16d14000a,0x3a5,0x3a5,0xb5d7030830ad16d140016,0x3083080022,0x305,0x305,0x1d15,0x2d16d14000a,0x365,0x365,0xb5d1830830ad16d14001a,0x2d16d14000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0x2d16d14000a,0x315,0x315,0xb5d66d16d16da5d64000e,0x2d16d14000a,0x1d65,0x1d65,0xb5d7030830ad16d140016,0x3083080022,0x2d15,0x2da5,0x2d15,0x2d16d14000a,0x2da5,0x2da5,0xb5d7030830ad16d14001a,0x2d16d14000a,0x1d15,0x1d65,0x1d15,0x2d16d14000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded12 : Excluded goal restricted 5 bank12 := by
  apply nodeExcluded (data := codes12) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank13 : List (BitVec 64) := [0xffff0000ff000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
def codes13 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x1d35,0x2d35,0x3083080012,0x2d75,0x3595,0x2d75,0x3083080012,0x309,0x309,0xdd66da5d643043040032,0x3083080012,0x1d35,0x369,0x1d35,0x3683680012,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd72db1d703043040016,0x2db1d700012,0x305,0x309,0x305,0x3083080012,0x309,0x309,0xdd64304306da5d640026,0x3083080012,0x319,0x319,0x1d65,0x3183180012,0x309,0x309,0xb75d030830ad96d940016,0x3083080012,0x329,0x329,0x2d95,0x3283280012,0x309,0x309,0xb5d7030830ad36d340016,0x3083080012,0x2d35,0x389,0x2d35,0x3883880012,0x305,0x305,0x1d35,0x3083080012,0x365,0x365,0xdd38364364308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0x3083080012,0x315,0x315,0xdd64314316da5d640026,0x3083080012,0x305,0x305,0x2d95,0x3083080012,0x325,0x325,0xb75d030830ad96d940016,0x3083080012,0x305,0x305,0x2d35,0x3083080012,0x385,0x385,0xb5d7030830ad36d340016,0x3083080012,0x2da5,0x2da5,0xdd70304304308308001a,0x3083080012,0x1d35,0x1d65,0x1d35,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xb75d030830ad96d940016,0x3083080012,0x1d65,0x1d65,0x2d95,0x3083080012,0x1d65,0x1d65,0xb5d7030830ad36d340016,0x3083080012,0x2d35,0x2da5,0x2d35,0x3083080012,0x2d95,0x2d95,0x3595,0x3083080012,0x1d35,0x2dd5,0x1d35,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xb75d030830ad96d940016,0xb5d7030830ad36d340016,0x3083080012,0x2d35,0x2d95,0x2d35,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded13 : Excluded goal restricted 6 bank13 := by
  apply nodeExcluded (data := codes13) (known := [bank12]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    · exact excluded12
  · decide +kernel

def bank14 : List (BitVec 64) := [0xffffffffff00ff00, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes14 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x309,0x309,0xdd66da5d643043040032,0x3083080012,0x329,0x329,0xdd70304304328328001a,0x3283280012,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd72db1d703043040016,0x2db1d700012,0x305,0x309,0x305,0x3083080012,0x309,0x309,0xdd64304306da5d640026,0x3083080012,0x319,0x319,0x1d65,0x3183180012,0x309,0x309,0xb75d030830ad96d940016,0x3083080012,0x329,0x329,0x2d95,0x3283280012,0x309,0x309,0xdd66da5d643043040062,0x3083080012,0x1d35,0x349,0x1d35,0x3483480012,0x309,0x309,0xb5d7030830ad36d340016,0x3083080012,0x2d35,0x389,0x2d35,0x3883880012,0x305,0x305,0xdd70304304308308001a,0x3083080012,0x325,0x325,0xdd70324324308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0x3083080012,0x315,0x315,0xdd64314316da5d640026,0x3083080012,0x305,0x305,0x2d95,0x3083080012,0x325,0x325,0xb75d030830ad96d940016,0x3083080012,0x305,0x305,0x1d35,0x3083080012,0x345,0x345,0xdd383443443083080032,0x3083080012,0x305,0x305,0x2d35,0x3083080012,0x385,0x385,0xb5d7030830ad36d340016,0x3083080012,0,0xdd64304306da5d640026,0xdd70304304308308001a,0x3083080012,0x1d65,0x1d65,0xdd70304304308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xb75d030830ad96d940016,0x3083080012,0x1d65,0x1d65,0x2d95,0x3083080012,0x2da5,0x2da5,0xdd703043043083080032,0x3083080012,0x1d35,0x1d65,0x1d35,0x3083080012,0x1d65,0x1d65,0xb5d7030830ad36d340016,0x3083080012,0x2d35,0x2da5,0x2d35,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0x3595,0x3083080012,0x1d35,0x2dd5,0x1d35,0x3083080012,0,0xb75d030830ad96d940016,0xb5d7030830ad36d340016,0x3083080012,0,0,0,0,0,0xdd703043043083080032,0xdd70304304308308001a,0x3083080012,0x1d35,0x1d35,0xdd70304304308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x1d35,0x2d35,0x3083080012,0x2d75,0x3595,0x2d75,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded14 : Excluded goal restricted 7 bank14 := by
  apply nodeExcluded (data := codes14) (known := [bank10, bank11, bank13]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact excluded10
    · exact excluded11
    · exact excluded13
  · decide +kernel

def bank15 : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes15 : Array Nat := #[0,0,0,0,0,0,0,0,0x1d71,0x1d71,0x2d755b5d703d55b75d037550dd72d36d36d95d56db1d7030430400ae,0xb5d56d75cb75d2d36d36d95d56db1d70014a,0x305,0x309,0x305,0xdd56dd760dd7ad95d54304304308308005a,0x309,0x309,0x2d7550f556d7590dd56dd710dd66d36d36d95d54304306da5d6400b6,0xb5d543d550dd56d36d36d95d543043040152,0x319,0x319,0x1d65,0xdd56dd740dd72d95d54304304318318005a,0x309,0x309,0x2d7590f556d7550dd66dd710dd56d36d36da5d64304306d95d5400b6,0xb5d643d550dd66d36d36da5d643043040132,0x329,0x329,0x1d55,0xdd56dd7c0dd72d95d54304304328328005a,0x309,0x309,0x2d755b5d643d55b75c437550dd66d36d36d95d56da5d6430430400f2,0xb75c437550dd66d95d56da5d643043040072,0x1d35,0x349,0x1d35,0xdd56dd740dd72d95d54304304348348005a,0x309,0x309,0x2dd710dd56d7550dd66d7590f556d95d56da5d64304306d36d340076,0xb75c437550dd66d95d56da5d643043040072,0x2d35,0x389,0x2d35,0xdd56dd740ddf2d95d54304304388388005a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0xdd56dd740dd72d95d54304304308308005a,0x315,0x315,0x2d7550f556d7590dd56dd710dd66d36d36d95d54314316da5d6400b6,0xdd56dd740dd72d95d54314314308308005a,0x305,0x305,0x1d55,0xdd56dd740dd72d95d54304304308308005a,0x325,0x325,0,0,0x305,0x305,0x1d35,0xdd56dd740dd72d95d54304304308308005a,0x345,0x345,0x2d7550f556d74e0dd56dd660dd3ad36d36d95d5434434430830800da,0xdd56dd740dd72d95d54344344308308005a,0x305,0x305,0x2d35,0xdd56dd740dd72d95d54304304308308005a,0x385,0x385,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0x3d55b5d72d7550dd703755b75d2d36d3430430430830ad95d54009e,0xf556d75c0dd72d36d34304304308308011a,0x1d55,0x1d65,0x1d55,0xdd56dd740dd72d95d54304304308308005a,0x2da5,0x2da5,0x2d7550f556d75c0dd56dd740dd72d36d36d95d5430430430830800da,0xdd56dd740dd72d95d54304304308308005a,0x1d35,0x1d65,0x1d35,0xdd56dd740dd72d95d54304304308308005a,0x1d65,0x1d65,0x3755b75d2d7550dd703d55b5d72d95d5430430430830ad36d34005e,0xdd56dd740dd72d95d54304304308308005a,0x2d35,0x2da5,0x2d35,0xdd56dd740dd72d95d54304304308308005a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0x3595,0xf556d75c0dd72d36d34304304308308011a,0x1d35,0x1d55,0x1d35,0xdd56dd740dd72dd5d54304304308308005a,0x1d55,0x1d55,0x3555,0,0x2d35,0x2d95,0x2d35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x1d35,0x2d35,0xdd56dd740dd72d95d54304304308308005a,0x3555,0x3595,0x3555,0xdd56dd740dd72d95d54304304308308005a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded15 : Excluded goal restricted 8 bank15 := by
  apply nodeExcluded (data := codes15) (known := [bank0, bank1, bank2, bank3, bank8, bank14]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact excluded0
    · exact excluded1
    · exact excluded2
    · exact excluded3
    · exact excluded8
    · exact excluded14
  · decide +kernel

def pins : List Nat := [194, 193, 1881, 1877, 1869, 2893]
theorem pinOK : raw.all (fun w => singleOK raw w goal (pins.getD (raw.idxOf w) 0)) = true := by decide +kernel

end PEqualNP.Outside.L_meta_98181

open PEqualNP.Outside.L_meta_98181 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_98181 : ¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 12153148899355822216 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 4) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 12153148899355822216 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 4 then 2 ^ j.val else 0))) := by
  rintro ⟨C,o,legal,budget,works,_,_,rest⟩
  let final := C.gates.foldl hcsStep raw
  have fan : ∀ t ∈ C.gates, t.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ t.inputs.length ≤ 2 := by
    intro t ht
    obtain ⟨hop,sz⟩ := legal t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop ⊢
    exact ⟨hop.imp_right Or.inl,sz⟩
  let input (i : Fin 64) (j : Fin 6) := i.val.testBit j.val
  have eqraw : ∀ i : Fin 64, raw.map (fun w => w.getLsbD i.val) = List.ofFn (input i) := by decide +kernel
  have bits (i : Fin 64) : final.map (fun w => w.getLsbD i.val) = C.wires (List.ofFn (input i)) := by
    change (C.gates.foldl hcsStep raw).map _ = _
    rw [hcsFoldBits raw i C.gates fan,eqraw]
    rfl
  have gt : ∀ i : Fin 64, goal.getLsbD i.val = Nat.testBit 0xa8a8a888a8888888 (Finset.univ.sum fun j : Fin 6 => if input i j = true then 2 ^ j.val else 0) := by decide +kernel
  have rt : ∀ i : Fin 64, restricted.getLsbD i.val = Nat.testBit 0xa8a8a888a8888888 (Finset.univ.sum fun j : Fin 6 => if input i j = true ∧ j.val ≠ 4 then 2 ^ j.val else 0) := by decide +kernel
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
  obtain ⟨k,S,hk,plan,sub⟩ := extract _ properGoals raw C.gates legal present
  have start : S = raw.toFinset := by
    ext w
    constructor
    · exact fun hw => List.mem_toFinset.mpr (sub w hw)
    · intro hw
      obtain ⟨i,j,up,only⟩ := singleSound (List.all_eq_true.mp pinOK w (List.mem_toFinset.mp hw))
      obtain ⟨v,hv,changes⟩ := backwardRise plan (show ∃ x ∈ ({goal,restricted} : Finset _), rise x i j from ⟨goal,by simp,up⟩)
      simpa [only v (List.mem_toFinset.mpr (sub v hv)) changes] using hv
  exact excluded15 k (hk.trans budget) (start ▸ plan)
