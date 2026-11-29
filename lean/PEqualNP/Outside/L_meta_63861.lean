import PEqualNP.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum
namespace PEqualNP.Outside.L_meta_63861

namespace WordEngine
def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
abbrev Word := Nat
abbrev RowState := Nat × List Word × List (Word × Word × Word)
def insertWord (w : Word) (ws : List Word) : List Word :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def childState (mask token : Nat) (state : RowState) : Option RowState :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)
def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep
def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def flatCount (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words
def availableB (mask : Nat) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w
def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def GateWord (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))
theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Word} {out : Word} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Word} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp
theorem availableWeaken {mask : Nat} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask
def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b
theorem binWord_comm (d : Bool) (a b : Word) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Word}
def LiveWord (mask : Nat) (target : Word) : Nat → Nat → Finset (Word) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Word)) (a : Word), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Word)) (a b : Word) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Word} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Word} {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Word} {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Word} {motive : ∀ (k t : Nat) (S : Finset (Word)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Word)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)
theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w
def Masked (mask word : Nat) : Prop := word &&& mask = word
theorem maskedAvailable {bank : List Word} {word : Word}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw
theorem maskedGate {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
def binaryWitness (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b
theorem classifyBinary {bank : List Word}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Word}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem insertWordMem {x w : Word} {ws : List Word} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem insertWordNodup {w : Word} {ws : List Word} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem insertWordSet (w : Word) (ws : List Word) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]
theorem eraseWordSet {ws : List Word} (nd : ws.Nodup) (w : Word) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega
def keepWord (save : Bool) (w : Word) (ws : List Word) : List Word :=
  if save then ws else ws.erase w
theorem keepNodup {ws : List Word} (nd : ws.Nodup) (save : Bool) (w : Word) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem keepSubset (save : Bool) (w : Word) (ws : List Word) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem keepSet {ws : List Word} (nd : ws.Nodup) {w : Word} {U : Finset Word}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]
theorem keepPairSet {ws : List Word} (nd : ws.Nodup) {a b : Word} {U : Finset Word}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h
theorem getWord {ws : List Word} {x : Word} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem binaryChild {mask fuel a b : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x y : Word} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]
variable {rows : Nat}
def fullMask (rows : Nat) : Nat := 2 ^ rows - 1
theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
abbrev maskedFlat (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m
def flatSet (m : Word) (s : Finset (Word)) := s.filter (maskedFlat m)
def visibleWords (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m
theorem flIns {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]
theorem flLe (m a : Word) (s : Finset (Word)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]
theorem prIns (m a : Word) (s : Finset (Word)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..
theorem cofBinary (m a b : Word) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem flBoth {m a b : Word} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]
theorem simpleBin {m a b : Word} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]
def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))
theorem availableB_spec {mask : Nat} {bank : List Word} {v : Word} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]
theorem flatCountCard (mask : Nat) {words : List Word} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
abbrev PointWire (rows : Nat) := Fin rows → Bool
def encodePoint (f : PointWire rows) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem encodeBit (f : PointWire rows) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem encodeAnd (a b : PointWire rows) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
theorem encodeOr (a b : PointWire rows) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
def pointWord (f : PointWire rows) : Word := (encodePoint f).toNat
def relabel (sourceIndex : Fin rows → Fin rows) (word : Word) : Word :=
  pointWord fun i => word.testBit (sourceIndex i).val
theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]
theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))
theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]
theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]
theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Word) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i
theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Word) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Word} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
theorem kw_step (goal : Word) (D D' : Finset Word) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3
theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
def KWPartition (goal : Word) (ws : Finset Word) : Prop :=
  ∃ f : Nat → Nat → Word,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem kwFromLive {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)
theorem liveDirected {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩
namespace PackedRect
end PackedRect
def DagAuto (mask goal : Word) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal
abbrev WordMoveStep := List (Word × Nat) × List (Word × Nat)
abbrev WordMove := List WordMoveStep
def mixStep (m : WordMoveStep) (w : Word) : Word :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def BitLinear (f : Word → Word) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]
theorem bitLinearOr {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩
theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem mixStepLinear (move : WordMoveStep) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih
def mixMove (move : WordMove) (w : Word) : Word :=
  (List.rec (motive := fun _ => Word → Word) id
    (fun step _ next w => next (mixStep step w)) move) w
theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem bitLinearComp {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩
theorem mixMoveLinear (move : WordMove) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)
theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Word} {move : WordMove}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Word} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Word} {move : WordMove}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Word} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem maskedBelow {mask w : Word} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem liveMaskedImage {mask goal : Word} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Word} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Word} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Word} {v : Word} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht
def dagMoveWords (m : WordMove) (ws : List Word) : List Word :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws
theorem dagMoveSet {m : WordMove} {ws : List Word} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
abbrev DagLink := Nat × Nat
abbrev DagLinks := Nat → Nat → Option DagLink
def dagRef (count : Nat) (states : Nat → Option RowState)
    (moves : Array WordMove) (links : DagLinks) (parent token : Nat) (state : RowState) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1
def dagStateOK (mask : Word) (ws : List Word) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem dagStateOKSpec {mask : Word} {ws : List Word} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
theorem childStateData {mask token : Nat} {state child : RowState}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other
def DagMovesOK (mask goal : Word) (width : Nat) (moves : Array WordMove) : Prop :=
  ∀ (i : Nat) (m : WordMove), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w
abbrev DagMoveRecord (width : Nat) := WordMove × (Fin width → Fin width) × (Fin width → Fin width)
def dagMoves (cert : List (DagMoveRecord width)) : Array WordMove := (cert.map Prod.fst).toArray
def dagMoveRecordProps {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal
def dagMoveRecordOK {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)
theorem dagMoveRecordSpec {width : Nat} {mask goal : Word} {entry : DagMoveRecord width}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok
theorem dagMovesOfCheck {width : Nat} {mask goal : Word} {cert : List (DagMoveRecord width)}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩
theorem dagLinked {mask goal : Word} {width count : Nat} {states : Nat → Option RowState}
    {moves : Array WordMove} {links : DagLinks} {parent token : Nat} {state : RowState}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    DagLinks := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option DagLink) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := unpack data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)
theorem stockMaskedOfCheck {mask : Word} {stock : List Word}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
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
theorem suppliesOfCheck {oldMask : Word} {old new : List Word} {rename : Word → Word}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)
end WordEngine

open WordEngine PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace Rep63861
abbrev AO (m : Nat) (stock : List Word) (out : Word) :=
  ∃ a b, AvailableWord m stock a ∧ AvailableWord m stock b ∧ (out = a &&& b ∨ out = a ||| b)
def AOBuild (m : Nat) (stock : List Word) : List Word → Prop
  | [] => True
  | w::ws => AO m stock w ∧ AOBuild m (w::stock) ws
def AOLower (m : Nat) (stock : List Word) (target : Word) (bound : Nat) : Prop :=
  ∀ vs, AOBuild m stock vs → AvailableWord m (vs++stock) target → bound ≤ vs.length
theorem aoOfAvailable {m stock w} (av : AvailableWord m stock w) : AO m stock w :=
  ⟨w,0,av,Or.inl rfl,Or.inr (by simp)⟩
theorem aoWeaken {m small big vs} (sub : ∀ w ∈ small, AvailableWord m big w)
    (h : AOBuild m small vs) : AOBuild m big vs := by
  induction vs generalizing small big with
  | nil => trivial
  | cons w ws ih =>
    obtain ⟨⟨a,b,ha,hb,ev⟩,tail⟩ := h
    refine ⟨⟨a,b,availableWeaken sub ha,availableWeaken sub hb,ev⟩,ih ?_ tail⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun v hv => Or.inr (Or.inr (List.mem_cons_of_mem _ hv))) (sub _ ha)
variable {mask target : Word}
theorem pullAO {w : List (Word)} {z : Word} {k S} (h : LiveWord mask target k 0 S)
    (hz : wordRep mask w z ∨ binaryWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+1 ∧ LiveWord mask target k' 0 S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k 0 (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
theorem extractAO {roots values : List Word}
    (all : ∀ w ∈ roots, Masked mask w) (builds : AOBuild mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k S, k ≤ values.length ∧ LiveWord mask target k 0 S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all (Or.inr builds.1)
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    have gate : wordRep mask roots w ∨ binaryWitness mask roots w := by
      obtain ⟨a,b,ha,hb,eq|eq⟩ := builds.1
      · subst w; exact classifyBinary all false ha hb
      · subst w; exact classifyBinary all true ha hb
    obtain ⟨k', S', hk', hl, hsub⟩ := pullAO live gate available
    exact ⟨k', S', by simp only [List.length_cons]; omega, hl, hsub⟩
theorem aoGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    AO (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact aoOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact aoOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact aoOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact aoOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
theorem aoBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ AOBuild (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨aoGateWord bank g hg.1 hg.2, aoWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem monoFan {C : Circuit} (legal : Monotone2 C) : FanInTwo C := by
  intro g hg
  obtain ⟨op,sz⟩ := legal g hg
  refine ⟨?_,sz⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op ⊢
  tauto
end Rep63861

open WordEngine PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
namespace Rep63861
set_option maxHeartbeats 0 in
def posted (u v : Fin 5) : Bool := Nat.testBit 17077346 (5 * u.val + v.val)
set_option maxHeartbeats 0 in
def raw : List (BitVec 25) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x210842, 0x421084, 0x842108, 0x1084210, 0x108421]
set_option maxHeartbeats 0 in
def stock : List Word := raw.map BitVec.toNat
set_option maxHeartbeats 0 in
def target25 : BitVec 25 := 17077346
set_option maxHeartbeats 0 in
abbrev T : Word := target25.toNat
set_option maxHeartbeats 0 in
def point (r : Fin 25) := oneEach (Fin.ofNat 5 (r.val / 5)) (Fin.ofNat 5 (r.val % 5))
set_option maxHeartbeats 0 in
theorem representation_live (C : Circuit) (legal : Monotone2 C) (right : Represents posted C) :
    ∃ k ≤ C.size, LiveWord (fullMask 25) T k 0 stock.toFinset := by
  let raw : List (BitVec 25) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let stock := raw.map BitVec.toNat
  rw [show Rep63861.stock.toFinset = stock.toFinset by decide +kernel]
  have rawBits : ∀ r : Fin 25, (raw.map fun w => w.getLsbD r.val) = point r := by decide +kernel
  have goalBits : ∀ r : Fin 25, target25.getLsbD r.val =
      posted (Fin.ofNat 5 (r.val / 5)) (Fin.ofNat 5 (r.val % 5)) := by decide +kernel
  let eb := C.gates.foldl hcsStep raw
  have eq : eb.getD C.output 0 = target25 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Fin 25 := ⟨j,hj⟩
    have bits := hcsFoldBits raw r C.gates (monoFan legal)
    have ack := right (Fin.ofNat 5 (r.val / 5)) (Fin.ofNat 5 (r.val % 5))
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (point r)).getD C.output false = _ at ack
    rw [← rawBits r,← bits] at ack
    exact (hcsGetDBit eb j C.output).trans (ack.trans (goalBits r).symm)
  obtain ⟨ws,len,built,sub⟩ := aoBuilds raw C.gates legal
  have hit : AvailableWord (fullMask 25) (ws++stock) T := by
    change AvailableWord _ _ target25.toNat
    rw [←eq,List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some w => exact Or.inr (Or.inr (sub w (List.mem_of_getElem? h)))
  obtain ⟨k,S,budget,run,subset⟩ := extractAO (stockMaskedOfCheck (by decide +kernel : stock.all (fun w => w &&& fullMask 25 == w) = true)) built hit
      (by unfold properWord; decide +kernel)
  have witnesses : ∀ w ∈ stock, ∃ p n : Fin 25, T.testBit p.val = true ∧ T.testBit n.val = false ∧
      ∀ u ∈ stock, u.testBit p.val = true → u.testBit n.val = false → u = w := by decide +kernel
  have same : S = stock.toFinset := by
    ext w; constructor
    · exact fun h => List.mem_toFinset.mpr (subset w h)
    · intro h
      obtain ⟨p,n,yes,no,unique⟩ := witnesses w (List.mem_toFinset.mp h)
      obtain ⟨u,mem,a,b⟩ := liveDirected run yes no
      exact (unique u (subset u mem) a b) ▸ mem
  exact ⟨k,budget.trans (Nat.le_of_eq len),same ▸ run⟩
end Rep63861

open WordEngine PEqualNP.Represents
namespace Rep63861.Orbit
set_option maxHeartbeats 0 in
def MonoViable (mask goal : Word) (s : RowState) : Prop :=
  s.2.1.Nodup ∧ ∃ k ≤ s.1, LiveWord mask goal k 0 s.2.1.toFinset
set_option maxHeartbeats 0 in
def AOChild (mask : Word) (s c : RowState) : Prop :=
  ∃ a b op keep, a < s.2.1.length ∧ a < b ∧ b < s.2.1.length ∧ op < 2 ∧ keep < 4 ∧
    childState mask (gateToken a b op keep) s = some c
set_option maxHeartbeats 0 in
theorem binaryMonoProgress {mask fuel k : Nat} {x y target : Word} {d : Bool} {U : Finset Word}
    {ws : List Word} {history : List (Word × Word × Word)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k 0 (insert (binWord d x y) U)) :
    ∃ child, AOChild mask (fuel, ws, history) child ∧ MonoViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : RowState := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, hab, hb, ?_, keepLt, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k 0 (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail
set_option maxHeartbeats 0 in
theorem monoProgress {mask : Nat} {target : Word} {state : RowState}
    (width : state.2.1.length ≤ 64) (h : MonoViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, AOChild mask state child ∧ MonoViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,impossible,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · omega
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryMonoProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k 0 (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryMonoProgress nd width cap eq' xy.symm (by omega) fresh' tail'
set_option maxHeartbeats 0 in
def coverAt (n : Nat) (ws : List Word) : Word :=
  List.rec 0 (fun w _ acc => if w.testBit n then acc else w ||| acc) ws
set_option maxHeartbeats 0 in
theorem coverAt_bit {w : Word} {ws : List Word} {p n : Nat}
    (member : w ∈ ws) (pos : w.testBit p = true) (neg : w.testBit n = false) :
    (coverAt n ws).testBit p = true := by
  induction ws with
  | nil => simp at member
  | cons x xs ih =>
    change (if x.testBit n then coverAt n xs else x ||| coverAt n xs).testBit p = true
    rcases List.mem_cons.mp member with rfl | tail
    · simp [neg, Nat.testBit_or, pos]
    · cases x.testBit n <;> simp [Nat.testBit_or, ih tail]
set_option maxHeartbeats 0 in
theorem coverAt_live {mask goal : Word} {ws : List Word} {k n : Nat}
    (live : LiveWord mask goal k 0 ws.toFinset) (neg : goal.testBit n = false) :
    goal &&& coverAt n ws = goal := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_and]
  cases h : goal.testBit p with
  | false => rfl
  | true =>
    obtain ⟨w,mem,one,zero⟩ := liveDirected live h neg
    simp [coverAt_bit (List.mem_toFinset.mp mem) one zero]
set_option maxHeartbeats 0 in
def basicCut (goal : Word) (neg : List Nat) (s : RowState) : Bool :=
  decide (s.1+1 < s.2.1.length) ||
    neg.any (fun n => (goal &&& coverAt n s.2.1) != goal)
set_option maxHeartbeats 0 in
theorem basicOpen {mask goal : Word} {neg : List Nat} {s : RowState}
    (negative : ∀ n ∈ neg, goal.testBit n = false) (v : MonoViable mask goal s) :
    basicCut goal neg s = false := by
  obtain ⟨nd,k,cap,live⟩ := v
  have size := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at size
  simp only [basicCut, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    List.any_eq_false, bne_iff_ne, ne_eq]
  constructor
  · omega
  · intro n mem
    simp [coverAt_live live (negative n mem)]
set_option maxHeartbeats 0 in
abbrev Table := Nat → Option RowState
set_option maxHeartbeats 0 in
abbrev EdgeCut := Nat → Nat → RowState → Bool
set_option maxHeartbeats 0 in
def pass (m g : Word) (neg : List Nat) (states : Table) (count : Nat)
    (moves : Array WordMove) (links : DagLinks) (cut : EdgeCut) (i : Nat)
    (s : RowState) (a b op keep : Nat) : Bool :=
  let tok := gateToken a b op keep
  match childState m tok s with
  | none => true
  | some c => basicCut g neg c || cut i tok c || dagRef count states moves links i tok c
set_option maxHeartbeats 0 in
def scan (m g : Word) (neg : List Nat) (states : Table) (count : Nat)
    (moves : Array WordMove) (links : DagLinks) (cut : EdgeCut) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some s =>
    let n := s.2.1.length
    dagStateOK m s.2.1 && decide (n ≤ 64) && !(s.2.1.contains g) &&
    treeBlock 0 n (fun a => treeBlock (a+1) (n-(a+1)) (fun b =>
      treeBlock 0 2 (fun op => treeBlock 0 4 (pass m g neg states count moves links cut i s a b op))))
set_option maxHeartbeats 0 in
theorem tableSound {m g : Word} {width count : Nat} {neg : List Nat} {states : Table}
    {moves : Array WordMove} {links : DagLinks} {cut : EdgeCut}
    (mb : Masked (fullMask width) m) (autos : DagMovesOK m g width moves)
    (negative : ∀ n ∈ neg, g.testBit n = false)
    (cutOpen : ∀ i tok s, MonoViable m g s → cut i tok s = false)
    (checked : ∀ i < count, scan m g neg states count moves links cut i = true) :
    ∀ fuel i s, i < count → states i = some s → s.1 = fuel →
      ∀ k ≤ fuel, ¬ LiveWord m g k 0 s.2.1.toFinset := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro i s hi row cap k fit live
    have h := checked i hi
    simp only [scan, row, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨nd,masked⟩ := dagStateOKSpec h.1.1.1
    rcases monoProgress h.1.1.2 ⟨nd,k,cap ▸ fit,live⟩ with hit | ⟨c,edge,v⟩
    · simpa [hit] using h.1.2
    obtain ⟨a,b,op,keep,ha,hab,hb,hop,hkeep,ev⟩ := edge
    have aa := treeBlock_at h.2 (i := a) (Nat.zero_le _) (by simpa using ha)
    have bb := treeBlock_at aa (i := b) (by omega) (by omega)
    have oo := treeBlock_at bb (i := op) (Nat.zero_le _) (by simpa using hop)
    have kk := treeBlock_at oo (i := keep) (Nat.zero_le _) (by simpa using hkeep)
    simp only [pass, ev, basicOpen negative v, cutOpen _ _ _ v, Bool.false_or] at kk
    obtain ⟨less,cm⟩ := childStateData ev masked
    obtain ⟨_,j,fit',plan⟩ := v
    obtain ⟨dest,saved,inRange,lookup,eq,tail⟩ := dagLinked mb autos cm kk plan
    exact ih c.1 (cap ▸ less) dest saved inRange lookup eq j fit' tail
set_option maxHeartbeats 0 in
def diagonal : List Nat := []
set_option maxHeartbeats 0 in
theorem lowerFromTable {fuel count root : Nat} {states : Table} {s : RowState}
    {moves : Array WordMove} {links : DagLinks} {cut : EdgeCut}
    (autos : DagMovesOK (fullMask 25) T 25 moves)
    (cuts : ∀ i tok c, MonoViable (fullMask 25) T c → cut i tok c = false)
    (checked : ∀ i < count, scan (fullMask 25) T diagonal states count moves links cut i = true)
    (bound : root < count) (lookup : states root = some s) (budget : s.1 = fuel)
    (bank : s.2.1.toFinset = stock.toFinset) : ¬ RepSizeAtMost posted fuel := by
  rintro ⟨C,legal,size,right⟩
  obtain ⟨k,fit,run⟩ := representation_live C legal right
  rw [←bank] at run
  exact tableSound (m := fullMask 25) (by unfold Masked; decide +kernel) autos
    (by decide +kernel : ∀ n ∈ diagonal, T.testBit n = false) cuts checked fuel root s bound
    lookup budget k (fit.trans size) run
end Rep63861.Orbit

open WordEngine
namespace Rep63861.Geometry
open Rep63861.Orbit
set_option maxHeartbeats 0 in
def forcesAt (goal : Word) (ws : List Word) (w : Word) (p n : Nat) : Bool :=
  goal.testBit p && !goal.testBit n &&
    ws.all (fun v => v == w || !v.testBit p || v.testBit n)
set_option maxHeartbeats 0 in
theorem forcedAnswer {g : Word} {ws : List Word} {w : Word} {p n : Nat}
    {f : Nat → Nat → Word}
    (legal : ∀ p n, g.testBit p = true → g.testBit n = false →
      f p n ∈ ws.toFinset ∧ (f p n).testBit p = true ∧ (f p n).testBit n = false)
    (h : forcesAt g ws w p n = true) :
    g.testBit p = true ∧ g.testBit n = false ∧ f p n = w := by
  simp only [forcesAt, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨mem,on,off⟩ := legal _ _ h.1.1 h.1.2
  have v := List.all_eq_true.mp h.2 _ (List.mem_toFinset.mp mem)
  exact ⟨h.1.1,h.1.2,by simpa [on,off] using v⟩
set_option maxHeartbeats 0 in
def overlap (g : Word) (ws : List Word) (x y : Word) (p n px nx py ny : Nat) : Bool :=
  x != y && forcesAt g ws x p nx && forcesAt g ws x px n &&
  forcesAt g ws y p ny && forcesAt g ws y py n
set_option maxHeartbeats 0 in
theorem overlapImpossible {g : Word} {ws : List Word} {x y p n px nx py ny : Nat}
    (kw : KWPartition g ws.toFinset) : overlap g ws x y p n px nx py ny = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨f,legal,box⟩ := kw
  simp only [overlap, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨ne,a⟩,b⟩,c⟩,d⟩ := h
  obtain ⟨pos,nnx,xa⟩ := forcedAnswer legal a
  obtain ⟨ppx,neg,xb⟩ := forcedAnswer legal b
  obtain ⟨_,nny,ya⟩ := forcedAnswer legal c
  obtain ⟨ppy,_,yb⟩ := forcedAnswer legal d
  have X := box p nx px n pos ppx nnx neg (xa.trans xb.symm)
  have Y := box p ny py n pos ppy nny neg (ya.trans yb.symm)
  exact ne ((X.trans xa).symm.trans (Y.trans ya))
set_option maxHeartbeats 0 in
theorem tightPartition {m g : Word} {s : RowState} (live : MonoViable m g s)
    (tight : s.2.1.length = s.1+1) : KWPartition g s.2.1.toFinset := by
  obtain ⟨nd,k,fit,run⟩ := live
  have sz := (liveWordSize run).2
  have card := List.toFinset_card_of_nodup nd
  apply kwFromLive run
  omega
set_option maxHeartbeats 0 in
def rectangleReject (g : Word) (s : RowState) (code : Nat) : Bool :=
  let field := unpack code 5
  (s.2.1.length == s.1+1) &&
  overlap g s.2.1 (s.2.1.getD (field 0) 0) (s.2.1.getD (field 1) 0)
    (field 2) (field 3) (field 4) (field 5) (field 6) (field 7)
set_option maxHeartbeats 0 in
theorem rectangleOpen {m g : Word} {s : RowState} (code : Nat)
    (live : MonoViable m g s) : rectangleReject g s code = false := by
  unfold rectangleReject
  by_cases t : s.2.1.length = s.1+1
  · simp [t,overlapImpossible (tightPartition live t)]
  · simp [t]
end Rep63861.Geometry

open WordEngine
namespace Rep63861.Project
def Pool (g : Word) : Nat → Finset Word → Prop
  | 0, s => g ∈ s
  | n+1, s => Pool g n s ∨ ∃ a ∈ s, ∃ b ∈ s, ∃ d, Pool g n (insert (binWord d a b) s)
theorem weakenPool {g : Word} {n s q} (sub : s ⊆ q) (h : Pool g n s) : Pool g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,b,hb,d,run⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) run⟩
theorem maskedAO {mask goal : Word} {k s} (run : LiveWord mask goal k 0 s) (m : Word) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ Pool (goal &&& m) n (projectedStock m s) := by
  induction k generalizing s with
  | zero =>
    have es := run.2.1
    subst s
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | succ k ih =>
    rcases run with ⟨v,u,a,impossible,_⟩ | ⟨u,a,b,d,eq,pa,pb,ab,fresh,tail⟩
    · omega
    subst s
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih tail
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,weakenPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr ⟨a &&& m,?_,b &&& m,?_,d,weakenPool ?_ built⟩⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto
theorem toBuild {m g : Word} {n s} {stock : List Word}
    (sources : ∀ x ∈ s, AvailableWord m stock x) (h : Pool g n s) :
    ∃ vs, vs.length ≤ n ∧ AOBuild m stock vs ∧ AvailableWord m (vs ++ stock) g := by
  induction n generalizing s stock with
  | zero => exact ⟨[],by simp,True.intro,sources g h⟩
  | succ n ih =>
    rcases h with h | ⟨a,ha,b,hb,d,h⟩
    · obtain ⟨vs,len,built,hit⟩ := ih sources h; exact ⟨vs,by omega,built,hit⟩
    · let z := binWord d a b
      have sub : ∀ x ∈ insert z s, AvailableWord m (z::stock) x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun v hv => Or.inr (Or.inr (List.mem_cons_of_mem _ hv))) (sources _ hx)
      obtain ⟨vs,len,built,hit⟩ := ih sub h
      refine ⟨z::vs,by simp; omega,⟨⟨a,b,sources _ ha,sources _ hb,?_⟩,built⟩,?_⟩
      · cases d <;> simp [z,binWord]
      · rcases hit with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simpa [List.mem_append,List.mem_cons,or_left_comm,or_assoc] using h))
theorem appendAO {mask : Word} {stock xs ys : List Word} (left : AOBuild mask stock xs)
    (right : AOBuild mask (xs ++ stock) ys) : AOBuild mask stock (xs ++ ys) := by
  induction xs generalizing stock with
  | nil => exact right
  | cons x xs ih =>
    refine ⟨left.1, ih left.2 (aoWeaken ?_ right)⟩
    intro w hw
    exact Or.inr (Or.inr (by simpa [List.mem_append,List.mem_cons,or_assoc,or_left_comm] using hw))
theorem cut {mask goal m k S stock prep floor} (run : LiveWord mask goal k 0 S)
    (proper : ¬ maskedFlat m goal) (built : AOBuild m stock prep)
    (supply : ∀ x ∈ projectedStock m S, AvailableWord m (prep ++ stock) x)
    (lower : AOLower m stock (goal &&& m) floor) :
    floor + (flatSet m S).card ≤ prep.length + k := by
  obtain ⟨n,len,red⟩ := maskedAO run m proper
  obtain ⟨vs,cap,prog,hit⟩ := toBuild supply red
  have total := appendAO built prog
  have hit' : AvailableWord m ((prep++vs)++stock) (goal &&& m) := by
    rcases hit with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by simpa [List.mem_append,or_left_comm,or_comm,or_assoc] using h))
  have bound := lower _ total hit'
  simp only [List.length_append] at bound
  omega
end Rep63861.Project

open WordEngine
namespace Rep63861.Project
def oneAO (stock : List Word) (w : Word) : Bool :=
  stock.any fun a => stock.any fun b => (a &&& b == w) || (a ||| b == w)
theorem oneAO_spec {m : Word} {stock w} (h : oneAO stock w) : AO m stock w := by
  obtain ⟨a,ha,ok⟩ := List.any_eq_true.mp h
  obtain ⟨b,hb,ok⟩ := List.any_eq_true.mp ok
  have eq := Bool.or_eq_true_iff.mp ok
  exact ⟨a,b,Or.inr (Or.inr ha),Or.inr (Or.inr hb),eq.elim (fun e => Or.inl (eq_of_beq e).symm)
    (fun e => Or.inr (eq_of_beq e).symm)⟩
def cheapPrep (m : Word) (stock : List Word) : List Word → Option (List Word)
  | [] => some []
  | w::ws =>
    if availableB m stock w then cheapPrep m stock ws
    else if oneAO stock w then (cheapPrep m (w::stock) ws).map (w::·)
    else none
theorem inLarger {m w : Word} {xs raw : List Word} (h : AvailableWord m raw w) :
    AvailableWord m (xs ++ raw) w :=
  availableWeaken (fun _ hw => Or.inr (Or.inr (List.mem_append_right _ hw))) h
theorem cheapPrep_spec {m : Word} {stock needed vs}
    (h : cheapPrep m stock needed = some vs) :
    AOBuild m stock vs ∧ ∀ w ∈ needed, AvailableWord m (vs++stock) w := by
  induction needed generalizing stock vs with
  | nil =>
    obtain rfl := Option.some.inj h
    exact ⟨True.intro,by simp⟩
  | cons w ws ih =>
    simp only [cheapPrep] at h
    split at h
    · rename_i present
      obtain ⟨built,covered⟩ := ih h
      refine ⟨built,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact inLarger (availableB_spec.mp present)
      · exact covered _ hv
    · split at h
      · rename_i step
        cases he : cheapPrep m (w::stock) ws with
        | none => simp [he] at h
        | some more =>
          simp [he] at h
          subst vs
          obtain ⟨built,covered⟩ := ih he
          refine ⟨⟨oneAO_spec step,built⟩,?_⟩
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact Or.inr (Or.inr (by simp))
          · apply availableWeaken (small := more++w::stock) (big := (w::more)++stock) _ (covered v hv)
            intro x hx
            exact Or.inr (Or.inr (by simpa [List.mem_append,List.mem_cons,or_assoc,or_left_comm] using hx))
      · contradiction
def cheapCut (m : Word) (low fuel : Nat) (stock ws : List Word) : Bool :=
  let needed := ws.map (· &&& m)
  match cheapPrep m stock needed with
  | none => false
  | some vs => decide (vs.length + fuel < low + flatCount m ws)
theorem cheapCut_sound {m mask goal low fuel stock ws k}
    (lower : AOLower m stock (goal &&& m) low) (proper : ¬ maskedFlat m goal)
    (nd : ws.Nodup) (hk : k ≤ fuel) (close : cheapCut m low fuel stock ws = true) :
    ¬ LiveWord mask goal k 0 ws.toFinset := by
  intro run
  unfold cheapCut at close
  cases he : cheapPrep m stock (ws.map (· &&& m)) with
  | none => simp [he] at close
  | some vs =>
    simp [he] at close
    obtain ⟨built,covered⟩ := cheapPrep_spec he
    have source : ∀ w ∈ projectedStock m ws.toFinset, AvailableWord m (vs++stock) w := by
      intro w hw
      simp only [projectedStock,visibleWords,Finset.mem_insert,Finset.mem_image,List.mem_toFinset] at hw
      rcases hw with rfl | rfl | ⟨v,hv,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact covered _ (List.mem_map_of_mem hv)
    have bound := cut run proper built source lower
    rw [flatCountCard m nd] at close
    omega
end Rep63861.Project

open WordEngine
namespace Rep63861.Project
theorem lowerFromPrep {m goal low : Word} {raw derived prep : List Word}
    (h : cheapPrep m raw derived = some prep) (floor : AOLower m raw goal low) :
    AOLower m derived goal (low-prep.length) := by
  obtain ⟨built,supply⟩ := cheapPrep_spec h
  intro vs prog hit
  have combined := appendAO built (aoWeaken supply prog)
  have hv : AvailableWord m ((prep++vs)++raw) goal := by
    rcases hit with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases List.mem_append.mp h with hy | hy
      · exact Or.inr (Or.inr (by simp [List.mem_append,hy]))
      · exact availableWeaken (small := prep++raw) (big := (prep++vs)++raw)
          (fun a ha => Or.inr (Or.inr (by simpa only [List.mem_append] using
            (show (a ∈ prep ∨ a ∈ vs) ∨ a ∈ raw from (List.mem_append.mp ha).elim
              (fun h => Or.inl (Or.inl h)) Or.inr)))) (supply goal hy)
  have bound := floor _ combined hv
  simp only [List.length_append] at bound
  omega
abbrev Minor := Word × Nat × List Word
def Minor.mask (x : Minor) : Word := x.1
def Minor.low (x : Minor) : Nat := x.2.1
def Minor.raw (x : Minor) : List Word := x.2.2
def Minor.Valid (goal : Word) (q : Minor) : Prop :=
  ¬ maskedFlat q.mask goal ∧ AOLower q.mask q.raw (goal &&& q.mask) q.low
def bankCut (minors : Array Minor) (hint : Nat → Nat → Nat) : Orbit.EdgeCut :=
  fun i tok s =>
    match minors[hint i tok]? with
    | none => false
    | some q => cheapCut q.mask q.low s.1 q.raw s.2.1
theorem bankCut_open {goal mask : Word} {minors : Array Minor} {hint : Nat → Nat → Nat}
    (valid : ∀ q ∈ minors, Minor.Valid goal q) (i tok s) (v : Orbit.MonoViable mask goal s) :
    bankCut minors hint i tok s = false := by
  obtain ⟨nd,k,fit,run⟩ := v
  unfold bankCut
  cases h : minors[hint i tok]? with
  | none => rfl
  | some q =>
    have proof := valid q (Array.mem_of_getElem? h)
    exact Bool.eq_false_iff.mpr (fun pos => cheapCut_sound proof.2 proof.1 nd fit pos run)
end Rep63861.Project

open WordEngine
namespace Rep63861.Project
def geometryOrMinor (minors : Array Minor) (hint : Nat → Nat → Nat) : Orbit.EdgeCut :=
  fun i tok s =>
    let code := hint i tok
    if code < 16 then bankCut minors hint i tok s else Geometry.rectangleReject T s (code - 16)
theorem geometryOrMinor_open {mask} {minors : Array Minor} {hint : Nat → Nat → Nat}
    (valid : ∀ q ∈ minors, Minor.Valid T q) (i tok s) (v : Orbit.MonoViable mask T s) :
    geometryOrMinor minors hint i tok s = false := by
  simp only [geometryOrMinor]
  split
  · exact bankCut_open valid i tok s v
  · exact Geometry.rectangleOpen _ v
end Rep63861.Project

open WordEngine
namespace Rep63861.Orbit
abbrev requiredTests (width : Nat) (goal : Word) (ws : List Word) : Prop :=
  ∀ w ∈ ws, ∃ p n : Fin width, goal.testBit p.val = true ∧ goal.testBit n.val = false ∧
    ∀ v ∈ ws, v.testBit p.val = true → v.testBit n.val = false → v = w

theorem lowerStock {m goal width fuel root count raw} {states : Table} {row : RowState}
    {neg : List Nat} {moves : Array WordMove} {links : DagLinks} {cut : EdgeCut}
    (all : ∀ w ∈ raw, Masked m w) (proper : properWord m goal) (needs : requiredTests width goal raw)
    (mb : Masked (fullMask width) m) (autos : DagMovesOK m goal width moves)
    (negative : ∀ n ∈ neg, goal.testBit n = false)
    (cutOpen : ∀ i tok s, MonoViable m goal s → cut i tok s = false)
    (checked : ∀ i < count, scan m goal neg states count moves links cut i = true)
    (index : root < count) (look : states root = some row) (rFuel : row.1 = fuel)
    (exactStock : row.2.1.toFinset = raw.toFinset) : AOLower m raw goal (fuel+1) := by
  intro vs builds hit
  by_contra! h
  obtain ⟨k,S,budget,live,sub⟩ := extractAO all builds hit proper
  have eq : S = raw.toFinset := by
    ext w
    constructor
    · exact fun hw => List.mem_toFinset.mpr (sub _ hw)
    · intro hw
      obtain ⟨p,n,yes,no,only⟩ := needs _ (List.mem_toFinset.mp hw)
      obtain ⟨v,hv,a,b⟩ := liveDirected live yes no
      exact (only v (sub v hv) a b) ▸ hv
  rw [eq,←exactStock] at live
  exact tableSound mb autos negative cutOpen checked fuel root row index look rFuel k (by omega) live
def joined : List Word := [1082431,2165730,4357252,9412872,33047056]
theorem joinedTests : requiredTests 25 T joined := by decide +kernel
end Rep63861.Orbit

namespace Rep63861.Fast
open Orbit Project

def forceN {α : Type} (w : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun v _ => k (v+1)) w
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
@[simp] theorem forceN_eq {α : Type} (w : Nat) (k : Nat → α) : forceN w k = k w := by cases w <;> rfl

def forceList (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun f => f [])
    (fun w _ rest f => forceN w (fun x => rest (fun tail => f (x::tail)))) ws) k
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
@[simp] theorem forceList_eq (ws : List Nat) (k : List Nat → Bool) : forceList ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceN w (fun x => forceList ws (fun tail => k (x::tail))) = _
    rw [forceN_eq,ih]

def tag (g : Nat) : List Nat → Nat → Nat
  | [],_ => 0
  | n::ns,w => (if w.testBit n then 0 else g &&& w) ||| (tag g ns w <<< 25)
def wanted (g : Nat) : List Nat → Nat
  | [] => 0
  | _::ns => g ||| (wanted g ns <<< 25)
def unionTags (t : Nat → Nat) : List Nat → Nat
  | [] => 0
  | w::ws => t w ||| unionTags t ws

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem pack_cons (g n : Nat) (ns ws : List Nat) :
    unionTags (tag g (n::ns)) ws = (g &&& coverAt n ws) ||| (unionTags (tag g ns) ws <<< 25) := by
  induction ws with
  | nil => simp [unionTags,coverAt]
  | cons w ws ih =>
    change tag g (n::ns) w ||| unionTags (tag g (n::ns)) ws =
      (g &&& (if w.testBit n then coverAt n ws else w ||| coverAt n ws)) ||| ((tag g ns w ||| unionTags (tag g ns) ws) <<< 25)
    rw [ih,Nat.shiftLeft_or_distrib,tag]
    cases w.testBit n <;> simp [Nat.and_or_distrib_left,Nat.or_comm,Nat.or_left_comm,Nat.or_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem pack_good (g : Nat) (ns ws : List Nat)
    (h : ∀ n ∈ ns, g &&& coverAt n ws = g) : unionTags (tag g ns) ws = wanted g ns := by
  induction ns with
  | nil => induction ws <;> simp_all [tag,unionTags,wanted]
  | cons n ns ih => rw [pack_cons,h n (by simp),ih (fun j hj => h j (by simp [hj])),wanted]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem unionBits (t : Nat → Nat) (ws : List Nat) (b : Nat) :
    (unionTags t ws).testBit b = true ↔ ∃ w ∈ ws, (t w).testBit b = true := by
  induction ws with
  | nil => simp [unionTags]
  | cons w ws ih => simp [unionTags,Nat.testBit_or,ih]

def without (x y : Nat) : List Nat → List Nat → Nat
  | w::ws,t::ts =>
    if w == x || w == y then without x y ws ts else t ||| without x y ws ts
  | _,_ => 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem without_eq (x y : Nat) (t : Nat → Nat) (ws : List Nat) :
    without x y ws (ws.map t) = unionTags t (ws.filter (fun w => w != x && w != y)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases a : w=x <;> by_cases b : w=y <;> simp [without,unionTags,a,b,ih]

def kept (ws : List Nat) (x y k : Nat) := keepWord (k.testBit 1) y (keepWord (k.testBit 0) x ws)
def combined (base tx ty tz k : Nat) :=
  base ||| (if k.testBit 0 then tx else 0) ||| (if k.testBit 1 then ty else 0) ||| tz

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem childTags (t : Nat → Nat) (ws : List Nat) (x y z k : Nat)
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (ne : x ≠ y) :
    unionTags t (insertWord z (kept ws x y k)) =
      combined (without x y ws (ws.map t)) (t x) (t y) (t z) k := by
  rw [without_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [combined,Nat.testBit_or,Bool.or_eq_true,unionBits,List.mem_filter,Bool.and_eq_true,
    bne_iff_ne,insertWordMem,kept,keepWord]
  cases k.testBit 0 <;> cases k.testBit 1 <;> simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_testBit,
    nd.mem_erase_iff,(nd.erase x).mem_erase_iff] <;> grind

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem insertLength (z : Nat) (ws : List Nat) : (insertWord z ws).length = ws.length+1 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (if z ≤ w then z::w::ws else w::insertWord z ws).length = _
    split <;> simp [ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem block_of {lo n : Nat} {f : Nat → Bool}
    (all : ∀ j, lo ≤ j → j < lo+n → f j = true) : treeBlock lo n f = true := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    change (f lo && treeBlock (lo+1) n f) = true
    exact Bool.and_eq_true_iff.mpr ⟨all _ le_rfl (by omega),ih (fun j a b => all j (by omega) (by omega))⟩

def direct (m g : Nat) (ns : List Nat) (i : Nat) (s : RowState)
    (finish : Nat → RowState → Bool) : Bool :=
  let fuel := s.1
  forceList s.2.1 fun ws =>
    let n := ws.length
    dagStateOK m ws && decide (n ≤ 64) && !(ws.contains g) &&
    (fuel == 0 || forceN (wanted g ns) (fun full =>
      forceList (ws.map (tag g ns)) fun tags =>
      treeBlock 0 n fun a =>
      forceN (ws.getD a 0) fun x =>
      forceN (tags.getD a 0) fun tx =>
      treeBlock (a+1) (n-(a+1)) fun b =>
      forceN (ws.getD b 0) fun y =>
      forceN (tags.getD b 0) fun ty =>
      forceN (without x y ws tags) fun base =>
      treeBlock 0 2 fun op =>
      forceN (if op == 0 then x &&& y else x ||| y) fun z =>
      z == 0 || z == m || ws.contains z ||
      forceN (tag g ns z) (fun tz =>
      treeBlock 0 4 fun k =>
        let rest := kept ws x y k
        decide (fuel-1+1 < rest.length+1) ||
        (combined base tx ty tz k != full) ||
        forceList (insertWord z rest) (fun bank => finish (gateToken a b op k) (fuel-1,bank,(z,x,y)::s.2.2)))))

end Rep63861.Fast

namespace Rep63861.Fast
open Orbit Project

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem getTag (f : Nat → Nat) (ws : List Nat) (a : Nat) (ha : a < ws.length) :
    (ws.map f).getD a 0 = f (ws.getD a 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using ha),List.getD_eq_getElem _ _ ha,List.getElem_map]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem direct_pass {m g i : Nat} {ns : List Nat} {s : RowState} {finish : Nat → RowState → Bool}
    (ok : direct m g ns i s finish = true)
    {bank : Table} {count : Nat} {moves : Array WordMove} {lk : DagLinks} {cut : EdgeCut}
    (sound : ∀ tok c, finish tok c = true →
      (cut i tok c || dagRef count bank moves lk i tok c) = true)
    {a b op k : Nat} (hab : a<b) (hb : b<s.2.1.length) (ho : op<2) (hk : k<4) :
    pass m g ns bank count moves lk cut i s a b op k = true := by
  obtain ⟨fuel,ws,history⟩ := s
  change b < ws.length at hb
  simp only [direct,forceList_eq,forceN_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨stateOK,width⟩,_⟩,all⟩ := ok
  change ws.length ≤ 64 at width
  have nd := (dagStateOKSpec stateOK).1
  have ha := hab.trans hb
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else x ||| y
  let rest := kept ws x y k
  have fields := gateTokenFields (a:=a) (b:=b) (op:=op) (keep:=k) (by omega) (by omega) hk
  obtain ⟨kE,oE,aE,bE⟩ := fields
  have nop : op ≠ 2 := by omega
  have output : (if op == 0 then x &&& y else if op == 1 then x ||| y else m ^^^ x) = z := by
    rcases (show op=0 ∨ op=1 by omega) with rfl|rfl <;> rfl
  have cell : childState m (gateToken a b op k) (fuel,ws,history) =
      (if fuel == 0 then none else if z == 0 || z == m || ws.contains z then none else
        some (fuel-1,insertWord z rest,(z,x,y)::history)) := by
    simp only [childState,kE,oE,aE,bE,show ¬ b≥ws.length by omega,decide_false,
      show ¬ a≥b by omega,nop,beq_eq_false_iff_ne.mpr nop,Bool.false_eq_true,
      ↓reduceIte,Bool.or_false,Bool.false_or]
    change (if fuel == 0 then none else
      if _ then none else some _) = _
    simp only [← output,z,x,y,rest,kept,keepWord,nop, Bool.false_or,beq_eq_false_iff_ne.mpr nop]
  rw [pass,cell]
  by_cases dead : fuel = 0
  · simp [dead]
  rw [if_neg (show ¬ (fuel == 0) = true by simpa using dead)]
  by_cases stale : (z == 0 || z == m || ws.contains z) = true
  · rw [if_pos stale]
  rw [if_neg stale]
  have all' := (Bool.or_eq_true_iff.mp all).resolve_left (by simpa using dead)
  have A := treeBlock_at all' (i:=a) (by omega) (by simpa using ha)
  have B := treeBlock_at A (i:=b) (by omega) (by omega)
  have O := treeBlock_at B (i:=op) (by omega) (by simpa using ho)
  change ((z == 0 || z == m || ws.contains z) || treeBlock 0 4 _) = true at O
  have K := treeBlock_at ((Bool.or_eq_true_iff.mp O).resolve_left stale) (i:=k) (by omega) (by simpa using hk)
  rw [getTag _ _ _ ha,getTag _ _ _ hb] at K
  change (decide (fuel-1+1 < rest.length+1) ||
    (combined (without x y ws (ws.map (tag g ns))) (tag g ns x) (tag g ns y) (tag g ns z) k != wanted g ns)
    || finish (gateToken a b op k) (fuel-1,insertWord z rest,(z,x,y)::history)) = true at K
  let c : RowState := (fuel-1,insertWord z rest,(z,x,y)::history)
  change (basicCut g ns c || cut i _ c || dagRef count bank moves lk i _ c) = true
  by_cases closed : basicCut g ns c = true
  · simp [closed]
  have openC : basicCut g ns c = false := Bool.eq_false_iff.mpr closed
  simp only [basicCut,Bool.or_eq_false_iff,decide_eq_false_iff_not,List.any_eq_false,bne_iff_ne,
    Bool.not_eq_true',bne_eq_false_iff_eq] at openC
  have len : ¬fuel-1+1 < rest.length+1 := by
    have l := openC.1
    change ¬fuel-1+1 < (insertWord z rest).length at l
    rwa [insertLength] at l
  have pack := pack_good g ns c.2.1 (by intro n hn; simpa using openC.2 n hn)
  have memx : x ∈ ws := by dsimp [x]; rw [List.getD_eq_getElem _ _ ha];exact List.getElem_mem _
  have memy : y ∈ ws := by dsimp [y]; rw [List.getD_eq_getElem _ _ hb];exact List.getElem_mem _
  have ne : x ≠ y := by
    unfold x y
    rw [List.getD_eq_getElem _ _ ha,List.getD_eq_getElem _ _ hb]
    intro eq
    have eqidx := nd.getElem_inj.mp eq
    omega
  change unionTags (tag g ns) (insertWord z (kept ws x y k)) = _ at pack
  rw [childTags _ ws x y z k nd memx memy ne] at pack
  have good := sound _ c (by simpa [len,pack] using K)
  simpa [Bool.eq_false_iff.mpr closed] using good


def directCheck (m g : Nat) (ns : List Nat) (bank : Table) (count : Nat)
    (moves : Array WordMove) (lk : DagLinks) (cut : EdgeCut) (i : Nat) : Bool :=
  match bank i with
  | none => false
  | some s => direct m g ns i s (fun tok c => cut i tok c || dagRef count bank moves lk i tok c)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem directCheck_sound {m g : Nat} {ns : List Nat} {bank : Table} {count : Nat}
    {moves : Array WordMove} {lk : DagLinks} {cut : EdgeCut} {i : Nat}
    (ok : directCheck m g ns bank count moves lk cut i = true) :
    scan m g ns bank count moves lk cut i = true := by
  cases hr : bank i with
  | none => simp [directCheck, hr] at ok
  | some s =>
    simp only [directCheck, hr] at ok
    have top := ok
    simp only [direct, forceList_eq, forceN_eq, Bool.and_eq_true] at top
    simp only [scan, hr, Bool.and_eq_true]
    refine ⟨top.1, block_of fun a _ ha => block_of fun b hb hb' => block_of fun op _ hop => block_of fun k _ hk => ?_⟩
    exact direct_pass ok (fun _ _ h => h) (by omega) (by omega) (by omega) (by omega)
end Rep63861.Fast

open WordEngine Rep63861 Rep63861.Orbit Rep63861.Project Rep63861.Fast
namespace Certs
namespace M3
def mask : Word := 7399
def goal : Word := 5218
def raw : List Word := [7,224,7168,1057,2114,4228]
def neg : List Nat := [0,2,7,11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def rectCode (k : Nat) : Nat := unpack 0x59441018623a806594413a806594203856501881385650188038565018613856501860385650184038406594201056501862031653a8a2031653a8810316512880019653a882019653846101965384410184a594810184a594610184a59441005653a882005653a8610056512860 40 k
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state0 (i : Nat) : Option RowState :=
  let h := unpack 0x2222000f110006888002a5500102a80059540018aa000066 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x38840010e4000210800001c00388400108700021080003800038840010840002138000380003884001084000210800038000000e001c000008720002108000842000007000e00000421c0010840004210000700007000002108000842000213800038000380000108400042100010840001c0000007 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge0 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xd0788ee1c2d6ccb1503010 0x82602682001e83801284662683e31d82201d83a62683e31d82e01d84893284462982832a83032900e32884803284602a84802900c02884201e84801d00a01c82401282663682863500e63483202a82801a84a01284663684663500c63483c32983402983a93283a63683a63500a63483c32982c029848c3e84894284894100894084063582a33683633500633484603684803500403484802683e01e84801d00201c836012 11 5 13 10 1 6 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def states (i : Nat) : Option RowState := state0 i
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge (i tok : Nat) : Option DagLink := edge0 i tok
def links (i tok : Nat) : Option DagLink :=
  match edge i tok with
  | some (d, 0) => some (d, 0)
  | _ => none
def minors : Array Minor := #[]
theorem autos : DagMovesOK mask goal 25 (dagMoves ([] : List (DagMoveRecord 25))) := by
  intro i m hm; simp [dagMoves] at hm
theorem valid : ∀ q ∈ minors, Minor.Valid goal q := by intro q hq; simp [minors] at hq
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def cut (i tok : Nat) (s : RowState) : Bool :=
  match edge i tok with
  | some (c, 1) =>
    if c < 16 then
      match minors[c]? with
      | none => false
      | some q => cheapCut q.mask q.low s.1 q.raw s.2.1
    else
      Geometry.rectangleReject goal s (rectCode (c - 16))
  | _ => false
theorem cutOpen (i tok s) (v : MonoViable mask goal s) : cut i tok s = false := by
  unfold cut
  split
  · split
    · split
      · rfl
      · rename_i hm
        obtain ⟨nd, k, fit, run⟩ := v
        have proof := valid _ (Array.mem_of_getElem? hm)
        exact Bool.eq_false_iff.mpr (fun pos => cheapCut_sound proof.2 proof.1 nd fit pos run)
    · exact Geometry.rectangleOpen _ v
  · rfl
def check := directCheck mask goal neg states 8 #[] links cut
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem blk0 : treeBlock 0 8 check = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem scanned : treeBlock 0 8 check = true := blk0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem lower : AOLower mask raw goal 7 := by
  refine lowerStock (states := states) (count := 8) (root := 0) (fuel := 6)
    (stockMaskedOfCheck (by decide +kernel)) (by unfold properWord; decide +kernel) (by decide +kernel)
    (by unfold Masked; decide +kernel) autos (by decide +kernel)
    cutOpen
    (fun i hi => directCheck_sound (treeBlock_at scanned (Nat.zero_le i) (by simpa using hi)))
    (by decide) rfl rfl (by decide +kernel)
end M3

namespace M3sw
def mask : Word := 360811
def goal : Word := 295010
def raw : List Word := [11,352,360448,32801,65602,262408]
def neg : List Nat := [0,3,8,16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def rectCode (k : Nat) : Nat := unpack 0x814610186243c068144143c0681420406050188140605018804060501861406050186040605018404040681420186050186204a0543ca204a0543c8104a051bc8001a0543c8201a054046101a05404410186f814810186f814610186f814410060543c820060543c61006051bc60 40 k
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state0 (i : Nat) : Option RowState :=
  let h := unpack 0x2222000f110006888002a5500102a80059540018aa000066 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0xb0084040168004010800002c0b008404010b00401080005800b008404010800401580005800b008404010800401080005800000160580000200b4004010801004200000b02c000010042c0200840080210000b0016000008021001004200401580005800b000004010800802100200840002c000000b 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge0 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xd0788ee1c2d6ccb1503010 0x82602682001e83801284662683e31d82201d83a62683e31d82e01d84893284462982832a83032900e32884803284602a84802900c02884201e84801d00a01c82401282663682863500e63483202a82801a84a01284663684663500c63483c32983402983a93283a63683a63500a63483c32982c029848c3e84894284894100894084063582a33683633500633484603684803500403484802683e01e84801d00201c836012 11 5 13 10 1 6 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def states (i : Nat) : Option RowState := state0 i
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge (i tok : Nat) : Option DagLink := edge0 i tok
def links (i tok : Nat) : Option DagLink :=
  match edge i tok with
  | some (d, 0) => some (d, 0)
  | _ => none
def minors : Array Minor := #[]
theorem autos : DagMovesOK mask goal 25 (dagMoves ([] : List (DagMoveRecord 25))) := by
  intro i m hm; simp [dagMoves] at hm
theorem valid : ∀ q ∈ minors, Minor.Valid goal q := by intro q hq; simp [minors] at hq
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def cut (i tok : Nat) (s : RowState) : Bool :=
  match edge i tok with
  | some (c, 1) =>
    if c < 16 then
      match minors[c]? with
      | none => false
      | some q => cheapCut q.mask q.low s.1 q.raw s.2.1
    else
      Geometry.rectangleReject goal s (rectCode (c - 16))
  | _ => false
theorem cutOpen (i tok s) (v : MonoViable mask goal s) : cut i tok s = false := by
  unfold cut
  split
  · split
    · split
      · rfl
      · rename_i hm
        obtain ⟨nd, k, fit, run⟩ := v
        have proof := valid _ (Array.mem_of_getElem? hm)
        exact Bool.eq_false_iff.mpr (fun pos => cheapCut_sound proof.2 proof.1 nd fit pos run)
    · exact Geometry.rectangleOpen _ v
  · rfl
def check := directCheck mask goal neg states 8 #[] links cut
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem blk0 : treeBlock 0 8 check = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem scanned : treeBlock 0 8 check = true := blk0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem lower : AOLower mask raw goal 7 := by
  refine lowerStock (states := states) (count := 8) (root := 0) (fuel := 6)
    (stockMaskedOfCheck (by decide +kernel)) (by unfold properWord; decide +kernel) (by decide +kernel)
    (by unfold Masked; decide +kernel) autos (by decide +kernel)
    cutOpen
    (fun i hi => directCheck_sound (treeBlock_at scanned (Nat.zero_le i) (by simpa using hi)))
    (by decide) rfl rfl (by decide +kernel)
end M3sw

namespace M43
def mask : Word := 236775
def goal : Word := 37986
def raw : List Word := [7,224,7168,229376,33825,67650,135300]
def neg : List Nat := [0,2,7,11,16,17]
def rectCode (_ : Nat) : Nat := 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state0 (i : Nat) : Option RowState :=
  let h := unpack 0x77 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0xe000004210801084200421080070000001c0000007 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge0 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0x19 0x800f4e800f4d800f4c800c4e800c4d800c4c80094980094180064d80063d80063680063580063480034d80034280034180034080004280004180004080003280002a800029800028800012 5 5 13 10 1 6 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def states (i : Nat) : Option RowState := state0 i
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge (i tok : Nat) : Option DagLink := edge0 i tok
def links (i tok : Nat) : Option DagLink :=
  match edge i tok with
  | some (d, 0) => some (d, 0)
  | _ => none
def minors : Array Minor := #[(M3.mask, 7, M3.raw)]
theorem autos : DagMovesOK mask goal 25 (dagMoves ([] : List (DagMoveRecord 25))) := by
  intro i m hm; simp [dagMoves] at hm
theorem valid : ∀ q ∈ minors, Minor.Valid goal q := by
  intro q hq
  simp only [minors, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  refine ⟨by unfold maskedFlat; decide +kernel, ?_⟩
  simpa [Minor.mask, Minor.raw, Minor.low, show goal &&& M3.mask = M3.goal by decide +kernel] using M3.lower
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def cut (i tok : Nat) (s : RowState) : Bool :=
  match edge i tok with
  | some (c, 1) =>
    if c < 16 then
      match minors[c]? with
      | none => false
      | some q => cheapCut q.mask q.low s.1 q.raw s.2.1
    else
      Geometry.rectangleReject goal s (rectCode (c - 16))
  | _ => false
theorem cutOpen (i tok s) (v : MonoViable mask goal s) : cut i tok s = false := by
  unfold cut
  split
  · split
    · split
      · rfl
      · rename_i hm
        obtain ⟨nd, k, fit, run⟩ := v
        have proof := valid _ (Array.mem_of_getElem? hm)
        exact Bool.eq_false_iff.mpr (fun pos => cheapCut_sound proof.2 proof.1 nd fit pos run)
    · exact Geometry.rectangleOpen _ v
  · rfl
def check := directCheck mask goal neg states 1 #[] links cut
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem blk0 : treeBlock 0 1 check = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem scanned : treeBlock 0 1 check = true := blk0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem lower : AOLower mask raw goal 8 := by
  refine lowerStock (states := states) (count := 1) (root := 0) (fuel := 7)
    (stockMaskedOfCheck (by decide +kernel)) (by unfold properWord; decide +kernel) (by decide +kernel)
    (by unfold Masked; decide +kernel) autos (by decide +kernel)
    cutOpen
    (fun i hi => directCheck_sound (treeBlock_at scanned (Nat.zero_le i) (by simpa using hi)))
    (by decide) rfl rfl (by decide +kernel)
end M43

namespace M43sw
def mask : Word := 372075
def goal : Word := 296034
def raw : List Word := [11,352,11264,360448,33825,67650,270600]
def neg : List Nat := [0,3,8,11,13,16]
def rectCode (_ : Nat) : Nat := 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state0 (i : Nat) : Option RowState :=
  let h := unpack 0x77 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x160000084210010842004210800b0000002c000000b 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge0 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0x19 0x800f4a800c4e800c4d800c4c80094180064e80064280064180064080063680063580063480062680034280034180034080031d80004280004180004080003280002a800029800028800012 5 5 13 10 1 6 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def states (i : Nat) : Option RowState := state0 i
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge (i tok : Nat) : Option DagLink := edge0 i tok
def links (i tok : Nat) : Option DagLink :=
  match edge i tok with
  | some (d, 0) => some (d, 0)
  | _ => none
def minors : Array Minor := #[(M3sw.mask, 7, M3sw.raw)]
theorem autos : DagMovesOK mask goal 25 (dagMoves ([] : List (DagMoveRecord 25))) := by
  intro i m hm; simp [dagMoves] at hm
theorem valid : ∀ q ∈ minors, Minor.Valid goal q := by
  intro q hq
  simp only [minors, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  refine ⟨by unfold maskedFlat; decide +kernel, ?_⟩
  simpa [Minor.mask, Minor.raw, Minor.low, show goal &&& M3sw.mask = M3sw.goal by decide +kernel] using M3sw.lower
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def cut (i tok : Nat) (s : RowState) : Bool :=
  match edge i tok with
  | some (c, 1) =>
    if c < 16 then
      match minors[c]? with
      | none => false
      | some q => cheapCut q.mask q.low s.1 q.raw s.2.1
    else
      Geometry.rectangleReject goal s (rectCode (c - 16))
  | _ => false
theorem cutOpen (i tok s) (v : MonoViable mask goal s) : cut i tok s = false := by
  unfold cut
  split
  · split
    · split
      · rfl
      · rename_i hm
        obtain ⟨nd, k, fit, run⟩ := v
        have proof := valid _ (Array.mem_of_getElem? hm)
        exact Bool.eq_false_iff.mpr (fun pos => cheapCut_sound proof.2 proof.1 nd fit pos run)
    · exact Geometry.rectangleOpen _ v
  · rfl
def check := directCheck mask goal neg states 1 #[] links cut
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem blk0 : treeBlock 0 1 check = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem scanned : treeBlock 0 1 check = true := blk0
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem lower : AOLower mask raw goal 8 := by
  refine lowerStock (states := states) (count := 1) (root := 0) (fuel := 7)
    (stockMaskedOfCheck (by decide +kernel)) (by unfold properWord; decide +kernel) (by decide +kernel)
    (by unfold Masked; decide +kernel) autos (by decide +kernel)
    cutOpen
    (fun i hi => directCheck_sound (treeBlock_at scanned (Nat.zero_le i) (by simpa using hi)))
    (by decide) rfl rfl (by decide +kernel)
end M43sw

namespace M4
def mask : Word := 507375
def goal : Word := 300130
def raw : List Word := [15,480,15360,491520,33825,67650,135300,270600]
def neg : List Nat := [0,2,3,7,8,11,13,16,17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def rectCode (k : Nat) : Nat := unpack 0x832216bc626bd65018a46980c3a8626940c428626940c428616940c428416940c428206940c3a8626940c3a8416940c3a8206940c384416940c1a8206940c128416940c128406940c1282069401428626840c8a8416840c3a8416840c128415c80c8a8c25c80c8a8a25c80c8a8a15c80c8a8815c80c884a25c80c884815c80c128a25bc4a030e25bc4a030c25bc4a030c15bc4a030a25bc4a030a15bc0c8a8835bc0c8a8825bc0c8a8625bc0c8a8415bc0c828625bc0c828415bc0c128835bc0c128625bc0c128415bc0c128205980c8a8625980c8a8415962a0186259461018c459461018a35944a030a15944a030835944a030815944a030805944a030605944103083594410308259441030625944103061594410188359441018625940c3a8835940c3a8625940c3a8615940c3a8415940c3a8205940c1a8415940c1a8205940c128625940c128415940c128205844a030815844a030605840c8a8625840c8a8615840c8a8415840c8a8205840c82841430065948143006594614300659460430065944043001594604280669441428066944042806694204280659441428016942040406694204040659460404065944040406594203c90c594833bd65018c13bd65004a03bc46894613bc46894403bc06894613bc06894403bc06814613bc06814413bc06814403bc06594403bc01894403bc01814403a965018613a965018413a965004403a866694413a866694203a806694413a806694203a806594823a806594803a806594623a806594613a806594603a806594413a806594403a806594203a801594603a801594403a8015942038625118a0385a51984038565018e138565018c138565018c038565018a138565018a038565018813856501880385650186138565018603856501841385650184038565018203840689440384066942038406594803840659460384065944038406594201be0a048c51be0a048a41be05048e61be05048c51be05048a41be01048c51be01048a41bd65048c51b0e1594611b0e1594601b0e159441198e16942018565048c518565048a418565018c518565018a404a2643cc304a2543ce304a2543ce204a2543cc204a2543cc104a2543ca104a2543ca004a253bce304a253bcc204a253bcc104a253bca104a251bcc104a2513cc104a2143ca204a0c6bce504a0c6bcc404a0c6bca304a0a6bce204a0a6bcc404a0a6bcc104a0a1bce204a0543ce204a0543cc404a0543cc304a0543cc104a0543ca304a0543ca204a0543ca104a0543ca004a053bcc304a053bcc204a051bcc104a051bca104a016bcc104a016bca304a016bca00496f828c20496f828a40496f828a20496f828810496c6bcc40496c6bca30496c684c40496c684a304961828a1048ef894a3048ef894a2048ef894a1048ef89482048ef89481048e1594810486f894a20486f894a10486f894820486f894810486f894800486f894600486f828c30486f828a20486f828830486f828820486f814830486f814820486a814610484543ca3031a542861031a542841031a542840031a512840031a5128200316f8a8830316f8a8620316f898620316f884620316f884410316f828a20316f828820316f82861031653a883031653a882031653a862031653a861031653a841031653a840031653a8200316538462031651a861031651a841031651a84003165128610316512841031651284003165128200316182881031053a8c2031053a8a20306f128a30306f128a20306f128830306f128820306f128810306f12862030653a8c3030653a8c2030653a8a3030653a8a2030653a8a1030653a882030653a862030653a8610306512881030651286103065128410304a594620304a1bcc2030451bca1030451bc8101a253bcc301a25384a2019a542862019a542841019a540441019a540420019a53a841019a5384410196f8a8620196f884410196540441019653a883019653a882019653a862019653a861019653a84101965384c201965384a201965384820196538462019653846101965384410196538440019653842001965184620196512862019651284101965104410196510420018ef89482018e1894610186f894820186a594810186a5946101861594620184a59460006253bcc3006253bca2006253bca1005a542862005a542841005a542820005a5128410056f8a8620056f8a8410056f89841005653bca3005653bca2005653a862005653a861005653a841005653a820005651bca1005651a862005651a861005651a841005651a8200056512862005651286100565128410056512820004ef89461004ea59462004ea594610046a594820046a594620044a594610044a59460 40 k
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state0 (i : Nat) : Option RowState :=
  let h := unpack 0x364400179e0009d10003e8800174400081e0002110000089 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0xf00000421080108478042108010842003c000000f0000003c0f00000421080108478042108010842003c000000f001e000008421002108400842100210840078000001e000000101e000008421002108400842100210bc010842003c000000f001e000008421002108400842100210bc0078000001e000000781e000008421002108400842100210bc0078000001e003c0000108420042108010842004210800f0000003de0001e003c0000108420042108010842004210800f0000003c000000f 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge0 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0x9e9d86b073a65f29519b38b226a4004d 0x801256804f5a804c5a9e8c590b2c589ca94d9ca94180664d80063d9e46368066350b063480034ea5234d0ae34ca5234180405a80004e9e804d0ac04c80004a9e20369e80329c802a9e802905c0289e802680601ea52012800f4f800f4b800f4a804c4f802c4b800c43800c3f80494f0aa94d80494b8009439e29379e893380464f80464b8006430a86419c46370786359e86330a662b80434f80034380634180033f80633780233380632b0a432a8063290a232880632780631f80631b80404f8000438000420a004109e04080003fa4e037038035802033a4e02ba5202709c01fa8401b806013801256804f5a802f5909af58804c5a9e8c59098c5809694d09494109293580064e80664d09064c80263d9e463680663508e63480034ea5234d08c34c802342a5234108a340a543319e805980004e9e804d08804c8020429e80410860409c802a9e80290840289e801da520129e8011082010801256804f5a802f59080f58804c5a07ec5907cc5880094e9c894d07a94c8029429c894107894080093280465a80465680064e9c864d07664c8026429c864107464007263680034e80634d07034c80233d06e33680633506c33480631d80631980004e06a04d06804c80204206604106404003402988201da84019801256804f5a804c5a9e8c59062c589ca94d9ca94180664d80263d9e4636806635060634a5234da5234180405a80004e9e804d05e04c80004a8020429e804105c04080203e9b40369e803280601ea52012800f4f800f4b800f4a802c4f804c4e802c4b800c4380494f80494e05a94d05894c80494b80094380293780464f80464b80064305664180063f80263705463580263305262b9e862780434f80034380634180033f80233780233380233180632b05032a80632904e32880632780631f80631b80404f80004304c04180003f80203704a035802033a4e02ba5202704801fa8401b806013801256804f5a802f59046f58804c5aa52c59044c5804294d04094180064e80664d03e64c80263d8f263680663503c63480034ea5234d03a34c802342a52341038340a52332a5433103633003432a80405a80004ea5204d03204c802042a52041030040a4e036a8402680601e80125b801257801256802f5b804f5a802f5902ef58802f57800f4f804c5b804c5a02cc5902ac58804c57800c4f802c4380495b80495780094f02894d80294302694102493780465b80064f80064e80664d02264c80064b80264380263f80263d80663702063680663501e63480663380662b80662780435b80034f80034e01c34d01a34c80034b80234380234201834101634080233fa52337a5433301432ba8832780631f80405b80004f80004e01204d01004c80004b80204380204200e04100c04080203f9e80379ee03300a0329ce02b00802a0060290040289ee02780601fa54013002012 16 7 13 10 1 8 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state1 (i : Nat) : Option RowState :=
  let h := unpack 0x363c0017220009cf0003e8800183c0007a60001d10000078 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x7800002108400842100278840084210000f0000003c0f00000421e80108420042108010842003c000000f0000003c0f00000421e80108420042108010842003c0000000781e00000842100211e400842100210840078000001e000000781e00000842100211e4008421002108400780000000f03c00001084200421080108420042f080210840078000001e000000781e000008421e02108400842100210840078000001e000000781e000008421e02108400842100210840078000001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge1 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0x816cdf8d5d8a2e32d624d3460e8030 0x800f4f800f4b800f4a802c4f802c4d802c4b800c4380494f80494b80094380093f80293780293380293180464f80464b8006430ee6418026370ec63596e62b80662780434f8003430e834180033f8023378023360da3350d033480233396632b8f43270ca31f90431b80404f8000430c604180003f8020378020360b00350a20348020339e402b9ea02708e0269ca01f06c01e06001d04e01c9ea01b89001303c012801256804f5a804c5aa52c590eac58ab894d98294180664d80263d8f26368066350e863480435a802342a523410d834080233ea4e336a523329ac32aa8432680631ea4e04ea5204d03a04c802042a520410a0040a5203206a02aa5202904c028a52012a52011032010804f4f800f4b802c4f804c4e802c4b802c43802c3f80494f80494e0e694d0e494c80494ba4e943a5293f80293780464f80464bab6643a8463f8026370e26359ac62b80434f80634380033f80233780233380233180632b0e032a80632780631f80631b80404fa4e0430de04280003f8020378020360ae03509e034802033a4e02ba5202708c026a6e01f06801ea5201b806013801256804f5a804c5aa52c590dcc58ac094d98e94180664d80063d8f26368066350da63480435a80034ea5234d0d834c80034aa4e336a46332a6a32aa8432680631e80004ea5204d0b804ca4e042a52041038040a5203206602aa5202904a028a52012a46011030010800f4f800f4b800f4a804c4f802c4b800c43800c3f80494f0d694d80494b800943a44937a4693380464f80464b8006430d464198c637a84633a6a62b80434f80034380634180033f80633780233380632b0d232a8063290d032880632780631f80631b80404f8000438000420c40410b604080003fa440370ce036802033a4402ba4602708a026a6a01f06401ea4601b806013a932640ccf64ab8c5898ec4c8d46580ca6409ac358a6a34ca843240b405809c04c034034882028801256804f5a804c5a9e8c590c8c589ca94d9ca94180664d80263d9e46368066350c6634a5234d802342a523410c434080405a8020429e80410ac04080203e9e20369e80329c802a9e802905e0289e802680601ea52012804f4f800f4b802c4f804c4e802c4b802c43802c3f80494f80494e0c294d0c094c80494b9e29439e893f80293780464f80464b9c464307a6419e863f8026370be6350bc62b80434f80634380033f80233780233380233180632b0ba32a80632780631f80631b80404fa4e04303a04180003f8020378020360b80350b6034802033a4e02ba520270b401fa8401b806013 15 6 13 10 1 7 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state2 (i : Nat) : Option RowState :=
  let h := unpack 0x373c0017a2000a0f00040880018440007a600020f0000088 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0xf210804210800842100210840078000001e000000781e210808421002108400842100210840078000001e000000781e2108084210021084004210800f0000003c000000f03c00001294a4042108010842004210800f0000003c000000f03c000010842005294a010842004210800f0000003c000000f03c0000108420042108018c6300842100210840078000001e000000781e0000087a1002108400842100210840003c000000f03c0000108420042108013c4200842100210840003c000000f 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge2 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xffbf6e4a5da0e261894ce24bc024 0x800f4f800f4b800f4a9e8c4f804c4b800c43a0894f80494b800943108941a8093780664f80264b8006438006428066410fa64080063f80663780663580663380662b806627a7a34f80234b80034380034280033fa7a337a7c333a9232ba7c32780631f9e804f80204b80004380004280003f9e80379ee03309a0329ce02b08002a9ee02780601fa7c013046012801256802f59800c4e802c4210694d1029410fc93580064e80263d9e46368066350f663480663180034ea5234d0e634c802342a523410d6340a52335a543319e805680004e9e804d0c204c8020429e80410aa0409e80359e80329ee03109803007e02a9e802905a028a52012800f4f800f4b800f4a802c4f802c4b800c43a8494f80494b80094310494180293710093580664f80664b80064380064280063f80263780263380263180662b806627a5234fa5434b8003438003420ea3410e434080033f8023370dc3358023330cc32ba8832780631f9e804f9ee04b09804a8000438000420c80410c004080003f8020370b20358020339d402b07c02a0620290580289ee02780601fa54013044012805256805255805254804f5a802f59108f58804c5a106c59104c5880495a8029429ca9410fe940aa093680664d80263d0f46368066350ee634ab834d802342ac03410d43409c404e9ca04d07a04c8020429ca0410a80400960329c802a9ca029076028042012801256804f5a804c5a102c59100c5880094e9ca94d0fe94c97493680064e80664d0f864c80663e80663d80663c0f26368066350ec63480662980034e98234d0e234c98e34180004e9ca04d0be04c9c40429ca0410780400940329c802a9ca029074028040012a812640fcc64aa095897494c9486580f06349ac358a6a34ca8433c0bc0580a604c9e803c092030072028804f4f800f4b802c4f804c4e802c4d0fac4c802c4b802c43802c3f802c3e80494f80494e80494b9e494380693f80293780464f80464ba2264380663f8026370f863594862b80434f96834380033f8023378023368023338c232b8c43278d431f91e31b80404f9e404380003f8020378020368020339e402b9ea0270900269ca01f07001e9ea01b8c401303e012801256802f59800c4e802c3d80495a9e49590f695880495680094e8029420f464d0f26410f062980034e8f234d0e034c8023428f23410d234088e3298f432580004e9e404d0ba04c8020429e40410a40409e40329e40299e40269ea02508e02406e01e9e401d05001c8f2012 14 6 13 10 1 7 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state3 (i : Nat) : Option RowState :=
  let h := unpack 0x323b80159dc0090ee003a7700163b800721c001cee000077 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x78000021e8400842100210840084210000f780007800f0000042108010842004f1080108420001ef0000f001e00000843de02108400842100210840078000001e003c00001084200423de010842004210800f0000003c00780000210840084210010842003c000000f000001080f00000421080108420042108010bde008421001e0000007800f00000421e80108420042108010842003c000000f781e00000842100211e400842100210840078000001ef 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge3 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xf70cf4af08f05d948a252012 0x804c4e802c4d12cc4c802c3e80494e9b06358023368be3268c032511e3248bc31e80404e9520428020368bc02a91c01a800f4a802c4d80293185864112a6358463418023368463351263348f032611a31e80404e80004284604111604080203684603510e03496002a90201a804c4e80494ea4e94d12894ca5293eab66419806359563318ee32a80404ea42036a4e03510c034a4c02aa8201a954012a4ef4aa4e94da52932abc64198a6358063418ee32a806329126328a4c04ea48042a4e041114040a4c02aa8201a806012a52f4aa52c4ea7ac4d124c4c1229411209358be64296264111e640964631a4e34ea4e342a52341112340a44336a5233510a334a8432696231ea5204da52041a52035a52029a5201da52011a8ef5811cc58ab694c98a940a529308bc34c11a3349aa04ca64040a82018804c4e80494ea4e94d11894c9346358063418023318ee32a806329116328800042802036a4a035114034a4e026a520251120249aa01e800f4a804c4e80494ea4494d11094cabc6418063418de32a80632910e328800042a4404110c040800036a44026a4602510a024a6401e 12 5 13 10 1 6 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state4 (i : Nat) : Option RowState :=
  let h := unpack 0x343380169dc0098ee003c8700173b80081dc00210e000087 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0xf0000042108010842004f10801085e0001e003c00001087a0042108010842004217800f0000003c0078000021084008479002108400842f001e0000007800f00000421080108420042108010bde00842f001e0000007800f210804210800842100210840078000001ef0000f001e2108084210021084004210800f0000003de0001e003c00001294a4042108010842004210800f0000003de0001e003c000010842005294a010842004210800f0000003de0001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge4 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xc514f4de26d864c81250492009 0x800c43800c3f800c3e80294380293f80093780464380463f80063780063380262b80262780262580434380433f80033714233580033380232b14032980232794e31fa0431b80404380003713c03580003380202b13802980202796001f8e601b1320138fe00f800f4a804c4e80494ea4e94d13e94cab66419806358063418023318ee32a80632913c32880404e802036a4e035136034a4c02aa8201a806012800f4a804c4e80494ea4e94d13a94cabc64198a6358063418003318ee32a80632913832880404e800042a4e041136040a4c02aa8201a806012134c58ab694c98a940a52930132334a82018800f4aa9094180064280664112c640806635800342a7a332a7c331124330a8e32aa4404e800042a78036a7a02680601e800f4a13094185e935800642802631a5234a800342a52341128340a5233511c32aa4e04e800042a52041118040802036a52035110034a8402680601e805254a90f58130c5812e940858634ab634cabc340122330abc04085ec5812e94c9b064c80663c12a63498034c98a34012033093404c 13 6 13 10 1 7 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state5 (i : Nat) : Option RowState :=
  let h := unpack 0x313b80151dc008cee003a6700163b80079dc001d0e000077 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x3c000010843c042108010842004217800f0000003c0078000021084008423c02108400842f001e0000007800f1084042108010842004210801085e003c000000f001e2108084210021084004217800f0000003c0078000025297808421002108400842f001e0000007800f0000042108014a57804210801085e003c000000f001e000008421002108400c637804210801085e003c000000f001e0000084210021084009e21004210801085e0001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge5 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xf676d3aea0ee2509954c80a010 0x800f4a804c4e80494e9e294d15e94c8006419c46358063418023319e032a80632915c328a4e041a4e035800f4a804c4e80494e9e294d15a94c9c46418006358063418003319e032a806329158328a4e041a4e035800f4a80094280293615664115263514c6299e86258023319b232a80632914a328806325a4e041a4e035a4e029a52025800c43800c3f800c3e80294380293f800937a386439e663f80063715463580063380262b15062980262780634380633f80033780033380232b80232780232580631f80631ba4e043a5203f80003713e03580003380202b13a02980202713401fa3c01b806013804f4a804f49804f48804c4e80494e15694d15494c80464e8026369c463514e634a9c62a80634180233114832a806329142328ab6041abc035800f4a804c4e80494e15294d15094c9c06429c464114e64097262a80634180633280633180633014632a80632914032880631d98004198a03514c958a9c64c972640144328a82030800f4a80293180464e9b264d14a64c80464a80064280263614834114633514431d9e43198ee0418ee03588a01d8e6019 13 6 13 10 1 7 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state6 (i : Nat) : Option RowState :=
  let h := unpack 0x334380161dc00910e003a7700154380071dc001cee000077 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x1e0000084210021084009e21004210801085e0084210000f001e0000084210021084009e2100210bc0108420001e003c00001087a004210801084200421780210840078000001e003c00001087a00421080108420042178021084007800078000021084008479002108400842f004210800f0000003c0078000021084008479002108400842f004210800f0000f108404210801084200210bc0078000001e000000781e0000084210021084009e2100210bc0003c000000f 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge6 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xea9b99a4a8126ca492252012 0x18295818064c17e640800624a1834c9b234017c3289aa04ca68040800f4a802c4d8029319c46418026369c463517a63480662680434e80434a8003429c43411783408023369c433517633494e32a80632617204180203616803516003411a01d87e0118fe00d174c58ab694c980940ab664c8806401723341660409aa02887e01ca82018804c4e80494e9a294d17094cab4642802636a6c63516e63480062680434ea8233e802336a6c33516c3349aa32a8020319aa02a80601116ac58abc94c98a940abc64c88064016833416604ca64028a6401ca82018800f4aa6494d800642a6464116464098863680062680434e800342a64341162340a82332a6432a806041a6802a806029160028806011800f4a9d2941a0c935802631a52341a103359b404e9e804a8000429e804115e04080003e8020369e803515a03480203280601ea52012800f4a802931a286419c66359f634188c33580404e8000429e404115c04080003e8020369e40351580348020329b202a9e402688c012 12 5 13 10 1 6 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state7 (i : Nat) : Option RowState :=
  let h := unpack 0x324380159dc0090ee003a7700163b80079dc001d0e000077 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0xf1084042108010842004210801085e008421001e0000007800f108404210801084200210bc010842003c000000f001e0000094a5e02108400842100210840078000001e003c000010842005295e010842004210800f0000003c0078000025294808421002108400842f001e0000007800f0000042108014a52804210801085e003c000000f001e000008421002108400c631804210801085e003c000000f001e0000087a1002108400842100210bc0108420001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge7 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xfe9cd9ad08d061635620a010 0x19894c194940800930a1a64c9b46401886341823349a204ca64040800f4a80494a8009429d09411969409d0935a3864e80464a8006429d06411906408026369d063518c63480034280233180631d80631980004217404117004016a03511c02988601da3c019804f49804c4e80494e19894d19694c80464e9c06369c463518a634a9c62a9c833118032aab6041aaa036abc0351640349c4f4a19494d9c06429c464118e64097262a80634180633217e32a80632917a32880631d97a04298004116e04098a035804f4a804f49804f48804c4e802c4d192c4c80494ea1a94d19094c8006418026369c463518e634806341802331a1832a806329178328ab6041802036abc035162034800f4a804c4e80494e9b494d18c94c8006429c464118a6408006358003428063411843408063328063318063309b232a80632917632880004288004116c040880035a34f58188958a9c64c9726409b463093834c17c3289aa04ca64040a82030804c4e802c4d186c4c802c3e80494e80263680062680434e80633e8023369c433518433493832a8020368bc01d87e011 12 5 13 10 1 6 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state8 (i : Nat) : Option RowState :=
  let h := unpack 0x313b80151dc008cee00387700153b80071dc001cee000077 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x3c0000108420042108013c4200421080007800000040780000210f40084210021084008421001e0000000080f00000421080108f20042108010842003c0000000101e000008421402108400842100210840078000001e003c000010842004210c010842004210800f0000003c00780000210840084210021084008423001e0000007800f00000421080108420042108010842003c000000f101e421008421001084200421780210840078000001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge8 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0x8aa3b518a8a123e91458430010 0x800f4a802c4d802931a286419fc63588c34180233688c3351c83349e404d9e40418020369e40351ba0349c401e9e401d1b001c8460129e401119e010804c4e80494ea4e94d1ca94ca5293e9346359aa6298023318ee32aa4e04da4c042a4e04119c040802036a4e0351b8034a6c01ea4e01d1ae01ca4e011800f4aa4494da46932abc641a666298063418de32a8063291c8328a4404d800042a440411c0040a42036a4403519a034a6401ea4401d1ac01ca44011804c4e9e2c4d1c6c4c80494e9e294d1c494c9c46411c26359a66299e03429e63319e032aa4c042a4e04119c040a42036a4e0351c00349e2f4a9e2c4d9e294d1be6419c4635a406299e03428063411bc3409e032a8063291ba328a4c042a4e0411b8040a42036a4e03519a0349b4f4a9b4c4e9b4c4d1b6c4c9b494e9b494d1b494c9c46419c46359b23429b43411b23409b63319b232a9b43291b0328a4c042a4e0411ae040a42036a4e0351ac0349dcf4a9dcc4e9dcc4d1aac4c9dc94e9dc94d1a894c1a66411a46351a26299da3429dc3411a03409de3319da32a9dc32919e328a4c042a4e04119c040a42036a4e03519a034a52025800f4a80094280093280464a8006429c8641192640a3463680034280634118634080633580631d800042a8e029a8e01d 13 5 13 10 1 6 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state9 (i : Nat) : Option RowState :=
  let h := unpack 0x35338016a1c0098ee003e770017438007a1c001d0e000077 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x1e00000843d002108f0084210021084007800078000021084008423c0210840085e1004210800f0000003c00790840210840042108010842003c000000f000000080f108404210801084200210840078000001e000000101e0000094a5202108400842100210840078000001e000000101e00000842100294a500842100210840078000001e000000101e000008421002108400c63180210840078000001e000000101e0000087a1002108400842100210840003c0000002 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge9 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xc2fdc16428d145259e2ca14014 0x804c43800c3f80494380293fa48937a4a9338046431d264180463fa48637a4a633a4862ba4a62780434380433fab0337a8233392832b16e329a4a3279aa31f80404380603780003380602b80202780601f1d001e80601b80601380600fab694c98a9401ce3349aa04ca82018800f4aa90941a809358006428066411cc640806635800342a7c3319e804d8000429e80411c60409c802a9e80291b60289e801da7a0129e80111aa010800f4aa14941a0c935800642802631800342a523411ca340a523358000429e80411c40409e80359d002a9e80291b40289e801da520129e80111a8010805254a90f58a14c58a32940ac2934a28634abc3409c404c1be040a1a0281a6010a0cc58a3294c9909349b064c80663c9fc63493434c1c204c9c40409b40281a4010a80f58ac294c99094094464c9aa34ca66340a843309a604ca400401a2010804c4e802c4d1ccc4c802c3e80494e9b06359446298023368c03259e404d9e40418020369e40351bc0349c401e9e401d1b201c8be0129e40111a0010 13 6 13 10 1 6 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state10 (i : Nat) : Option RowState :=
  let h := unpack 0x313b80151dc008cee00387700144380069dc001cce000077 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x3c00001087a004211e010842004210800f00000001e078000021087808423c021084008421001e0000007800f10840421080108478042108010842003c000000f001e0000094a5202108f00842100210840078000001e003c000010842004211e018c6300842100210840078000001e003c000010842004211e013c4200842100210840003c0078000021084008423c0278840084210000f001e00000843d002108f00842100210840078000001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge10 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xee7e93ad9d30f8c33448944012 0x804c4e80494ea4a94d1e694c92a6358003318e432a80404ea4804280003ea4802aa4a026a6c01ea4a01a806012800f4a804c4e80494e9e294d1e494c9c46419c46358063418003319e032a8063291e2328a4e041a4e035800f4a8009429e89321e064119463593c6299e032a8063291de328800042a4e0411d2040a4e035a4e029804f4a804f49804f481e094d80464e9c06369c463518e634a9c62a8063411dc32a8063291d6328ab6041abc03593c958a9c64c9726401da3289aa04ca82030800f4a9e293180464e9e064d1de64c80464a8006429e06369e46321dc34117e3351da31d8000428ee0411d00408ee03584401d846019800c43800c3f800c3e80494380293f80093780093380464380463f8006378006339e062b9e26271d862580434380433f8003371d63359c032b17a3299e432796a31f80631b8040438000371d403580003384202b12602980202796001f84601b1ce01385000f800f4aa4e94dab66419806358063418ee32a8063291d432880404ea48036a4e035114034802032a4c02aa4a0269aa01ea8201a806012 13 6 13 10 1 7 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state11 (i : Nat) : Option RowState :=
  let h := unpack 0x323b801521c008cee003877001633800721c001cee000077 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x7800002108780a5294021084008421001e0000007800f000004210f010842006318c021084008421001e0000007800f000004210f010842004f1080210840084210000f001e000008421e0211e400842100210840078000001e003c000010843c0423c8010842004210800f0000f000004210f0108420042108010bc2008421001e0000007800f108404210801084780210840078000001e000000781e000008421002108f009e2100210840003c000000f 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge11 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xda7e71ac9d1d250fa314922012 0x804c4e80494e1f894d1f694c9c06429c464118a64097262a8063328063318063301f032a80631d98004198a0351f4958a9c64c972640a98328a64040a8203080293180464e9e064d1f264c9e463e8026361803411f0335a9831d8ee0418020368ee0351ea03488a01d804c4e80494ea4e94d1ee94cabc64198a6358003318ee32a80404ea42042a4e04110c04080003ea4c02aa44026a6401ea8201a806012804c43800c3f80494380293fa42937a449338046431ec64180463fa42637a44633a4262ba4462780434380433faaa337164335a4433397832ba82327a6431f80404380603780003380602b80202780601f1ea01e80601b80601380600f1e8c58ab694c98a940a64040a82018800f4a9d2941a0c935800631800342a523411e6340a0c3359e804a8000429e80411e40409d002a9e802915a02880601ea52012800f4a9e8931a286419c663588c34188c33580404e8000429e40411e204080003e9e002a9e40269c401e9e401d15801c9e401a846012 13 6 13 10 1 6 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state12 (i : Nat) : Option RowState :=
  let h := unpack 0x323b801521c00890e00367700143b80069dc0018ee000067 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x7800002108400847bc0423c8010842004210800f0000f10840421080108420021784010842003c000000f0000003c0f0000042108010842004f108010bc20084210000f0000003c0f108404210f01084200210840078000001e000000781e000008421e021084009e2100210840003c000000f03c000010843c0423c8010842004210800f00000001e0788420210878084210021084008421001e0000007800f108404210f01084200210840078000001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge12 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xec8ee23311512868b43d124022 0x800f4a800c42a4294ea42942a4264da44632a4463110a630a42629aba341988335a823258060418060298da01e80601d1fe01cab8c4ca0cc4099834ca66340a743241e804c11c0348860289f294c98a9409aa34ca603409003181ce04011a02887e01c9e8f4a9d2941a0c935802631a52341a523359e204e9e804a8020369e80351e40348020329d002a9e802915e0289e802680601ea52012800f4a802931a286419c66359f234180233688c3351fc33480404e8020369e40351e20349e40269c401e9e401d15c01c88c012800f4aa4494daae6418063418de32a8063291fc32880404ea42036802032a4202aa44026a6401ea4401a8060129e2f4a9e29429e893e8029361986411f86351f46298023319e032a8063291f2328806325a4e041802036a4e0351ec034a4e029a520259e2c439e2c3f1fac3e80294380293f802937802933a8264380463f9d06371966359e863380262b1f662980634380633f80633780033380232b80232780232580631f80631ba4e043a5203fa4e03712803580003380202b1ee0298020271e801fa8401b806013 13 6 13 10 1 7 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state13 (i : Nat) : Option RowState :=
  let h := unpack 0x303b80149dc0088ee00367700143b80069dc0018ee000067 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x1e00000843de0421e80108420042108010842003c0003c42101084200423c8008421001e00000078000001e07800002108400847900278840084210000f0000003c0f00000421e80108f20042108010842003c0000000781e21080842100211e4008421002108400780000000f03c00001294a40423c8010842004210800f00000001e0780000210840084790027884010842004210800003c0f00000421080108f2004f10801084200000f 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge13 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0x9b461956e616164840d922250022 0x804c4e80494e802941a4293580464ea4c64d20864ca4e63ea4e63d11263ca4c635ab4341a8233197e3299520358020258ea01e800f4aac0941a0c935800631a4634a800342a52341206340a6632a80631ea5204a800042a520411ee040a0c03516a02aa1002913a028a52012a46011110010800f4a9629318a264198a63580434e80034288c34120434080033e96032a834326a6031e89631a88c04184203688c03512603488c02616801e88c01d13801c84601283401110e010800f4a804c4e80494ea4e94d20694cab66419346358063418003318ee32a806329204328a4c042a4404110c040a4c036a4a035114034a4e02616601ea4e01d13601c800f4a800942a46932abc641a666298de32a806329202328a4404a800042a440411ec040a42036a44029a44026a6401e804f4a804f49804f48abc94d80464eabe62a80634190e32a806329200328aba042aae041164040aba036abc026a6401eabc01d16201c800f4a80464e8de64d20264c80464a80064283063683463290e341a5e31d8000428de0411ea0408da0368de02683201d8de01a8740191c8018a68012800c43800c3f800c3e80494380293f80093780093380464380463f80063780063396062b83462780434380433f80033720033598832b89632796a31f80631b8040438000371fc03580003383002b1fe02a80202783001f87401b1c801aa5801316001283400f 14 6 13 10 1 7 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state14 (i : Nat) : Option RowState :=
  let h := unpack 0x303b80149dc0088ee00367700143b800719c001cee000077 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x1e0000094a52021084009e2100210840003c000000f03c000010842005294a013c42004210800078000001e0788420210f40084210010842003c000000f0000003c0f00000421e8010842004f1080108420001e000000781e21080843d0021084008421002108400780000000f03c42101087a0042108008421001e00000003c0f00000421e8014a528042108010842003c0000000781e00000843d0021084009e21004210801084200000f 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge14 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0x965a1516d6161544508a21048010 0x804f4a804f49804f48802c4d80293180464e8026369c663520e6349f23418023368a2335200334a28041802036a280351d6034a280269c401ea2801d17801c858012800f4a8069318006429c664120e64096c62a98034198a3359c60419c00369c603517a0349fc0269c401e9c601d17601c12a012a52f4aab89418a6935802631a4e34ea5234a802336a5233520633480233299832aa8432680631ea5204aa4e042a52041128040a5203517402aa5202913e028a52012a52011118010800f4a8029319f264198063580434e80233688c33520433483c3269aa31e9f204180203688c0351d403488c02617201e9f601d13c01c84601283c011116010a4e942a5293e8029369346359986298023318ee32a80632920a328806325a4e04aa4c042802036a4a0351d2034a4e029a4e026a520251ca0249a201ea4ec43a4ec3f80294380293f802937802933a8264380463fab6637a8463380262b20c62980634380633f80633780033380232b80232780232580631f80631ba4e043a5203f1ca03ea4e03720803680003380202b1e602980202799401f17001ea5201b806013804c4e80494e93494d20c94c93662a80633280633180633093232a80631d97e04293203692a03516e034934026a6c01e93401d16c01c80293180464e8ee64d20a64c83c63e8026369323359aa31d8ea0428020368e40351d00348ee02683a01d8ee01a9aa012 14 6 13 10 1 7 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state15 (i : Nat) : Option RowState :=
  let h := unpack 0x343b801621c0098ce003e7700183b800821c00210e000087 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x1e0000094a520294a5008421000f0000003c000000f03c4210108420042108018c63004210800f0000003c000000f03c842010f4200210840084210000f0000003c0f0000043d08014a5280421080108420001e000000781e2108084210021084009e2100210840003c000000f03c00001294a4042108013c4200842100210840003c000000f03c000010842005294a013c4200842100210840003c000000f03c0000108420042108018c63009e2100210840003c000000f 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge15 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xcc95d25f3eccb36c1224492009 0x804f49804c4e80494ea3294d21494c806641806632a3262a80662920e6289c00429c604118a0409c00369c603518e034a3202612e012a9e94c94094099834ca66340a843301f404c93c0409e80301880289e4c439e4c3f9e494380493f9e4937806933a0664380463fa226378066338fa62b8ca34380233f8ac3378003338ce32b8d03278d231f8d031b9e404380203f9e40378000339e402b9ea0271cc0269ca01f18601e9ea01b8d001312c012804c4e806c3e80494e9c264294662a9c00369b00269c401e9c601d18401c9b0012800f4a802c4d8009428029312126412106358003428f034120a3408023368f03352023349e404a8000429e40411f20408020369e40351de0349e402618201e9e401d14a01c8f0012805254212958a32640a9e62890e34018004c1dc040a28024a1801c802c3c210958a3264c97262893234c1f004c17e0409fc0249b201ca9e64c9726409aa34ca5e340902330a9804c1da0409e403017c01c 13 6 13 10 1 6 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state16 (i : Nat) : Option RowState :=
  let h := unpack 0x313300159980094cc003c7700164380079dc001d0e000077 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x1e00000842100211e4009e2100210840003de0780000210f78084790021084008421001e0001e00000842100211e4004210800f0000000840790840252948042108010842003c000000f0000003c0f108404a5290108420042108010842003c000000f0000003c0f108404a52901084200210840078000001e000000781e21080842100294a500842100210840078000001e000000781e21080842100294a5004210800f0000003c000000f 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge16 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xa869a788972b6093f12c9016 0x800c3e85633583003580002a8dc01aa5c012804942804642a42641216640a44632aaa3358da01ea44c3ea44942abc6358ae335a44041a44035a44029a4401da44011804f4a9c694ea949368066418066359c4042a900329c802a9ca029192028a90012801254a32940a9e934212634abc34019804c1e0040a14030a1a028804f4aa8694e8029369d2935214934802631ab8341ac0335a1404a9d00429d20411960409d20359d002a9d2029190028130012a3294c94093480663c21063493434c1f804c194040a0c0309b4028800f4a8009429d29412149408006428066328066318066308066298003428a634120c340a0c335a0c04a800042a0c0411f6040a0c0359d002aa0c02918c02885e012 12 5 13 10 1 6 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state17 (i : Nat) : Option RowState :=
  let h := unpack 0x2c3300129d80078ec00306600123300061980018cc000066 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0xf0000043d0801084200210840003c000004203c42101084200421080085ef004210800f0000003c007800002108400842100278840085ef00421080007800f10840421e801084200210840078000001ef03c00001087a0042108013c4200421080007bc0f00000421e80108f78042108010842003c0003c00001087a0042108008421001e0000001080f10840421080108f200210840078000001ef 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge17 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xb3a84911e65dd071e407 0x8b89428ca94121a94091a9329ae6298b63429503368b432a91831a8ba0418ba0358ba0298ba01d8ba011ab6940996040a62034a380189866349a8040a5c0348fc00c930629802325a4e03e800036a4a02999601e80262592e32980202a8380292180288ec01a9a8012a48641a4a6269243298060358e001e80601d21801ca4e942930629914335916325a4e041a4e035a4e029a4e01da4e011800c3eabc635a4403e800036a44035216034a6201e 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state18 (i : Nat) : Option RowState :=
  let h := unpack 0x2d3b00139980080ec0034660014330007198001cec000076 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x3c00001294a405294a010842001e0000007bc0003c0079084021e8400421080108420001ef0000f001e00000842100294a5009e2100210840003de0001e003c42101087bc042108008421001e0000007800f00000421080108f7804f1080108420001e003c8420108420010842003c000000f000001080f000004a52901084200210840078000001e000002101e00000842100294a5004210800f0000003c0000042 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge18 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xd4ed8a8e0a5a88e11004 0xa1694caa862821c3248ca3268cc32521a3248c831e8b20428aa0368c802a8ca01aaa864098633492e040a4ec3eab663585c62984a325a4c042a4202aa4e029216028a8201a848012842c3e95c62585633598632984004283603684203521803495801e84e00ea7ac3ea8c9358ca63691063521a634a44342a78336a7a32691031ea7a041a7a035a7a029a7a01da7a011a52f48a8cc4c21c934abc33421c9409ae64095e630930340 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state19 (i : Nat) : Option RowState :=
  let h := unpack 0x2d3300139980084cc00366600153300071d8001cec000076 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x1e21080843d0021084004217800f0000003c00780000210f4008421002788400842f0000f001e21080842100211e4004217800f0000003c0078000021084008479002788400842f0000f001e00000843d00211e400842100210bc0078000788420210840084210010bde00842f001e0000007800f0000042108010842004f108010bde00842f0000f001e2108094a52021084004210800f0000003de0001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge19 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xaea386e11a260630cc03 0xa4ec3eab66358a4629802325a4c04280202aa4e029220028a3801a806012800c3e8026259ba3359d632980404280202a87c02921e028800c3e9d86359bc629800325800036a4e035220034806012800c3e95c62589e33598632980404280003687c03521e03495801e89400e804942804642a4c6412206408060358ea01e80601d21e01cab69409bc934a380189ba6409866348fc00ca16934ab6340abc034 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state20 (i : Nat) : Option RowState :=
  let h := unpack 0x2e3300139d80084cc00347600133b00061d80018cc000066 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x3c00001294bc05295e010842001e0000007800f108404210801084200631bc01085e003c000000f001e2108084210021084009e2100210bc0003c0078000025297808421002788401084200421780007800f0000042108014a57804f10802108400842f0000f001e000008421002108400c637804f10801085e0001e003c00001294bc042108013c4200421780007800f0000042108014a57804f10801085e0001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge20 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0x9aa33759945512322808 0x9c0c3d804942a2c642a2e641228640806335806326a2e31e80631d22231ca9a64093a634a38024800c3e8026252263352243298ec0358ec029804f4822664ca2e334a9631ca0493022464ca2e34097031ca963409703348fc024804c3e804c3d804c3c80262580434280232a9c03292223289ba03589e029800c3ea046259be3369c033522233494c31e9d6035986029 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state21 (i : Nat) : Option RowState :=
  let h := unpack 0x2c3300131980080cc00346600133b00069980018ec000066 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0xf108404210f01084200210bc0078000001e003c000010843c042108013c4200421780007800f108404210801084780210bc0078000001e003c000010842004211e013c4200421780007800f108404a52f010842004210801085e003c000000f001e2108094a5e021084004217800f0000003c007884202108400a52bc02108400842f001e0000007800f1084042108014a5780210bc0078000001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge21 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xb1a66819a6590e82900a 0x9e2c3e800635a0a629802325a4e035a0e029800c3e8026258003359c03299ba035898029800c3e9cc635800629800325a4e0359bc029800c3e9e2625a243358003299f40358880299e2f48a2e634a9a6282263289e2c3ea3a64280262a9cc629228628802325ab60359d8029a2e64093a628806330224328800c3ea2c6369cc63522863480632680632580632480631d8a40359bc029 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state22 (i : Nat) : Option RowState :=
  let h := unpack 0x2d3300139980080ec00327600123b00061980018cc000066 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x1e00000843d00294af00842100210840078000780000210f400a529402108400842f001e0001e21080842100211e400421780210840078000001e003c00001084200423c8013c4200421780210840003c00780000210f4008479002108400842f004210800f0000f000004a52f0108f20042108010842003c0003c00001294a40423c8010842004217800f0000f00000421080108f2004f10801085e008421 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge22 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xb9686899b7559052980a 0x92464192631e80602692201e8060118049428046429a064123064080602699e01eabc940abc6409bc63422e040a62028a6201c98663489234087c33422c040a5c01c87a01089400c22e94caaa640924634ab434087c33422c028804c3daaa641804342aac31e90801e804c3daba64180603590a01e80601d22a01c800c3ea5633598432a80631a804042800036a5603522a03489402694a01e 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state23 (i : Nat) : Option RowState :=
  let h := unpack 0x2d3b00131d80080cc00346600143300069d80018ec000066 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x3c000010842005295e013c4200842100210840003c007800002108400842100318c6013c4200421780007800f0000042108014a57804f1080108420001e003c00001294a4042108013c4200421780007800f0000042108014a52804f10801085e0001e003c42101087a004210800842f004210800f0000003c00780000210f4008421002788400842f00421080007800f10840421e801084200210bc010842003c00 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge23 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xe1726aa1dd5d9072980a 0x80693023464ca1c34097031c922040a963409703349b23249a8040a5a0348fc0249c0c3e8066259be3369c033523233494c31e97c035986029804c3e804c3d804c3c80294180262580033580232a9c03292323289ba03580202a89202922a028800c3e8066259c033580032987c03587c029ab6940ab664088463422e03499602892c01ca3801897c6349ba34087c33422c0349a801c99a01080463eab4636992629a36342a3833280232a992329230328802025806011 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state24 (i : Nat) : Option RowState :=
  let h := unpack 0x2d3300139980084cc0034760014330007198001cec000076 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x1e0000094a520294af008421000f0000003c007884202108400a529401085e003c000000f001e0000094a5e0294a5008421000f0000003c007884202108400842100318c600842f001e0000007800f2108043d0800842100210bc0108420001e003c000010f42005294a01084200421780007800f1084042108010842004f10801085e0084210000f001e0000094a5e021084009e2100421080108420001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge24 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xadded5dd16350a311804 0x9c0c3da1c641806335806326a1c31e80631d23231c800c3e8006369cc6352386348006298003368063268063258063248000368840352300349bc029804c3d804942804642a2e6412386409c0326a2e31ea9a64093a6349b4624996040a62034a380248006268d632a8c801d87e011804942806932804642236640234634a183409b2334ac4040a7003423664ca2e334a9631c908034 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state25 (i : Nat) : Option RowState :=
  let h := unpack 0x2c3300131980080cc00327600133300061d80018cc000066 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0xf0000042108010842004f1080108420001e203c00001087a8042108010842004210800f0000f00000421080108f30042108010842003c0003c42101294bc042108010842004210800f0000003c00788420252978084210010842003c000000f001e21080842100294af00842100210840078000001e003c84201294a402108400842f001e0000007800f108404a52901084200210bc0078000001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge25 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xb26396a5553609418c06 0x9dac3e9da9419dc625a203359f832984203582e02a84202923a028a4c942a4c642a4c64123c640a4e63292e3299a431d8260258ea01ea42c3ea42641a44626aba335a3e31d8220358da01e82201d23a01c804f48a2e634a9a628236328aaa034804c3ea3a6429b862a9cc6292386289cc325ab6035abc029a1c64093a628234328924040804c3e806335806329804c3e8006359cc629802325ab6035abc029 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state26 (i : Nat) : Option RowState :=
  let h := unpack 0x2d3300139980084cc00366600143b00069d80018ec000066 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x1e00000843d0021084008421002108c0078000780000210840084790021084008423001e0001e4210084210010842004210800f0000003c40788420210840084210010842003c000000f101e0000094a5202108400842100210840078000001e203c000010842005294a010842004210800f0000003c407800002108400842100318c6008421001e0000007880f0000043d0801084200421080108420001e2 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge26 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xddf079e5e95dd0725c09 0xa4c942a4c642a4c64124264092e3298760258ea01ea42c3ea42641aba3358700358da01e87001d24001c9dcc3ea8a635a7e6299da3369dc33523e3349dc329a76036a7a0259dcc3ea12635a006299da3369de325a4c036a4e03523c034a4e0299dcf48a8ac4ca1294ca2a634aa4628a20328aba034a0094ca2a6409766289ae3409fe3309f832892e040a7ec4caa46409766349423409a4040a3e034a820249da9429da94123e9409dc9329da6429ae32994231d82002a8ba019 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state27 (i : Nat) : Option RowState :=
  let h := unpack 0x2a3b00121980078cc00306600123300061980018cc000066 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x780000252948084218021084008421001e0000007800f0000043d0801084300421080108420001e003c000010842004210c013c4200421080007800f00000421e80108430042108010842003c0003c8420108420021084008423001e0000007800f1084042108010842002108c0078000001e003c000010f42004210801084200421180007800f0000042108010842004f1080108460001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge27 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xc56d49260465d0925c09 0x9e2f489c0634aa2628a24328aba0349e09419c032994231d86002a9e0c3e9e0941802625a243359c032984203582e02a84202923a028a4c64192e329a3e31d8ea01e9b4c3e9c46359b23369b43352443349b4329a760369b4c3e9cc6359bc6299b23369b6325a4c036a4e035242034a4e0299b29429b29412449409b49329b26429c032986e02a9b2c3e9b29419b4625a1e3359c032987c03586e02a87c029240028 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state28 (i : Nat) : Option RowState :=
  let h := unpack 0x2b3b0012998007ccc00326600133300069980018ec000066 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0xf0000042108010847804f108010bc20084210000f001e4210087a1001084200421080007800000040788420210f40084210010842003c0000000101e00000842100211e4009e2100210840000040790840210850042108010842003c000000f001e2108084214021084004210800f0000003c007800002108500a5294021084008421001e0000007800f000004210a0108f20042108010842003c00 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge28 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xd12aa8296a4909911404 0x9f06409866349a804084c00c8f86298cc3259e40419e40359c401e9e401d24401c8ca0129e401123e01086c629802325a4c036a4e03523c034a4e02999201ea4e01d24201ca4e011800c3e8a033587204187203582e02a87202923a028a560128720112400109c4635a7e6299e0336a76036800c3e9cc635a0a6299e03369e6325a4c036a4e03523c034a4e029a0a94c9c0640ac6628a0433092e040a42641aba335a6231d8da01e 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state29 (i : Nat) : Option RowState :=
  let h := unpack 0x2c3300129d80078ec00306600123300061980018cc000066 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0xf1084042108010847804f1080108420001e003c00001294a404211e013c4200842100210840003c0078000021084008423c0318c6013c4200421080007800f0000042108009e2100210840020040001e003c00001294a404211e013c4200421080007800f00000421e8010847804f1080108420001e003c42101087a004211e010842004210800f0000f00000421e8010847804f108021084008421 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge29 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xde334bd23c668fa21c08 0x800c3e9e262524c3352343298000368ec0352460348ec029804f4824c64ca1c334a9a31ca9a3409703349a804084e0249e2c3e9e2942a266359e23419e23359c431e9e231d24a31c88c0359e4012846011248010804c3e804c3d804c3ca266258043429be32a9c03292323289f0035856029800c3e88c6259f033597c32980404283602a84202921802883801a9a8012a48636a4a62692432993a31d8e001e80601d24601c8666258043428e034124634083833283632a9220299a8011 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state30 (i : Nat) : Option RowState :=
  let h := unpack 0x2c3300131980080cc0032760013330006998001ccc000076 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0xf108404210f0108f200210840078000001e003c421010843c0423c8010842004210800f0000f000004210f0108f2004f10802108400842103c421010843c0421080085e1004210800f0000003c00788420210f4008423c010842003c0000000781e210808421e02108f004210800f0000003c0078000021087808423c0278840084210000f001e2108094a5202108f00842100210840078000001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge30 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xa6a1869d64418a611804 0xa4ec3eabc635a0a629800325a4403ea42036a4e035216034a6201e806012a42c3ea42636a44626aaa335a6231d8da01e80601d24e01c8043428da34124e34087233282e32a908035a5a011ab6940a0a934a62034a72018868629800325a4a03ea4803699201e8060129e2c3e9cc635a0a629800325a4e035a0a029800c3e9e2625a243359c03299f0035888029800f48a1c634aa662824c328 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state31 (i : Nat) : Option RowState :=
  let h := unpack 0x2d3300139980084cc00347600143300069d8001ccc000076 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x1e00000842100211ef0108f2004f108010842078000021087808479002788400842100000781e2108080004021084004210800f0000003c007884202108780a5294021084008421001e0000007800f108404210f014a5280210840078000001e003c421010843c042108018c63004210800f0000003c007884202108780842100278840084210000f001e000008421e0294a5009e2100421080108420001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge31 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xc22a67b1a4428c412004 0x800c3e82e64282e63695a32595831d85403598402984e019800c3e85233580404282e02a87201aa560129e29369ec6369cc635254634a0a6299e23419e03369e6325a4c036a4e035252034a4e029a2e64093e628806330250328a0ac3ea2c6369cc63523863480632680632580632480631d85c035a0a029a9a64093e634a62034a820249e0c3e8026252363352503298ec03580202a8ec02924e02880293025064ca2e340ab231c 10 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state32 (i : Nat) : Option RowState :=
  let h := unpack 0x2a3300121980078cc00306600123300061980018cc000066 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x3c00001294a405294a013c420000f0000003c0f10840421e8014a52802108400780000000f03c42101087a0042108013c42004210800003c0f10840421ef0210f40084210010842003c0003c42101087a00423c8008421001e00000003c0f00000421e80108f2004f10801084200000f03c42101084200423c8013c42004210800003c0f000004a5290108f2004f10801084200000f 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge32 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0x8cef299cab83f84f05480a 0x804c3d9c20359be02a9c20292320289fa01aaa801280632680632580632480631d86c03e85a03686802999201e86c01d23001c80262592e3298ec03e8e803680202a8e20292460288ec01aac4012a4cc3ea4c942a42629ab4335a8232585a31d83e029802019a44c3eab663586c629800325a4e03ea4c036a44035216034a4a02922e01ea4e01d22001c800c3e83c62589a33592e32983003584002a83802921802888801a22c01288801121e010800c3e90c3358dc03e8000368dc03524e0348d802a8dc01aa70012804c3e804c3d804c3c80434285203585402a8a001aa560128a001122a010 11 4 13 10 1 5 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state33 (i : Nat) : Option RowState :=
  let h := unpack 0x292a80119940078aa00325500142a8007198001cec000076 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0xf00000421e80108f2004f10801085e07800002529480a52940078000001e000002101e4210087a100084210000f000001080f00000421e80108f7804f1080108420788420210f78084790010842003c0003c42101294a405294a003c000000f0000003c0f108404a529010842004f1080108420001e000000781e21080842100294a5009e2100210840003c000000f 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge33 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xf0782ef529931ccc06 0x8b03368a832a8c631a8c60358c60298c601d8c601191231992001da42932aaa329806626a3003ea2c036a30035238034a30029a16012800f48a3063490c33423604024c034a1801c802930a3064092e3402500402340349b201c 9 4 13 10 1 4 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state34 (i : Nat) : Option RowState :=
  let h := unpack 0x26328010194006caa002c5500103280051940014aa000055 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x3c42101087a00423c800842f004210800f0000f00000421e80108f2004f10801085e00842103c00001294a40423c8013c4200421781e2108094a5e0294af001e0000007800f108404a52f010842004f10801085e0001e003c421010842005295e013c4200421780007800f000004a52f014a57804f1080003c00788420210f4008479001085e003c00 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge34 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xa6ed8a93428080 0xaaa634ab433499c32892032887803487802880493180631a9e0c3ca2c328a02624a2c3349be931 7 3 13 10 1 3 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state35 (i : Nat) : Option RowState :=
  let h := unpack 0x252a8010154006caa002c5500103280051940014aa000055 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0xf2108043d0800842100210840003c40788420210f50084210010842003c0003c00001084200423cc013c4200421081e2108094a5e0294a5001e0000007800f108404a52f010842004f1080108420001e003c421010842005295e013c4200421080007800f000004a529014a57804f1080003c00788420210f400a529401085e003c00 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge35 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0xd56a541564c481 0x8f631d8c601982c31d82401982e9328540299b631a804c3ca2c328906028806624a1a3349200349be93180601a 7 3 13 10 1 3 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state36 (i : Nat) : Option RowState :=
  let h := unpack 0x242a800f1940064aa002855000f2a80051540014aa000055 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x78842021087808479002788400842103c42101294a404211e013c4200421080007800f0000042108009e21002508c0003c0078000021084004f1080108420011e203c42101087a004211e013c4200421081e4210087a1001084200421180007800f10840421e8010842002108c0078000780000210840084790027884008423 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge36 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0x8272543422201202 0x8d8932906029800c3ca1a3289b29329b2636a1e32987c0299da9329da636a2032984202986431992001d86a31d86201986e93289c029 8 3 13 10 1 4 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def state37 (i : Nat) : Option RowState :=
  let h := unpack 0x59540018aa000065 25 (i % 8)
  some (h % 16, (List.range ((h / 16) % 32)).map (fun j => unpack 0x3c421012108c042108003c000000f001e21080803c4021084004210800f0000f108404210f014a52804f1080108420001e0 25 (h / 512 + j)), [])
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge37 (i tok : Nat) : Option DagLink :=
  dagLookupLinks 0x34502 0x9bc62a9b63359b6319a5001da4c62a82c31d82803582a019802624a2c334 6 3 13 10 1 4 (i % 8) tok
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def states (i : Nat) : Option RowState := (if i < 152 then (if i < 72 then (if i < 32 then (if i < 16 then (if i < 8 then state0 i else state1 i) else (if i < 24 then state2 i else state3 i)) else (if i < 48 then (if i < 40 then state4 i else state5 i) else (if i < 56 then state6 i else (if i < 64 then state7 i else state8 i)))) else (if i < 112 then (if i < 88 then (if i < 80 then state9 i else state10 i) else (if i < 96 then state11 i else (if i < 104 then state12 i else state13 i))) else (if i < 128 then (if i < 120 then state14 i else state15 i) else (if i < 136 then state16 i else (if i < 144 then state17 i else state18 i))))) else (if i < 224 then (if i < 184 then (if i < 168 then (if i < 160 then state19 i else state20 i) else (if i < 176 then state21 i else state22 i)) else (if i < 200 then (if i < 192 then state23 i else state24 i) else (if i < 208 then state25 i else (if i < 216 then state26 i else state27 i)))) else (if i < 264 then (if i < 240 then (if i < 232 then state28 i else state29 i) else (if i < 248 then state30 i else (if i < 256 then state31 i else state32 i))) else (if i < 280 then (if i < 272 then state33 i else state34 i) else (if i < 288 then state35 i else (if i < 296 then state36 i else state37 i))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def edge (i tok : Nat) : Option DagLink := (if i < 152 then (if i < 72 then (if i < 32 then (if i < 16 then (if i < 8 then edge0 i tok else edge1 i tok) else (if i < 24 then edge2 i tok else edge3 i tok)) else (if i < 48 then (if i < 40 then edge4 i tok else edge5 i tok) else (if i < 56 then edge6 i tok else (if i < 64 then edge7 i tok else edge8 i tok)))) else (if i < 112 then (if i < 88 then (if i < 80 then edge9 i tok else edge10 i tok) else (if i < 96 then edge11 i tok else (if i < 104 then edge12 i tok else edge13 i tok))) else (if i < 128 then (if i < 120 then edge14 i tok else edge15 i tok) else (if i < 136 then edge16 i tok else (if i < 144 then edge17 i tok else edge18 i tok))))) else (if i < 224 then (if i < 184 then (if i < 168 then (if i < 160 then edge19 i tok else edge20 i tok) else (if i < 176 then edge21 i tok else edge22 i tok)) else (if i < 200 then (if i < 192 then edge23 i tok else edge24 i tok) else (if i < 208 then edge25 i tok else (if i < 216 then edge26 i tok else edge27 i tok)))) else (if i < 264 then (if i < 240 then (if i < 232 then edge28 i tok else edge29 i tok) else (if i < 248 then edge30 i tok else (if i < 256 then edge31 i tok else edge32 i tok))) else (if i < 280 then (if i < 272 then edge33 i tok else edge34 i tok) else (if i < 288 then edge35 i tok else (if i < 296 then edge36 i tok else edge37 i tok))))))
def links (i tok : Nat) : Option DagLink :=
  match edge i tok with
  | some (d, 0) => some (d, 0)
  | _ => none
def minors : Array Minor := #[(M43.mask, 8, M43.raw), (M43sw.mask, 8, M43sw.raw), (M3.mask, 7, M3.raw), (M3sw.mask, 7, M3sw.raw)]
theorem autos : DagMovesOK mask goal 25 (dagMoves ([] : List (DagMoveRecord 25))) := by
  intro i m hm; simp [dagMoves] at hm
theorem valid : ∀ q ∈ minors, Minor.Valid goal q := by
  intro q hq
  simp only [minors, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · refine ⟨by unfold maskedFlat; decide +kernel, ?_⟩
    simpa [Minor.mask, Minor.raw, Minor.low, show goal &&& M43.mask = M43.goal by decide +kernel] using M43.lower
  · refine ⟨by unfold maskedFlat; decide +kernel, ?_⟩
    simpa [Minor.mask, Minor.raw, Minor.low, show goal &&& M43sw.mask = M43sw.goal by decide +kernel] using M43sw.lower
  · refine ⟨by unfold maskedFlat; decide +kernel, ?_⟩
    simpa [Minor.mask, Minor.raw, Minor.low, show goal &&& M3.mask = M3.goal by decide +kernel] using M3.lower
  · refine ⟨by unfold maskedFlat; decide +kernel, ?_⟩
    simpa [Minor.mask, Minor.raw, Minor.low, show goal &&& M3sw.mask = M3sw.goal by decide +kernel] using M3sw.lower
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
def cut (i tok : Nat) (s : RowState) : Bool :=
  match edge i tok with
  | some (c, 1) =>
    if c < 16 then
      match minors[c]? with
      | none => false
      | some q => cheapCut q.mask q.low s.1 q.raw s.2.1
    else
      Geometry.rectangleReject goal s (rectCode (c - 16))
  | _ => false
theorem cutOpen (i tok s) (v : MonoViable mask goal s) : cut i tok s = false := by
  unfold cut
  split
  · split
    · split
      · rfl
      · rename_i hm
        obtain ⟨nd, k, fit, run⟩ := v
        have proof := valid _ (Array.mem_of_getElem? hm)
        exact Bool.eq_false_iff.mpr (fun pos => cheapCut_sound proof.2 proof.1 nd fit pos run)
    · exact Geometry.rectangleOpen _ v
  · rfl
def check := directCheck mask goal neg states 299 #[] links cut
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem blk0 : treeBlock 0 60 check = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem blk60 : treeBlock 60 60 check = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem blk120 : treeBlock 120 60 check = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem blk180 : treeBlock 180 60 check = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem blk240 : treeBlock 240 59 check = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem scanned : treeBlock 0 299 check = true := (treeBlock_merge (left := 120) (right := 179) (treeBlock_merge (left := 60) (right := 60) blk0 blk60) (treeBlock_merge (left := 60) (right := 119) blk120 (treeBlock_merge (left := 60) (right := 59) blk180 blk240)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem lower : AOLower mask raw goal 10 := by
  refine lowerStock (states := states) (count := 299) (root := 0) (fuel := 9)
    (stockMaskedOfCheck (by decide +kernel)) (by unfold properWord; decide +kernel) (by decide +kernel)
    (by unfold Masked; decide +kernel) autos (by decide +kernel)
    cutOpen
    (fun i hi => directCheck_sound (treeBlock_at scanned (Nat.zero_le i) (by simpa using hi)))
    (by decide) rfl rfl (by decide +kernel)
end M4

end Certs

theorem completed : ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 11 ∧
    PEqualNP.Represents.Represents posted C := by
  rintro ⟨C, legal, size, right⟩
  obtain ⟨k, fit, run⟩ := representation_live C legal right
  have hcut : cheapCut Certs.M4.mask 10 11 Certs.M4.raw stock = true := by decide +kernel
  have hnotflat : ¬ maskedFlat Certs.M4.mask T := by unfold maskedFlat; decide +kernel
  have hlow : AOLower Certs.M4.mask Certs.M4.raw (T &&& Certs.M4.mask) 10 := by
    simpa [show T &&& Certs.M4.mask = Certs.M4.goal by decide +kernel] using Certs.M4.lower
  exact cheapCut_sound hlow hnotflat (by decide +kernel) (fit.trans size) hcut run

end PEqualNP.Outside.L_meta_63861

theorem PEqualNP.Outside.L_meta_63861 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17077346 (5 * i.val + j.val)) C)) := by
  rintro ⟨C, hmono, _, hsize, hrep⟩
  exact PEqualNP.Outside.L_meta_63861.completed ⟨C, hmono, hsize, hrep⟩
