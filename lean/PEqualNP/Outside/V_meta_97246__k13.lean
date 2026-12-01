import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97246__k13_aux

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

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

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws


def childCap (cap op : Nat) : Nat :=
  if op == 2 then (cap / 2 - 1) * 2 + 1 else cap - 2

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (cap, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 16)
  let b := (token / (4 * 3)) % 16
  if cap < 2 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (childCap cap op, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 3 + op) * 4 + keep
def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w


def replayRecipesB (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : (List Nat × Nat) :=
  List.rec (motive := fun _ => List Nat → (List Nat × Nat)) (fun _ => ([], 0))
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      let am := a &&& mask
      let bm := b &&& mask
      if needed.contains v && !availableB mask bank v && availableB mask bank am then
        if v == mask ^^^ am then
          let r := next (v :: bank)
          (v :: r.1, r.2)
        else if availableB mask bank bm && (v == am &&& bm || v == am ||| bm) then
          let r := next (v :: bank)
          (v :: r.1, r.2 + 1)
        else next bank
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, boundCap, goal) := bound
  let (cap, ws, history) := state
  let fuel := cap / 2
  let bfuel := boundCap / 2
  decide (fuel ≤ bfuel + ws.length) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let flats := flatCount mask ws
     let sstrict := cap % 2 == 0
     let bstrict := boundCap % 2 == 0
     if sstrict && flats ≥ fuel then true
     else
       let remaining := fuel - flats
       if remaining ≤ bfuel && (!bstrict || sstrict || remaining < bfuel) then
         let start := recipeStart mask stock ws
         if start.length + remaining ≤ bfuel then
           let needed := recipeClosure mask stock history start
           if needed.length + remaining ≤ bfuel then
             let rep := replayRecipesB mask needed history.reverse stock
             (rep.1.length + remaining ≤ bfuel) &&
               (!bstrict || sstrict || rep.2 + remaining < bfuel) &&
               ws.all (fun w => availableB mask (rep.1 ++ stock) (w &&& mask))
           else false
         else false
       else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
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

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b


def Masked (mask word : Nat) : Prop := word &&& mask = word

def CapLower (mask : Nat) (roots : List Nat) (target : Nat) (boundCap : Nat) : Prop :=
  (∀ w ∈ roots, Masked mask w) ∧ properWord mask target ∧ Masked mask target ∧
    ∀ k t S, LiveWord mask target k t S → (∀ w ∈ S, w ∈ roots) →
      k ≤ boundCap / 2 → (boundCap % 2 = 0 → k - t < boundCap / 2) → False

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, CapLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : CapLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def unaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a ∈ bank, properWord mask a ∧ out = mask ^^^ a
theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have ma := maskedAvailable all ha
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

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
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


theorem pullWordOp {mask target : Nat} {w : List Nat} {z : Nat} {k t : Nat} {S : Finset Nat} {isNot : Bool}
    (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ (if isNot then unaryWitness mask w z else binaryWitness mask w z))
    (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ k' - t' ≤ k - t + (if isNot then 0 else 1) ∧
      LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | hwit
      · exact False.elim ((hr.resolve_left hw) hp)
      · cases isNot with
        | true =>
          obtain ⟨a, ha, hp', eq⟩ := hwit
          subst z
          let U := S.erase (mask ^^^ a)
          have ht : LiveWord mask target k t (insert (mask ^^^ a) U) := by
            simpa [U, Finset.insert_erase hm] using h
          have hu : ∀ v ∈ U, v ∈ w := by
            intro v hv
            obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp hv
            simpa [hne] using sub v hm'
          have hf : (mask ^^^ a) ∉ insert a U := by
            intro hh
            rcases Finset.mem_insert.mp hh with eq | u
            · exact hw (eq.symm ▸ ha)
            · exact hw (hu _ u)
          exact ⟨k + 1, t + 1, insert a U, Nat.le_refl _, by omega,
            LiveWord.unary hp' hf ht, by simpa using And.intro ha hu⟩
        | false =>
          obtain ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩ := hwit
          subst z
          let U := S.erase (binWord d a b)
          have ht : LiveWord mask target k t (insert (binWord d a b) U) := by
            simpa [U, Finset.insert_erase hm] using h
          have hu : ∀ v ∈ U, v ∈ w := by
            intro v hv
            obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp hv
            simpa [hne] using sub v hm'
          have hf : binWord d a b ∉ insert a (insert b U) := by
            intro hh
            rcases Finset.mem_insert.mp hh with eq | u
            · exact hw (eq.symm ▸ ha)
            rcases Finset.mem_insert.mp u with eq | u
            · exact hw (eq.symm ▸ hb)
            · exact hw (hu _ u)
          exact ⟨k + 1, t, insert a (insert b U), Nat.le_refl _, by simp; omega,
            LiveWord.binary pa pb hab hf ht, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

theorem classifyUnary {bank : List Nat} {a : Nat}
    (ha : AvailableWord mask bank a) :
    wordRep mask bank (mask ^^^ a) ∨ unaryWitness mask bank (mask ^^^ a) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  by_cases hz : a = 0
  · exact Or.inl (by rw [hz]; simpa using cm)
  by_cases hm : a = mask
  · exact Or.inl (by rw [hm]; simpa using c0)
  exact Or.inr ⟨a, (ha.resolve_left hz).resolve_left hm, ⟨hz, hm⟩, rfl⟩
theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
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

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff]


theorem gateTokenFields {a b op keep : Nat} (hb : b < 16) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 16) = a ∧
    gateToken a b op keep / (4 * 3) % 16 = b := by
  unfold gateToken
  omega
def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb]


theorem unaryChild {mask cap a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha16 : a < 16) (hf : 2 ≤ cap) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (cap, ws, history) =
      some (childCap cap 2, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha16 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [Nat.not_lt_of_ge hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask cap a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb16 : b < 16)
    (hf : 2 ≤ cap) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (cap, ws, history) =
      some (childCap cap (if d then 1 else 0), insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb16 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_lt_of_ge hf, Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 / 2 ∧ (state.1 % 2 = 0 → k - t < state.1 / 2) ∧
    LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask cap k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 16) (hk : k + 1 ≤ cap / 2)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (cap, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (childCap cap 2, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (cap := cap) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ childCap cap 2 / 2; simp [childCap]; omega,
      by intro hev; change childCap cap 2 % 2 = 0 at hev; simp [childCap] at hev, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask cap k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 16) (hk : k + 1 ≤ cap / 2)
    (hstrict : cap % 2 = 0 → k + 1 - t < cap / 2)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (cap, ws, history) child ∧ WordViable mask target child := by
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
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (childCap cap (if d then 1 else 0), insertWord v rest, (v, x, y) :: history)
  have hcc : childCap cap (if d then 1 else 0) = cap - 2 := by cases d <;> rfl
  have htk : t ≤ k := (liveWordSize tail).1
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (cap := cap) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t,
      by change k ≤ childCap cap (if d then 1 else 0) / 2; rw [hcc]; omega,
      by intro hev; change childCap cap (if d then 1 else 0) % 2 = 0 at hev; change k - t < childCap cap (if d then 1 else 0) / 2; rw [hcc] at hev ⊢; have := hstrict (by omega); omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 16) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨cap, ws, history⟩ := state
  obtain ⟨nd, k, t, hk, hstrict, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width hk eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width hk hstrict eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width hk hstrict eq' xy.symm (by omega) fresh' tail'
theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons_cons _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatMasked (v : BitVec rows) : Masked (fullMask rows) v.toNat := by
  unfold Masked fullMask
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

abbrev maskedFlat (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m


def flatSet (m : Nat) (s : Finset (Nat)) := s.filter (maskedFlat m)
def visibleWords (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m

theorem flIns {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Nat) (s : Finset (Nat)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Nat) (s : Finset (Nat)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Nat) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Nat} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Nat} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *]

def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))


def buildableB (m g : Nat) : Nat → Nat → Finset Nat → Prop
  | 0, _, s => g ∈ s
  | n + 1, b, s => buildableB m g n b s ∨
    (∃ a ∈ s, buildableB m g n b (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ a2 ∈ s, ∃ d, 1 ≤ b ∧ buildableB m g n (b - 1) (insert (binWord d a a2) s))

theorem supplyPoolB {m g : Nat} {n b : Nat} {s q : Finset Nat}
    (sub : s ⊆ q) (h : buildableB m g n b s) : buildableB m g n b q := by
  induction n generalizing b s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, a2, ha2, d, hb1, h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a, sub ha, ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a, sub ha, a2, sub ha2, d, hb1, ih (Finset.insert_subset_insert _ sub) h⟩)

theorem maskedBuildStrict {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat)
    (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n b, n + (flatSet m s).card ≤ k ∧ b + (flatSet m s).card ≤ k - t ∧
      buildableB m (goal &&& m) n b (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock, visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n, b, capN, capB, built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at capN capB
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock, prIns]
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f, ff, ite_true] at capN capB card
      refine ⟨n, b, by omega, by omega, supplyPoolB ?_ built⟩
      intro w hw
      simp only [projectedStock, prIns, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f, nf, ite_false] at capN capB card
      refine ⟨n + 1, b, by omega, by omega, Or.inr (Or.inl ⟨_, old, supplyPoolB ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock, prIns, Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b0 d pa pb ab fresh tail ih =>
    let v := binWord d a b0
    obtain ⟨n, nb, capN, capB, built⟩ := ih
    have htk : t ≤ k := (liveWordSize tail).1
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (flatSet m (insert v u)).card ≤ k at capN
    change nb + (flatSet m (insert v u)).card ≤ k - t at capB
    rw [flIns nn] at capN capB
    have ca := flLe m a (insert b0 u)
    have cb := flLe m b0 u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b0
    · have budgetN : n + (flatSet m (insert a (insert b0 u))).card ≤ k + 1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b0 <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | (have vf : maskedFlat m v := flBoth fa fb; simp only [vf, ite_true] at capN; omega) | omega
      have budgetB : nb + (flatSet m (insert a (insert b0 u))).card ≤ (k + 1) - t := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b0 <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | (have vf : maskedFlat m v := flBoth fa fb; simp only [vf, ite_true] at capB; omega) | omega
      refine ⟨n, nb, budgetN, budgetB, supplyPoolB ?_ built⟩
      intro w hw
      simp only [projectedStock, prIns, Finset.mem_insert] at hw ⊢
      rcases hw with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬ maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬ maskedFlat m b0 := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have hsub : projectedStock m (insert (binWord d a b0) u) ⊆
          insert (binWord d (a &&& m) (b0 &&& m)) (projectedStock m (insert a (insert b0 u))) := by
        intro w hw
        simp only [projectedStock, prIns, Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto
      refine ⟨n + 1, nb + 1, by omega, by omega,
        Or.inr (Or.inr ⟨a &&& m, ?_, b0 &&& m, ?_, d, by omega, by simpa using supplyPoolB hsub built⟩)⟩
      · simp [projectedStock, prIns]
      · simp [projectedStock, prIns]

theorem liveOfBuildableB {m goal n b : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : buildableB m goal n b pool)
    (allM : ∀ w ∈ bank, Masked m w)
    (supply : ∀ w ∈ pool, AvailableWord m bank w)
    (hp : properWord m goal) :
    ∃ k t S, k ≤ n ∧ k - t ≤ b ∧ LiveWord m goal k t S ∧ ∀ w ∈ S, w ∈ bank := by
  induction n generalizing b pool bank with
  | zero =>
    have hm := ((supply goal h).resolve_left hp.1).resolve_left hp.2
    exact ⟨0, 0, {goal}, Nat.zero_le _, Nat.zero_le _, LiveWord.stop hp, by simpa using hm⟩
  | succ n ih =>
    rcases h with h | ⟨a, ha, h'⟩ | ⟨a, ha, a2, ha2, d, hb1, h'⟩
    · obtain ⟨k, t, S, hk, hb, live, sub⟩ := ih h allM supply
      exact ⟨k, t, S, by omega, hb, live, sub⟩
    · let z := m ^^^ a
      have mz : Masked m z := maskedGate allM (Or.inl ⟨a, supply a ha, rfl⟩)
      have allM' : ∀ w ∈ z :: bank, Masked m w := fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact mz
        · exact allM w hw
      have sup' : ∀ w ∈ insert z pool, AvailableWord m (z :: bank) w := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inr (Or.inr List.mem_cons_self)
        · rcases supply w hw with rfl | rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hm))
      obtain ⟨k, t, S, hk, hb, live, sub⟩ := ih h' allM' sup'
      have sub' : ∀ w ∈ S, w ∈ bank ++ [z] := fun w hw => by simpa [or_comm] using sub w hw
      obtain ⟨k', t', S', hk', hb', live', sub''⟩ :=
        pullWordOp (isNot := true) live (classifyUnary (supply a ha)) sub'
      exact ⟨k', t', S', by omega, by simp at hb'; omega, live', sub''⟩
    · let z := binWord d a a2
      have mz : Masked m z := maskedGate allM (Or.inr ⟨a, a2, supply a ha, supply a2 ha2, by cases d <;> simp [z, binWord]⟩)
      have allM' : ∀ w ∈ z :: bank, Masked m w := fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact mz
        · exact allM w hw
      have sup' : ∀ w ∈ insert z pool, AvailableWord m (z :: bank) w := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inr (Or.inr List.mem_cons_self)
        · rcases supply w hw with rfl | rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hm))
      obtain ⟨k, t, S, hk, hb, live, sub⟩ := ih h' allM' sup'
      have sub' : ∀ w ∈ S, w ∈ bank ++ [z] := fun w hw => by simpa [or_comm] using sub w hw
      obtain ⟨k', t', S', hk', hb', live', sub''⟩ :=
        pullWordOp (isNot := false) live (classifyBinary allM d (supply a ha) (supply a2 ha2)) sub'
      exact ⟨k', t', S', by omega, by simp at hb'; omega, live', sub''⟩

theorem buildableBMap {m n : Nat} (f : Nat → Nat)
    (_zero : f 0 = 0) (_ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {goal k b : Nat} {pool : Finset Nat}
    (h : buildableB m goal k b pool) :
    buildableB n (f goal) k b (pool.image f) := by
  induction k generalizing b pool with
  | zero => exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rcases h with h | ⟨a, ha, h'⟩ | ⟨a, ha, a2, ha2, d, hb1, h'⟩
    · exact Or.inl (ih h)
    · refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, ?_⟩)
      have hi := ih h'
      rw [Finset.image_insert, invert] at hi
      exact hi
    · refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f a2, Finset.mem_image_of_mem f ha2, d, hb1, ?_⟩)
      have hi := ih h'
      have hbin : f (binWord d a a2) = binWord d (f a) (f a2) := by
        cases d
        · exact meet a a2
        · exact join a a2
      rw [Finset.image_insert, hbin] at hi
      exact hi

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem replayMasked (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) (allM : ∀ w ∈ bank, Masked mask w) :
    ∀ w ∈ (replayRecipesB mask needed recipes bank).1, Masked mask w := by
  induction recipes generalizing bank with
  | nil => intro w hw; simp [replayRecipesB] at hw
  | cons rec recipes ih =>
    obtain ⟨w, a, b⟩ := rec
    change ∀ x ∈ (let v := w &&& mask; let am := a &&& mask; let bm := b &&& mask;
      if needed.contains v && !availableB mask bank v && availableB mask bank am then
        if v == mask ^^^ am then let r := replayRecipesB mask needed recipes (v :: bank); (v :: r.1, r.2)
        else if availableB mask bank bm && (v == am &&& bm || v == am ||| bm) then
          let r := replayRecipesB mask needed recipes (v :: bank); (v :: r.1, r.2 + 1)
        else replayRecipesB mask needed recipes bank
      else replayRecipesB mask needed recipes bank).1, Masked mask x
    dsimp only
    have mv : Masked mask (w &&& mask) := restrictWord mask w
    have allM' : ∀ x ∈ (w &&& mask) :: bank, Masked mask x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact mv
      · exact allM x hx
    split
    · split
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact mv
        · exact ih _ allM' x hx
      · split
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact mv
          · exact ih _ allM' x hx
        · exact ih bank allM
    · exact ih bank allM

theorem replayBinLeLen (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : (replayRecipesB mask needed recipes bank).2 ≤ (replayRecipesB mask needed recipes bank).1.length := by
  induction recipes generalizing bank with
  | nil => simp [replayRecipesB]
  | cons rec recipes ih =>
    obtain ⟨w, a, b⟩ := rec
    let step : List Nat × Nat :=
      let v := w &&& mask; let am := a &&& mask; let bm := b &&& mask
      if needed.contains v && !availableB mask bank v && availableB mask bank am then
        if v == mask ^^^ am then let r := replayRecipesB mask needed recipes (v :: bank); (v :: r.1, r.2)
        else if availableB mask bank bm && (v == am &&& bm || v == am ||| bm) then
          let r := replayRecipesB mask needed recipes (v :: bank); (v :: r.1, r.2 + 1)
        else replayRecipesB mask needed recipes bank
      else replayRecipesB mask needed recipes bank
    change step.2 ≤ step.1.length
    dsimp only [step]
    split
    · split
      · have h := ih ((w &&& mask) :: bank); simp only [List.length_cons]; omega
      · split
        · have h := ih ((w &&& mask) :: bank); simp only [List.length_cons]; omega
        · exact ih bank
    · exact ih bank

theorem pullReplayB {m goal : Nat} (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) (allM : ∀ w ∈ bank, Masked m w)
    {k t : Nat} {S : Finset Nat}
    (live : LiveWord m goal k t S)
    (sub : ∀ w ∈ S, w ∈ (replayRecipesB m needed recipes bank).1 ++ bank) :
    ∃ k' t' S', k' ≤ k + (replayRecipesB m needed recipes bank).1.length ∧
      k' - t' ≤ k - t + (replayRecipesB m needed recipes bank).2 ∧
      LiveWord m goal k' t' S' ∧ ∀ w ∈ S', w ∈ bank := by
  induction recipes generalizing bank with
  | nil => exact ⟨k, t, S, by simp [replayRecipesB], by simp [replayRecipesB], live, by simpa [replayRecipesB] using sub⟩
  | cons rec recipes ih =>
    obtain ⟨w, a, b⟩ := rec
    let v := w &&& m
    let am := a &&& m
    let bm := b &&& m
    have mv : Masked m v := restrictWord m w
    have allM' : ∀ x ∈ v :: bank, Masked m x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact mv
      · exact allM x hx
    let step : List Nat × Nat :=
      if needed.contains v && !availableB m bank v && availableB m bank am then
        if v == m ^^^ am then let r := replayRecipesB m needed recipes (v :: bank); (v :: r.1, r.2)
        else if availableB m bank bm && (v == am &&& bm || v == am ||| bm) then
          let r := replayRecipesB m needed recipes (v :: bank); (v :: r.1, r.2 + 1)
        else replayRecipesB m needed recipes bank
      else replayRecipesB m needed recipes bank
    change ∀ x ∈ S, x ∈ step.1 ++ bank at sub
    change ∃ k' t' S', k' ≤ k + step.1.length ∧ k' - t' ≤ k - t + step.2 ∧
      LiveWord m goal k' t' S' ∧ ∀ w ∈ S', w ∈ bank
    dsimp only [step] at sub ⊢
    split at sub
    · rename_i hcond
      have ham : AvailableWord m bank am := availableB_spec.mp (Bool.and_eq_true_iff.mp hcond).2
      split at sub
      · rename_i hun
        have hv : v = m ^^^ am := beq_iff_eq.mp hun
        simp only [hcond, ite_true, hun, List.length_cons]
        have sub1 : ∀ x ∈ S, x ∈ (replayRecipesB m needed recipes (v :: bank)).1 ++ (v :: bank) := fun x hx => by
          have := sub x hx
          simp only [List.mem_append, List.mem_cons] at this ⊢; tauto
        obtain ⟨k1, t1, S1, hk1, hb1, live1, s1⟩ := ih (v :: bank) allM' sub1
        have s1' : ∀ x ∈ S1, x ∈ bank ++ [v] := fun x hx => by simpa [or_comm] using s1 x hx
        obtain ⟨k2, t2, S2, hk2, hb2, live2, s2⟩ :=
          pullWordOp (isNot := true) live1 (hv ▸ classifyUnary ham) s1'
        exact ⟨k2, t2, S2, by omega, by simp at hb2; omega, live2, s2⟩
      · rename_i hnotun
        split at sub
        · rename_i hbin
          simp only [hcond, ite_true, hnotun, Bool.false_eq_true, ite_false, hbin, List.length_cons]
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at hbin
          obtain ⟨hbm, hgate⟩ := hbin
          have sub1 : ∀ x ∈ S, x ∈ (replayRecipesB m needed recipes (v :: bank)).1 ++ (v :: bank) := fun x hx => by
            have := sub x hx
            simp only [List.mem_append, List.mem_cons] at this ⊢; tauto
          obtain ⟨k1, t1, S1, hk1, hb1, live1, s1⟩ := ih (v :: bank) allM' sub1
          have s1' : ∀ x ∈ S1, x ∈ bank ++ [v] := fun x hx => by simpa [or_comm] using s1 x hx
          have hcls : wordRep m bank v ∨ binaryWitness m bank v := by
            rcases hgate with h1 | h2
            · rw [h1]; exact classifyBinary allM false ham hbm
            · rw [h2]; exact classifyBinary allM true ham hbm
          obtain ⟨k2, t2, S2, hk2, hb2, live2, s2⟩ := pullWordOp (isNot := false) live1 hcls s1'
          exact ⟨k2, t2, S2, by omega, by simp at hb2; omega, live2, s2⟩
        · rename_i hnotbin
          simp only [hcond, ite_true, hnotun, hnotbin, Bool.false_eq_true, ite_false]
          exact ih bank allM sub
    · rename_i hnotcond
      simp only [hnotcond, Bool.false_eq_true, ite_false]
      exact ih bank allM sub
theorem flatCountCard (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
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


theorem boundClosesSound {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : CapLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨cap, ws, history⟩ := state
  obtain ⟨cut, stock, boundCap, goal⟩ := bound
  dsimp only at known submask
  obtain ⟨nd, k, t, steps, hstrict, live⟩ := viable
  change k ≤ cap / 2 at steps
  change cap % 2 = 0 → k - t < cap / 2 at hstrict
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let fuel := cap / 2
  let flats := flatCount cut ws
  let sstrict : Bool := cap % 2 == 0
  let bfuel := boundCap / 2
  let bstrict : Bool := boundCap % 2 == 0
  let rep := replayRecipesB cut (recipeNeeded cut stock ws history) history.reverse stock
  change (decide (fuel ≤ bfuel + ws.length) && (target &&& cut) == goal && goal != 0 && goal != cut &&
    (if sstrict && flats ≥ fuel then true
     else
       if fuel - flats ≤ bfuel && (!bstrict || sstrict || fuel - flats < bfuel) then
         if (recipeStart cut stock ws).length + (fuel - flats) ≤ bfuel then
           if (recipeNeeded cut stock ws history).length + (fuel - flats) ≤ bfuel then
             (rep.1.length + (fuel - flats) ≤ bfuel) &&
               (!bstrict || sstrict || rep.2 + (fuel - flats) < bfuel) &&
               ws.all (fun w => availableB cut (rep.1 ++ stock) (w &&& cut))
           else false
         else false
       else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨_, goalEq⟩, nonzero⟩, nonflat⟩, scan⟩ := hc
  have pn : ¬ maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, b, hn, hb, build⟩ := maskedBuildStrict live cut submask pn
  rw [← flatCountCard cut nd] at hn hb
  change n + flats ≤ k at hn
  change b + flats ≤ k - t at hb
  split at scan
  · rename_i hsf
    simp only [beq_iff_eq, decide_eq_true_eq, sstrict] at hsf
    have hlt := hstrict hsf.1
    omega
  · split at scan <;> try contradiction
    split at scan <;> try contradiction
    split at scan <;> try contradiction
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at scan
    obtain ⟨⟨hLen, hBin⟩, sources⟩ := scan
    have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (rep.1 ++ stock) w := by
      intro w hw
      simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
        List.mem_toFinset] at hw
      rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
    have allMRep : ∀ w ∈ rep.1 ++ stock, Masked cut w := fun w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact replayMasked cut _ history.reverse stock known.1 w h1
      · exact known.1 w h2
    rw [goalEq] at build
    obtain ⟨k1, t1, S1, hk1, hb1, live1, sub1⟩ := liveOfBuildableB build allMRep supply known.2.1
    obtain ⟨k2, t2, S2, hk2, hb2, live2, sub2⟩ := pullReplayB _ history.reverse stock known.1 live1 sub1
    have hble := replayBinLeLen cut (recipeNeeded cut stock ws history) history.reverse stock
    dsimp only [rep, fuel, flats, bfuel] at hLen hBin hn hb
    apply known.2.2.2 k2 t2 S2 live2 sub2 (by omega)
    intro hbev
    have hbr : bstrict = true := by simp [bstrict, hbev]
    rcases hBin with (hbf | hs) | hbinlt
    · rw [hbr] at hbf; exact Bool.noConfusion hbf
    · have hs0 : cap % 2 = 0 := by simpa [sstrict] using hs
      have hlt := hstrict hs0
      omega
    · omega

theorem knownClosesSound {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : (Fin rows → Bool)) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits]; rfl

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Nat) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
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

theorem kw_step (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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

def KWPartition (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Nat} {k : Nat} {S : Finset Nat}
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

theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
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

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := 0xffffffffffffffffffffffffffffffffffff

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 0x1001001001001001001001001001001001

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2


theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

def witnessWord (w : (Nat × Nat × Nat)) : Nat := w.1

def essentialB (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

theorem essentialWordsIn {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live


theorem essentialLower {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {boundCap : Nat}
    (proper : properWord mask target)
    (goalMask : Masked mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : boundCap ≤ 2 * ((witnesses.map witnessWord).toFinset.card - 2) + 1)
    (hcard : 2 ≤ (witnesses.map witnessWord).toFinset.card) :
    CapLower mask stock target boundCap := by
  refine ⟨masked, proper, goalMask, fun k t S live sub hk hstrict => ?_⟩
  have card := Finset.card_le_card (essentialWordsIn ok sub live)
  have size := (liveWordSize live).2
  by_cases he : boundCap % 2 = 0
  · have := hstrict he; omega
  · omega

theorem essentialLift {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {boundCap cut priorCap : Nat}
    (proper : properWord mask target)
    (goalMask : Masked mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (supplies : ∀ w ∈ stock, AvailableWord cut cutStock (w &&& cut))
    (known : CapLower cut cutStock (target &&& cut) priorCap)
    (bound : boundCap ≤ priorCap + 2 * (flatSet cut (witnesses.map witnessWord).toFinset).card) :
    CapLower mask stock target boundCap := by
  refine ⟨masked, proper, goalMask, fun k t S live sub hk hstrict => ?_⟩
  have subW := essentialWordsIn ok sub live
  have subFlat : flatSet cut (witnesses.map witnessWord).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬ maskedFlat cut target := by simpa [maskedFlat, properWord] using known.2.1
  obtain ⟨n, b, hn, hb, built⟩ := maskedBuildStrict live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvailableWord cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨k', t', S', hk', hb', live', sub'⟩ := liveOfBuildableB built known.1 starts known.2.1
  apply known.2.2.2 k' t' S' live' sub' (by omega)
  intro hpe
  by_cases hbe : boundCap % 2 = 0
  · have := hstrict hbe; omega
  · omega

theorem antiEssentialLower {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {boundCap p n : Nat}
    (proper : properWord mask target)
    (goalMask : Masked mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (hp : target.testBit p = true) (hn : target.testBit n = false)
    (hanti : stock.all (fun w => !(w.testBit p) || w.testBit n) = true)
    (bound : boundCap ≤ 2 * ((witnesses.map witnessWord).toFinset.card - 1) + 1)
    (hcard : 1 ≤ (witnesses.map witnessWord).toFinset.card) :
    CapLower mask stock target boundCap := by
  refine ⟨masked, proper, goalMask, fun k t S live sub hk _ => ?_⟩
  have card := Finset.card_le_card (essentialWordsIn ok sub live)
  have size := (liveWordSize live).2
  have ht : t ≠ 0 := by
    intro h0
    subst h0
    obtain ⟨w, hw, wp, wn⟩ := liveDirected live hp hn
    have hall := List.all_eq_true.mp hanti w (sub w hw)
    simp [wp, wn] at hall
  omega

theorem antiCapEvenToOdd {mask target : Nat} {stock : List Nat} {fuel p n : Nat}
    (hp : target.testBit p = true) (hn : target.testBit n = false)
    (hanti : stock.all (fun w => !(w.testBit p) || w.testBit n) = true)
    (heven : CapLower mask stock target (2 * fuel)) :
    CapLower mask stock target (2 * fuel + 1) := by
  refine ⟨heven.1, heven.2.1, heven.2.2.1, fun k t S live sub hk _ => ?_⟩
  have htk : t ≤ k := (liveWordSize live).1
  have ht : t ≠ 0 := by
    intro h0
    subst h0
    obtain ⟨w, hw, wp, wn⟩ := liveDirected live hp hn
    have hall := List.all_eq_true.mp hanti w (sub w hw)
    simp [wp, wn] at hall
  exact heven.2.2.2 k t S live sub (by omega) (fun _ => by omega)

def unpackWitnesses (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 14) 0, (code >>> 7) &&& 127, code &&& 127) :: rest) codes
def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal


def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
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

theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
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

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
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

theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0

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

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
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

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Nat} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Nat} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem liveMaskedImage {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Nat} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : Masked mask v)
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

def dagMoveWords (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

def chartRow (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := chartBits w chart.val

def ChartOK (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw


theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {cap : Nat}
    (ok : ChartOK goal chart) (tight : ws.length * 2 = cap + 1)
    (viable : WordViable mask goal (cap, ws, [])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd, k, t, hcap, _, live⟩ := viable
  change k ≤ cap / 2 at hcap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)
def dagForceWord {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Nat) (cont : Nat → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]


def dagBoundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, boundCap, goal) := bound
  let (cap, ws, history) := state
  let fuel := cap / 2
  let bfuel := boundCap / 2
  Nat.ble fuel (bfuel + ws.length) && Nat.beq (target &&& mask) goal && !Nat.beq goal 0 && !Nat.beq goal mask &&
    (let sstrict := Nat.beq (cap % 2) 0
     let bstrict := Nat.beq (boundCap % 2) 0
     dagForceWord (flatCount mask ws) (fun flats =>
       if sstrict && Nat.ble fuel flats then true
       else
         dagForceWord (fuel - flats) (fun remaining =>
           if Nat.ble remaining bfuel && (!bstrict || sstrict || Nat.blt remaining bfuel) then
             dagForceWords (recipeStart mask stock ws) (fun start =>
               if Nat.ble (start.length + remaining) bfuel then
                 dagForceWords (recipeClosure mask stock history start) (fun needed =>
                   if Nat.ble (needed.length + remaining) bfuel then
                     let rep := replayRecipesB mask needed history.reverse stock
                     dagForceWords rep.1 (fun repW =>
                       dagForceWord rep.2 (fun repB =>
                         Nat.ble (repW.length + remaining) bfuel &&
                           (!bstrict || sstrict || Nat.blt (repB + remaining) bfuel) &&
                           ws.all (fun w => availableB mask (repW ++ stock) (w &&& mask))))
                   else false)
               else false)
           else false)))

theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨cap, ws, history⟩ := state
  obtain ⟨mask, stock, boundCap, goal⟩ := bound
  have hbeq : ∀ a b : Nat, Nat.beq a b = (a == b) := fun a b => by
    apply Bool.eq_iff_iff.mpr; simp [Nat.beq_eq]
  have hble : ∀ a b : Nat, Nat.ble a b = decide (a ≤ b) := fun a b => by
    apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq]
  have hblt : ∀ a b : Nat, Nat.blt a b = decide (a < b) := fun a b => by
    apply Bool.eq_iff_iff.mpr; simp [Nat.blt_eq]
  simp only [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, hbeq, hble, hblt, bne, decide_eq_true_eq]

def dagKnownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

def dagAllowedRoot (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Nat) (stock : List Nat) (cap : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock cap token) else none
      else (previous (parent - 1)).bind (childState mask token)) (cap / 2 + 1)) i
def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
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

def dagPartition (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same


def dagForceCache (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0


def dagSampleMiss (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 14 (dagHighest missing)])

def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 127
    let n := code >>> 7
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 7) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (cap, ws, _) := state
  cap == 0 || ws.length * 2 > cap + 1 ||
    (!ws.contains goal &&
      (cap == 1 ||
        (if ws.length * 2 == cap + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        (if ws.length * 2 == cap + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal)) ||
        cut state))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n cap token : Nat) : Bool :=
  cap < 2 || dagSizeFloor n (token / 4 % 3) (token % 4) * 2 > childCap cap (token / 4 % 3) + 1

def dagKept (ws : List Nat) (op keep x y : Nat) : List Nat :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (cap, ws, history) := state
  if cap < 2 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (childCap cap op, insertWord out (dagKept ws op keep x y), (out, x, y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 16) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨cap,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

def dagTagBases (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*16)) (0,0,0)
  let y := bank.getD (token / (4*3) % 16) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Nat) (root : List (Nat × (Nat × Nat))) (cap : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (cap / 2 + 1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 128) ||| (tail <<< 128)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 128)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (128*a)) ||| (if right then 0 else 1 <<< (128*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 127) (fun p =>
        dagForceWord (code >>> 7) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 128 && Nat.blt n 128 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 128) :
    (dagPackWords ws).testBit (128*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 128) ||| (dagPackWords ws <<< 128)).testBit (128*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, fullMask, Nat.testBit_two_pow_sub_one]
    cases i with
    | zero => simp [width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 128 ≤ 128*i.succ+row := by omega
      have offset : 128*i.succ+row-128 = 128*i+row := by omega
      have past : ¬ 128*i.succ+row < 128 := by omega
      simp [crossed, offset, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (128*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 128)).testBit (128*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 128 ≤ 128*i.succ := by omega
      have offset : 128*i.succ-128 = 128*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 16) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep * 2 == childCap state.1 op + 1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (cap, ws, history) => dagForceWords ws (fun forced =>
                            let child := (cap, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (cap, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (cap, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (cap : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock cap token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨cap, ws, history⟩ := state
  have ⟨nd, k, t, hcap, hstrict, live⟩ := viable
  change k ≤ cap / 2 at hcap
  change cap % 2 = 0 → k - t < cap / 2 at hstrict
  have hsz := liveWordSize live
  have htk : t ≤ k := hsz.1
  have card := hsz.2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have hnz : cap ≠ 0 := by
    intro h0
    have := hstrict (by omega)
    omega
  have fit : ¬ ws.length * 2 > cap + 1 := by
    by_cases he : cap % 2 = 0
    · have := hstrict he; omega
    · omega
  by_cases h1 : cap = 1
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_, eq, _⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, hnz, fit, hm]
  by_cases tight : ws.length * 2 = cap + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (cap, ws, []) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, hnz, h1, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, hnz, fit, h1, tight, sep, noCut]

theorem dagInsertLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length * 2 > child.1 + 1 := by
  obtain ⟨cap, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 16)
  let j := token / (4 * 3) % 16
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := cap < 2 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (childCap cap op, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have h2 : ¬ cap < 2 := by
    intro hlt
    simp [bad, hlt] at hb
  have eq : (childCap cap op, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length * 2 > childCap cap op + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2' := dagKeepLength b y (keepWord a x ws)
  simp only [dagTooWide, decide_eq_true_eq, Bool.or_eq_true] at wide
  have hw : dagSizeFloor ws.length op keep * 2 > childCap cap op + 1 := wide.resolve_left h2
  unfold dagSizeFloor at hw
  dsimp only [rest, a, b, op, keep] at *
  omega

theorem dagKeepMem {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (128*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (128*j)).testBit (128*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, show 128*j ≠ 128*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 127
  let n := code >>> 7
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (128*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 128) :
      ((signal >>> j) &&& marks).testBit (128*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (128*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (128*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep * 2 == childCap state.1 op + 1) pairs = false := by
  obtain ⟨cap,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := cap < 2 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (childCap cap op, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (childCap cap op, insertWord out bank, (out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,hcap,_,live⟩ := viable
  change k ≤ childCap cap op / 2 at hcap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep * 2 == childCap cap op + 1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep * 2 == childCap cap op + 1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep * 2 = childCap cap op + 1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨cap,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨cap,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem childStateData {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨cap,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 16)
  let b := token / (4 * 3) % 16
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := cap < 2 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (childCap cap op, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (childCap cap op, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have h2 : 2 ≤ cap := by
    by_contra! h
    simp [bad, h] at hb
  refine ⟨by change childCap cap op < cap; unfold childCap; split <;> omega, ?_⟩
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
def DagMovesOK (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w


def dagMoves (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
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

theorem dagLinked {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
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


theorem dagAllNodes {mask goal : Nat} {width rootCap count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock rootCap forest) moves links sample tags) = true) :
    ∀ cap i saved, i < count → dagTrace mask stock rootCap forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap / 2 → (cap % 2 = 0 → k - t < cap / 2) →
        ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sCap k t kBound strictBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := dagTrace mask stock rootCap forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd, k, t, sCap ▸ kBound, sCap ▸ strictBound, live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simp [hit] at absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sCap ▸ less
    obtain ⟨_,k',t',fits,strict',clive⟩ := cv
    obtain ⟨j,dest,bound,restore,capEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore capEq k' t' fits strict' tail

theorem dagCapLower {mask goal : Nat} {width rootCap count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock rootCap forest) moves links 0)
      stock rootCap = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock rootCap forest) moves links sample tags) = true) :
    CapLower mask stock goal rootCap := by
  refine ⟨stockMasked, proper, goalMask, fun k t S live sub hk hstrict => ?_⟩
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock rootCap token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := ⟨(rootWordSublist stock token).nodup stockNd, k, t, hk, hstrict, by rwa [eq']⟩
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock rootCap forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,capEq,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish rootCap i s hi restore capEq k t hk hstrict plan
def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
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

def projectDAGStock (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def dagShift (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (word : Nat) : Nat :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Nat → Nat → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (i : Nat) :
    dagShift mask move (2 ^ i) = if mask.testBit i then mixMove move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [same]
  rw [dagShift, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [mixMoveLinear]
    simp

theorem dagShiftUniqueSpec {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {n : Nat} {occupied : Nat}
    (ok : dagShiftUnique mask move n occupied = true) :
    (∀ j < n, ∀ b, (dagShift mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (dagShift mask move (2^j)).testBit b = true →
      (dagShift mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := mixMove move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (dagShiftUnique mask move n))
      else dagShiftUnique mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : dagShift mask move (2^n) = 0 := by simp [dagShiftBasis,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,dagForceWordEq,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : dagShift mask move (2^n) = col := by simp [dagShiftBasis,active,col]
      have old {j b : Nat} (hj : j < n) (h : (dagShift mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c

theorem dagShiftGates {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {width : Nat}
    (bounded : Masked (fullMask width) mask) (checked : dagShiftUnique mask move width 0 = true) :
    (∀ a b, dagShift mask move (a &&& b) = dagShift mask move a &&& dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ||| b) = dagShift mask move a ||| dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ^^^ b) = dagShift mask move a ^^^ dagShift mask move b) := by
  let f := dagShift mask move
  have lin := dagShiftLinear mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [Masked,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,dagShiftBasis,zero] at a
    exact (dagShiftUniqueSpec checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj


def dagShiftCheck (width mask goal oldMask oldGoal : Nat) (stock old : List Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w)) &&
    stock.all (fun w => w &&& mask == w) && (goal &&& mask == goal) && goal != 0 && goal != mask

theorem dagShiftLower {width mask goal oldMask oldGoal : Nat} {stock old : List Nat} {boundCap : Nat}
    (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (origin : CapLower oldMask old oldGoal boundCap)
    (ok : dagShiftCheck width mask goal oldMask oldGoal stock old move = true) :
    CapLower mask stock goal boundCap := by
  simp only [dagShiftCheck, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨bounded, unique⟩, masks⟩, goals⟩, supply⟩, stM⟩, gm⟩, gnz⟩, gnm⟩ := ok
  obtain ⟨andG, orG, xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [dagShiftLinear]
    simp
  have hst : ∀ w ∈ stock, Masked mask w := stockMaskedOfCheck (by simpa using stM)
  have hsup : ∀ w ∈ stock, AvailableWord oldMask old (dagShift mask move w) := suppliesOfCheck supply
  refine ⟨hst, ⟨gnz, gnm⟩, gm, fun k t S live sub hk hstrict => ?_⟩
  have pf : ¬ maskedFlat mask goal := by simpa [maskedFlat, gm] using And.intro gnz gnm
  obtain ⟨n, b, hn, hb, built⟩ := maskedBuildStrict live mask (by simp) pf
  have hmap := buildableBMap (dagShift mask move) zero masks (fun a => by rw [xorG, masks]) andG orG built
  rw [gm, goals] at hmap
  have startSup : ∀ w ∈ (projectedStock mask S).image (dagShift mask move), AvailableWord oldMask old w := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hv
    rcases hv with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl zero
    · exact Or.inr (Or.inl masks)
    · rw [hst x (sub x hx)]
      exact hsup x (sub x hx)
  obtain ⟨k', t', S', hk', hb', live', sub'⟩ := liveOfBuildableB hmap origin.1 startSup origin.2.1
  exact origin.2.2.2 k' t' S' live' sub' (by omega) (fun he => by have := hstrict he; omega)
def moveSchedule (stages : Array (List (Nat × Nat) × List (Nat × Nat))) (indices : List Nat) : (List (List (Nat × Nat) × List (Nat × Nat))) :=
  List.rec [] (fun i _ rest => stages[i]?.getD ([],[]) :: rest) indices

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

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)

theorem hcsEvalWord {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) 
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ x, C.eval (List.ofFn x) = f x) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let y : Fin n → Bool := fun k => j.testBit k.val
  have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hfg : goal.getLsbD j = f y :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj : (C.wires (List.ofFn y)).getD C.output false = f y := hev y
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn y)).getD C.output false = f y at hevj
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]


def isNotOp : PEqualNP.CircuitLowerBounds.GateOp → Bool
  | PEqualNP.CircuitLowerBounds.GateOp.not => true
  | _ => false

theorem hcsGateClassify {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    wordRep (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat ∨
      (if isNotOp g.op
       then unaryWitness (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat
       else binaryWitness (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat) := by
  have allM : ∀ w ∈ bank.map BitVec.toNat, Masked (fullMask rows) w := by
    intro w hw
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    exact toNatMasked v
  have c0 : wordRep (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) := Or.inr fun h => h.2 rfl
  have avRep {w : Nat} (hw : AvailableWord (fullMask rows) (bank.map BitVec.toNat) w) :
      wordRep (fullMask rows) (bank.map BitVec.toNat) w := by
    rcases hw with rfl | rfl | hm
    · exact c0
    · exact cm
    · exact Or.inl hm
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil =>
      exact Or.inl (by
        have h : (hcsGateVal bank ⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩).toNat = fullMask rows := by
          simp [hcsGateVal, fullMask]
        rw [h]; exact cm)
    | cons a t =>
      cases t with
      | nil => exact Or.inl (by simpa [hcsGateVal] using avRep (toNatAvailable bank a))
      | cons b t =>
        cases t with
        | nil =>
          have h := classifyBinary allM false (toNatAvailable bank a) (toNatAvailable bank b)
          simpa [hcsGateVal, binWord, BitVec.toNat_and, isNotOp] using h
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl (by simpa [hcsGateVal] using c0)
    | cons a t =>
      cases t with
      | nil => exact Or.inl (by simpa [hcsGateVal] using avRep (toNatAvailable bank a))
      | cons b t =>
        cases t with
        | nil =>
          have h := classifyBinary allM true (toNatAvailable bank a) (toNatAvailable bank b)
          simpa [hcsGateVal, binWord, BitVec.toNat_or, isNotOp] using h
        | cons c t => simp at hlen
  · cases ins with
    | nil =>
      exact Or.inl (by
        have h : (hcsGateVal bank ⟨PEqualNP.CircuitLowerBounds.GateOp.not, []⟩).toNat = fullMask rows := by
          simp [hcsGateVal, fullMask]
        rw [h]; exact cm)
    | cons a t =>
      have hav := toNatAvailable bank a
      have hn : (hcsGateVal bank ⟨PEqualNP.CircuitLowerBounds.GateOp.not, a :: t⟩).toNat =
          fullMask rows ^^^ (bank.getD a 0).toNat := by
        simpa [hcsGateVal] using notNat (bank.getD a 0)
      change wordRep (fullMask rows) (bank.map BitVec.toNat) _ ∨
        unaryWitness (fullMask rows) (bank.map BitVec.toNat) _
      rw [hn]
      exact classifyUnary hav

theorem hcsExtractLive {rows : Nat} (bank : List (BitVec rows)) (target : Nat)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2)
    (hit : AvailableWord (fullMask rows) ((gs.foldl hcsStep bank).map BitVec.toNat) target)
    (hp : properWord (fullMask rows) target) :
    ∃ k t S, k ≤ gs.length ∧ k - t ≤ gs.countP (fun g => !isNotOp g.op) ∧
      LiveWord (fullMask rows) target k t S ∧ ∀ w ∈ S, w ∈ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil =>
    have hm := (hit.resolve_left hp.1).resolve_left hp.2
    exact ⟨0, 0, {target}, Nat.zero_le _, Nat.zero_le _, LiveWord.stop hp, by simpa using hm⟩
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    obtain ⟨k, t, S, hk, hbin, live, sub⟩ :=
      ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) hit
    have sub' : ∀ w ∈ S, w ∈ bank.map BitVec.toNat ++ [(hcsGateVal bank g).toNat] := by
      simpa [hcsStep] using sub
    obtain ⟨k', t', S', hk', hbin', live', sub''⟩ :=
      pullWordOp live (hcsGateClassify bank g hg.1 hg.2) sub'
    refine ⟨k', t', S', by simp only [List.length_cons]; omega, ?_, live', sub''⟩
    simp only [List.countP_cons]
    cases hnot : isNotOp g.op
    · simp only [hnot, Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at hbin' ⊢
      omega
    · simp only [hnot, ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at hbin' ⊢
      omega

theorem capLowerEq {m1 m2 g1 g2 c : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : CapLower m1 b1 g1 c) : CapLower m2 b2 g2 c := by
  subst hm; subst hb; subst hg; exact h

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min boundCap : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (hCap : 2 * (min - 1) + 1 ≤ boundCap) (hmin : 1 ≤ min)
    (claim : CapLower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat boundCap)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  by_contra hlt
  obtain ⟨C, hfan, hsz, hev⟩ := h
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := hcsEvalWord raw goal f hRaw hGoal C hfan hev
  have av : AvailableWord (fullMask (2 ^ n)) (eb.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases hget : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? hget)))
  obtain ⟨k, u, S, hk, _, live, sub⟩ := hcsExtractLive raw goal.toNat C.gates hfan av claim.2.1
  have hlen : C.gates.length ≤ t := hsz
  have hku : u ≤ k := (liveWordSize live).1
  exact claim.2.2.2 k u S live sub (by omega) (fun _ => by omega)


theorem hcsUpper {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n))
    (f : (Fin n → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (hEval : (C.gates.foldl hcsStep raw).getD C.output 0 = goal) :
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  intro x
  let r := (encodePoint x).toNat
  have hr : r < 2 ^ n := BitVec.isLt _
  have hrx : (fun j : Fin n => r.testBit j.val) = x := by
    funext j
    change (encodePoint x).getLsbD j.val = x j
    exact encodeBit x j
  have hbank : raw.map (fun v => v.getLsbD r) = List.ofFn x := by
    rw [← hrx]
    exact beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le r) (Nat.zero_add _ ▸ hr))
  have hfg : goal.getLsbD r = f x := by
    rw [← hrx]
    exact beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le r) (Nat.zero_add _ ▸ hr))
  have hbits := hcsFoldBits raw ⟨r, hr⟩ C.gates hfan
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn x)).getD C.output false = f x
  rw [← hbank, ← hbits, ← hcsGetDBit, hEval, hfg]

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x99999999999999999999999999999999, 0), (0x22222222222222222222222222222222, 1)], [(0x44444444444444444444444444444444, 1)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5, 0), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0x50505050505050505050505050505050, 3)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaa55aa55aa55aa55aa55aa55aa55aa55, 0), (0xaa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0x55005500550055005500550055005500, 7)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaaaa5555aaaa5555aaaa5555aaaa5555, 0), (0xaaaa0000aaaa0000aaaa0000aaaa, 15)], [(0x55550000555500005555000055550000, 15)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaaaaaaaa55555555aaaaaaaa55555555, 0), (0xaaaaaaaa00000000aaaaaaaa, 31)], [(0x55555555000000005555555500000000, 31)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaaaaaaaaaaaaaaaa5555555555555555, 0), (0xaaaaaaaaaaaaaaaa, 63)], [(0x55555555555555550000000000000000, 63)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x30303030303030303030303030303030, 2)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcc33cc33cc33cc33cc33cc33cc33cc33, 0), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x33003300330033003300330033003300, 6)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccc3333cccc3333cccc3333cccc3333, 0), (0xcccc0000cccc0000cccc0000cccc, 14)], [(0x33330000333300003333000033330000, 14)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccccccc33333333cccccccc33333333, 0), (0xcccccccc00000000cccccccc, 30)], [(0x33333333000000003333333300000000, 30)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf00ff00ff00ff00ff00ff00ff00ff00f, 0), (0xf000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f00, 4)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f00f0ff0f00f0ff0f00f0ff0f00f0f, 0), (0xf0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f0000, 12)])
def moveStage12 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f, 0), (0xf0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f00000000, 28)])
def moveStage13 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff0000ffff0000ffff0000ffff0000ff, 0), (0xff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff0000, 8)])
def moveStage14 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff0000ff00ffff00ff0000ff00ff, 0), (0xff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff00000000, 24)])
def moveStage15 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff00ff00ff0000ff00ff00ff00ff, 0), (0xff00ff00ff00ff00, 56)], [(0xff00ff00ff00ff0000000000000000, 56)])
def moveStage16 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff00000000ffffffff00000000ffff, 0), (0xffff000000000000ffff0000, 16)], [(0xffff000000000000ffff00000000, 16)])
def moveStage17 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff0000ffff00000000ffff0000ffff, 0), (0xffff0000ffff0000, 48)], [(0xffff0000ffff0000000000000000, 48)])
def moveStage18 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff0000ffff0000ffff0000ffff, 16)], [(0xffff0000ffff0000ffff0000ffff0000, 16)])
def moveStage19 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffff00000000ffffffff, 32)], [(0xffffffff00000000ffffffff00000000, 32)])
def moveStage20 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffffffffffff, 64)], [(0xffffffffffffffff0000000000000000, 64)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9, moveStage10, moveStage11, moveStage12, moveStage13, moveStage14, moveStage15, moveStage16, moveStage17, moveStage18, moveStage19, moveStage20]
def sBase : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def sGoal : Nat := 0x511150007131700051115030713ff
def s0Mask : Nat := 0xff0000000000000000
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 2]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 9, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[65, 66, 68, 64, 65, 65, 65, 65, 65, 65, 65, 65, 67, 69, 70, 71, 67, 67, 67, 67, 67, 67, 67, 67], rfl⟩
def s0Sample : (Nat × Nat) := (0x870a2c48b063448706342, 6)
def s0Witnesses := unpackWitnesses s0StockWords [8515, 24771, 41157]
def s0Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x40e1 0xba06d4208007 5 2 9 1 2 2
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x22e i
def s0Tags := dagTraceTags s0Mask 6 (dagTagBases s0StockWords 0x1484a 0x1d9fa 6) 8 s0Data
def s0States := dagTrace s0Mask s0StockWords 8 s0Data
def s0Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 4, 5, 6] 0 i.val)
def s0Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 4, 5, 6] 0 i.val)
def s0Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 1, 0, 3, 4, 5, 6] 0 i.val)
def s0Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 1, 0, 3, 4, 5, 6] 0 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0]), s0Move0Map, s0Move0Inverse), ((moveSchedule moveStages [1]), s0Move1Map, s0Move1Inverse)]
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 128 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 2 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 8 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 2 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 2 s0States s0Moves s0Links 0) s0StockWords 8 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 2 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 2 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0StockEven : CapLower s0Mask s0StockWords s0Goal 8 := by
  apply dagCapLower _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp only [s0Cuts, List.not_mem_nil]
    intro b h
    exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : CapLower s0Mask s0StockWords s0Goal 9 := antiCapEvenToOdd (fuel := 4) (p := 65) (n := 67) (by decide +kernel) (by decide +kernel) (by decide +kernel) s0StockEven
def s1Mask : Nat := 0xffff0000000000000000
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 2, 3]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 11, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [8515, 24771, 41157, 57674]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : CapLower s1Mask s1StockWords s1Goal 11 := by
  apply essentialLift (witnesses := s1Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s2Mask : Nat := 0xff00ff0000000000000000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 2, 4]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 11, s2Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : CapLower s2Mask s2StockWords s2Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 13]) s1Stock (by decide +kernel)
def s3Mask : Nat := 0xff000000ff0000000000000000
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 2, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 11, s3Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : CapLower s3Mask s3StockWords s3Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 13, 14]) s1Stock (by decide +kernel)
def s4Mask : Nat := 0xa0a0a0a000000000a0a0a0a
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [1, 3, 4, 6]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 13, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[3, 25, 73, 81, 9, 17, 65, 1, 3, 3, 3, 3, 89, 11, 19, 67, 27, 75, 83, 91, 89, 89, 89, 89], rfl⟩
def s4Sample : (Nat × Nat) := (0x999160ecd136661c1b324983b266183, 9)
def s4Witnesses := unpackWitnesses s4StockWords [1163, 16779, 33171, 49603]
def s4Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x8c1182304608c118220c21840e91b1322640a901a001 0x38d839a8f66c35a028d42408f1b031a4ec342c28aa6c69a028d424089a6d966ca1ab9da759a155a0e0ebdce720df1cdb18d514d4902b8c27501f4c1b10130c0f08090408000f 11 5 10 4 2 5
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 4 13 0x6a2340da451423508104df16d8b545a8213107882441020f0 i
def s4Tags := dagTraceTags s4Mask 9 (dagTagBases s4StockWords 0x2c58a5485 0x2ddb9d5b5 9) 12 s4Data
def s4States := dagTrace s4Mask s4StockWords 12 s4Data
def s4Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 3, 5, 6] 0 i.val)
def s4Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 3, 5, 6] 0 i.val)
def s4Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 6, 4, 5, 3] 0 i.val)
def s4Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 6, 4, 5, 3] 0 i.val)
def s4Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 6, 5, 4] 0 i.val)
def s4Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 6, 5, 4] 0 i.val)
def s4MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [13]), s4Move0Map, s4Move0Inverse), ((moveSchedule moveStages [15]), s4Move1Map, s4Move1Inverse), ((moveSchedule moveStages [17]), s4Move2Map, s4Move2Inverse)]
def s4Moves := dagMoves s4MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Autos : DagMovesOK s4Mask s4Goal 128 s4Moves := dagMovesOfCheck (by decide +kernel)
def s4Check := dagCheckNode s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) 15 s4States s4Moves s4Links s4Sample s4Tags
def s4RootAt (token : Nat) : Bool :=
  let s := rootState s4StockWords 12 token
  !dagAllowedRoot s4Witnesses s.2.1 || dagLocal s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s ||
  dagRef 15 s4States s4Moves s4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock0 : treeBlock 0 16 s4RootAt = true := by decide +kernel
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 15 s4States s4Moves s4Links 0) s4StockWords 12 = true := s4RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 15 s4Check = true := by decide +kernel
theorem s4Blocks : treeBlock 0 15 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4StockEven : CapLower s4Mask s4StockWords s4Goal 12 := by
  apply dagCapLower _ _ _ _ s4Autos _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · simp only [s4Cuts, List.not_mem_nil]
    intro b h
    exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : CapLower s4Mask s4StockWords s4Goal 13 := antiCapEvenToOdd (fuel := 6) (p := 3) (n := 11) (by decide +kernel) (by decide +kernel) (by decide +kernel) s4StockEven
def s5Mask : Nat := 0x222222220000000022222222
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [2, 3, 4, 6]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 13, s5Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : CapLower s5Mask s5StockWords s5Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [6]) s4Stock (by decide +kernel)
def s6Mask : Nat := 0xf0f0f0f0000000000000000
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 3, 4]
def s6Cuts : List (Nat × List Nat × Nat × Nat) := []
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[73, 82, 66, 72, 81, 65, 80, 64, 73, 73, 73, 73, 67, 88, 74, 83, 89, 75, 90, 91, 67, 67, 67, 67], rfl⟩
def s6Sample : (Nat × Nat) := (0x950a1c2a746cd195229d2, 6)
def s6Witnesses := unpackWitnesses s6StockWords [8515, 24771, 41290, 58456]
def s6Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0xf 2 1 4 1 1 1
def s6Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s6Tags := dagTraceTags s6Mask 6 (dagTagBases s6StockWords 0x342c4c 0x366edd 6) 8 s6Data
def s6States := dagTrace s6Mask s6StockWords 8 s6Data
def s6MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s6Moves := dagMoves s6MoveCert
theorem s6Autos : DagMovesOK s6Mask s6Goal 128 s6Moves := dagMovesOfCheck (by decide +kernel)
def s6Check := dagCheckNode s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) 1 s6States s6Moves s6Links s6Sample s6Tags
def s6RootAt (token : Nat) : Bool :=
  let s := rootState s6StockWords 8 token
  !dagAllowedRoot s6Witnesses s.2.1 || dagLocal s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s ||
  dagRef 1 s6States s6Moves s6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootBlock0 : treeBlock 0 16 s6RootAt = true := by decide +kernel
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s6Witnesses (dagRef 1 s6States s6Moves s6Links 0) s6StockWords 8 = true := s6RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block0 : treeBlock 0 1 s6Check = true := by decide +kernel
theorem s6Blocks : treeBlock 0 1 s6Check = true := s6Block0
theorem s6Known : Known s6Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6StockEven : CapLower s6Mask s6StockWords s6Goal 8 := by
  apply dagCapLower _ _ _ _ s6Autos _ _ _ s6Known _ s6Roots s6Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6StockWords; decide +kernel
  · decide +kernel
  · simp only [s6Cuts, List.not_mem_nil]
    intro b h
    exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : CapLower s6Mask s6StockWords s6Goal 9 := antiCapEvenToOdd (fuel := 4) (p := 65) (n := 67) (by decide +kernel) (by decide +kernel) (by decide +kernel) s6StockEven
def s7Mask : Nat := 0xf0f00000f0f0000000000000000
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 3, 5]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 9, s7Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : CapLower s7Mask s7StockWords s7Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 16]) s6Stock (by decide +kernel)
def s8Mask : Nat := 0x330033003300330000000000000000
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 2, 4, 5]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 9, s8Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : CapLower s8Mask s8StockWords s8Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 6, 4, 3]) s6Stock (by decide +kernel)
def s9Mask : Nat := 0xf0f0000000000000f0f0000
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 3, 6]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 9, s9Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : CapLower s9Mask s9StockWords s9Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [16, 17, 19, 20]) s6Stock (by decide +kernel)
def s10Mask : Nat := 0x330033000000000033003300
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 2, 4, 6]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 9, s10Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : CapLower s10Mask s10StockWords s10Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 14, 13, 17, 19, 20]) s6Stock (by decide +kernel)
def s11Mask : Nat := 0x3030000030300000303000003030000
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 3, 5, 6]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 9, s11Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : CapLower s11Mask s11StockWords s11Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 9, 17]) s6Stock (by decide +kernel)
def s12Mask : Nat := 0x3000300030003000300030003000300
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 4, 5, 6]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 9, s12Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : CapLower s12Mask s12StockWords s12Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 9, 15, 13]) s6Stock (by decide +kernel)
def s13Mask : Nat := 0xff00000000000000ff
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 2, 6]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 11, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [8515, 24771, 41157, 49603]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : CapLower s13Mask s13StockWords s13Goal 11 := by
  apply essentialLift (witnesses := s13Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s14Mask : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [1, 3, 4, 5, 6]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 15, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [1163, 16779, 33171, 49313, 65987]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : CapLower s14Mask s14StockWords s14Goal 15 := by
  apply essentialLift (witnesses := s14Witnesses) (cut := s4Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s4StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s4Stock
  · decide +kernel
def s15Mask : Nat := 0x22222222222222222222222222222222
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [2, 3, 4, 5, 6]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 15, s15Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : CapLower s15Mask s15StockWords s15Goal 15 := dagShiftLower (width := 128) (moveSchedule moveStages [6]) s14Stock (by decide +kernel)
def s16Mask : Nat := 0xffff000000000000ffff0000
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 1, 2, 3, 6]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 11, s16Goal)
def s16Witnesses := unpackWitnesses s16StockWords [2323, 18579, 34836, 51482, 68696]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : CapLower s16Mask s16StockWords s16Goal 11 := by
  apply essentialLift (witnesses := s16Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s9Stock
  · decide +kernel
def s17Mask : Nat := 0xff00ff0000000000ff00ff00
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 1, 2, 4, 6]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 11, s17Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : CapLower s17Mask s17StockWords s17Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 13]) s16Stock (by decide +kernel)
def s18Mask : Nat := 0x33330000333300003333000033330000
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 2, 3, 5, 6]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 11, s18Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : CapLower s18Mask s18StockWords s18Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 9, 18, 19]) s16Stock (by decide +kernel)
def s19Mask : Nat := 0xf000f000f000f000f000f000f000f00
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 1, 4, 5, 6]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 11, s19Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : CapLower s19Mask s19StockWords s19Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 8, 14, 7, 18, 19]) s16Stock (by decide +kernel)
def s20Mask : Nat := 0xffffffff0000000000000000
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 1, 2, 3, 4]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 13, s20Goal)
def s20Witnesses := unpackWitnesses s20StockWords [8515, 24771, 41157, 57674, 74324]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : CapLower s20Mask s20StockWords s20Goal 13 := by
  apply essentialLift (witnesses := s20Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s21Mask : Nat := 0xffff0000ffff0000000000000000
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 1, 2, 3, 5]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 13, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords [8515, 24771, 41157, 57674, 73953]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : CapLower s21Mask s21StockWords s21Goal 13 := by
  apply essentialLift (witnesses := s21Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s22Mask : Nat := 0xff00ff00ff00ff0000000000000000
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 1, 2, 4, 5]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 13, s22Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : CapLower s22Mask s22StockWords s22Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 13]) s21Stock (by decide +kernel)
def s23Mask : Nat := 0xaaaaaaaa00000000aaaaaaaa
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [1, 2, 3, 4, 6]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 15, s23Goal)
def s23Witnesses := unpackWitnesses s23StockWords [1163, 17549, 33163, 49555, 65987]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : CapLower s23Mask s23StockWords s23Goal 15 := by
  apply essentialLift (witnesses := s23Witnesses) (cut := s4Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s4StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s4Stock
  · decide +kernel
def s24Mask : Nat := 0xf0f00000f0f00000f0f00000f0f0000
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 1, 3, 5, 6]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 11, s24Goal)
def s24Witnesses := unpackWitnesses s24StockWords [2323, 18579, 35098, 51377, 68696]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : CapLower s24Mask s24StockWords s24Goal 11 := by
  apply essentialLift (witnesses := s24Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s9Stock
  · decide +kernel
def s25Mask : Nat := 0x33003300330033003300330033003300
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [0, 2, 4, 5, 6]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 11, s25Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : CapLower s25Mask s25StockWords s25Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 13]) s24Stock (by decide +kernel)
def s26Mask : Nat := 0xf0f0f0f0f0f0f0f0000000000000000
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 1, 3, 4, 5]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 11, s26Goal)
def s26Witnesses := unpackWitnesses s26StockWords [8515, 24771, 41290, 58456, 73953]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : CapLower s26Mask s26StockWords s26Goal 11 := by
  apply essentialLift (witnesses := s26Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s6Stock
  · decide +kernel
def s27Mask : Nat := 0xffffffff
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 2, 3, 4]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 15, s27Goal)
def s27Cuts : List (Nat × List Nat × Nat × Nat) := []
def s27Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[12, 18, 7, 25, 6, 24, 3, 5, 9, 17, 2, 4, 13, 19, 11, 21, 14, 22, 26, 28, 10, 20, 15, 23], rfl⟩
def s27Sample : (Nat × Nat) := (0x2810b062a1c6871430d191a14b123448689264470c264868c260ce0c1e1ca10, 18)
def s27Witnesses := unpackWitnesses s27StockWords [1549, 17418, 33933, 49418, 65939]
def s27Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x198330660cc198330660cc198330660cc198330660c8378ec1d61ac131650c81900f941f001 0x190c2c20060e82e08369f0b4e05424280813ce094d845a01c6a0d02083603c28dd9c4e9b1734038d41a0466ce72e7122778f39c69b62cd8a9b752d9ac6ad5b4e99a14ad00c3dc59e628eb12738837c39b618d50a6a640df1867102b8613a407d183610130607820240810001f 11 5 10 5 2 5
def s27Data : (Nat → Nat × Nat) := fun i => decodeNode 4 14 0xc2ce8a042a7090924108ce1a6c66819b050a10d420208f713cc4eb139c4df136c4d51350413103c409102041f0 i
def s27Tags := dagTraceTags s27Mask 18 (dagTagBases s27StockWords 0x16a10c553e856718a8d98a 0x396ad1ed5bcd574dba8c9ba 18) 14 s27Data
def s27States := dagTrace s27Mask s27StockWords 14 s27Data
def s27Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 4, 3, 5, 6] 0 i.val)
def s27Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 4, 3, 5, 6] 0 i.val)
def s27Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 4, 1, 2, 5, 6] 0 i.val)
def s27Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 4, 1, 2, 5, 6] 0 i.val)
def s27Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 4, 3, 2, 1, 5, 6] 0 i.val)
def s27Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 4, 3, 2, 1, 5, 6] 0 i.val)
def s27MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [6, 13]), s27Move0Map, s27Move0Inverse), ((moveSchedule moveStages [7, 11]), s27Move1Map, s27Move1Inverse), ((moveSchedule moveStages [8, 10]), s27Move2Map, s27Move2Inverse)]
def s27Moves := dagMoves s27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Autos : DagMovesOK s27Mask s27Goal 128 s27Moves := dagMovesOfCheck (by decide +kernel)
def s27Check := dagCheckNode s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) 26 s27States s27Moves s27Links s27Sample s27Tags
def s27RootAt (token : Nat) : Bool :=
  let s := rootState s27StockWords 14 token
  !dagAllowedRoot s27Witnesses s.2.1 || dagLocal s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) s ||
  dagRef 26 s27States s27Moves s27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootBlock0 : treeBlock 0 32 s27RootAt = true := by decide +kernel
theorem s27Roots : dagCheckRoots s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) s27Witnesses (dagRef 26 s27States s27Moves s27Links 0) s27StockWords 14 = true := s27RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block0 : treeBlock 0 16 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block16 : treeBlock 16 10 s27Check = true := by decide +kernel
theorem s27Blocks : treeBlock 0 26 s27Check = true := (@treeBlock_merge 0 16 10 s27Check s27Block0 s27Block16)
theorem s27Known : Known s27Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27StockEven : CapLower s27Mask s27StockWords s27Goal 14 := by
  apply dagCapLower _ _ _ _ s27Autos _ _ _ s27Known _ s27Roots s27Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s27StockWords; decide +kernel
  · decide +kernel
  · simp only [s27Cuts, List.not_mem_nil]
    intro b h
    exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : CapLower s27Mask s27StockWords s27Goal 15 := antiCapEvenToOdd (fuel := 7) (p := 2) (n := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel) s27StockEven
def s28Mask : Nat := 0xffff0000ffff
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [0, 1, 2, 3, 5]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 15, s28Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : CapLower s28Mask s28StockWords s28Goal 15 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 1, 13, 14]) s27Stock (by decide +kernel)
def s29Mask : Nat := 0xff00ff00ff00ff
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 1, 2, 4, 5]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 15, s29Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : CapLower s29Mask s29StockWords s29Goal 15 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 14]) s27Stock (by decide +kernel)
def s30Mask : Nat := 0xf0f0f0f0f0f0f0f
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 1, 3, 4, 5]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 15, s30Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : CapLower s30Mask s30StockWords s30Goal 15 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 3, 12, 10]) s27Stock (by decide +kernel)
def s31Mask : Nat := 0x3333333333333333
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 2, 3, 4, 5]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 15, s31Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : CapLower s31Mask s31StockWords s31Goal 15 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 4, 11, 2]) s27Stock (by decide +kernel)
def s32Mask : Nat := 0x5555555555555555
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [1, 2, 3, 4, 5]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 15, s32Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : CapLower s32Mask s32StockWords s32Goal 15 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 11]) s27Stock (by decide +kernel)
def s33Mask : Nat := 0x555555550000000055555555
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [1, 2, 3, 4, 6]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 15, s33Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : CapLower s33Mask s33StockWords s33Goal 15 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 11, 5]) s27Stock (by decide +kernel)
def s34Mask : Nat := 0xf0f00000f0f00000f0f00000f0f
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 1, 3, 5, 6]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 11, s34Goal)
def s34Witnesses := unpackWitnesses s34StockWords [4129, 17418, 33034, 49313, 65987]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : CapLower s34Mask s34StockWords s34Goal 11 := by
  apply essentialLift (witnesses := s34Witnesses) (cut := s7Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s7StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s7Stock
  · decide +kernel
def s35Mask : Nat := 0x330033003300330033003300330033
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 2, 4, 5, 6]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 11, s35Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : CapLower s35Mask s35StockWords s35Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 13]) s34Stock (by decide +kernel)
def s36Mask : Nat := 0xffff000000000000ffff
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 1, 2, 3, 6]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 13, s36Goal)
def s36Witnesses := unpackWitnesses s36StockWords [1549, 17418, 33933, 49418, 65987]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : CapLower s36Mask s36StockWords s36Goal 13 := by
  apply essentialLift (witnesses := s36Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s37Mask : Nat := 0xff00ff0000000000ff00ff
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [0, 1, 2, 4, 6]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 13, s37Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : CapLower s37Mask s37StockWords s37Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 13]) s36Stock (by decide +kernel)
def s38Mask : Nat := 0xff000000ff000000ff000000ff
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [0, 1, 2, 5, 6]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 13, s38Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : CapLower s38Mask s38StockWords s38Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 13, 14]) s36Stock (by decide +kernel)
def s39Mask : Nat := 0xf0f0f0f000000000f0f0f0f
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 1, 3, 4, 6]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 15, s39Goal)
def s39Witnesses := unpackWitnesses s39StockWords [2323, 17418, 33034, 49555, 65987]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : CapLower s39Mask s39StockWords s39Goal 15 := by
  apply essentialLift (witnesses := s39Witnesses) (cut := s4Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s4StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s4Stock
  · decide +kernel
def s40Mask : Nat := 0x333333330000000033333333
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 2, 3, 4, 6]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 15, s40Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : CapLower s40Mask s40StockWords s40Goal 15 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 13]) s39Stock (by decide +kernel)
def s41Mask : Nat := 0x3030303030303030303030303030303
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 3, 4, 5, 6]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 11, s41Goal)
def s41Witnesses := unpackWitnesses s41StockWords [4129, 22584, 37944, 49313, 68696]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : CapLower s41Mask s41StockWords s41Goal 11 := by
  apply essentialLift (witnesses := s41Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s11Stock
  · decide +kernel
def s42Mask : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [1, 2, 3, 4, 5, 6]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 17, s42Goal)
def s42Witnesses := unpackWitnesses s42StockWords [1163, 17549, 33163, 49555, 65697, 82371]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : CapLower s42Mask s42StockWords s42Goal 17 := by
  apply essentialLift (witnesses := s42Witnesses) (cut := s4Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s4StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s4Stock
  · decide +kernel
def s43Mask : Nat := 0xffff0000ffff0000ffff0000ffff0000
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [0, 1, 2, 3, 5, 6]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 13, s43Goal)
def s43Witnesses := unpackWitnesses s43StockWords [2323, 18579, 34836, 51482, 67761, 85080]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : CapLower s43Mask s43StockWords s43Goal 13 := by
  apply essentialLift (witnesses := s43Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s9Stock
  · decide +kernel
def s44Mask : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [0, 1, 2, 4, 5, 6]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 13, s44Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : CapLower s44Mask s44StockWords s44Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 13]) s43Stock (by decide +kernel)
def s45Mask : Nat := 0xffffffffffffffff0000000000000000
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [0, 1, 2, 3, 4, 5]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 15, s45Goal)
def s45Witnesses := unpackWitnesses s45StockWords [8515, 24771, 41157, 57674, 74324, 90337]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : CapLower s45Mask s45StockWords s45Goal 15 := by
  apply essentialLift (witnesses := s45Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s46Mask : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [0, 1, 3, 4, 5, 6]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 19, s46Goal)
def s46Cuts : List (Nat × List Nat × Nat × Nat) := [s14Fact, s39Fact, s30Fact, s41Fact, s24Fact, s19Fact, s12Fact, s34Fact, s11Fact, s26Fact, s7Fact]
def s46Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[3, 25, 73, 104, 40, 81, 24, 50, 114, 9, 82, 98, 89, 56, 41, 83, 106, 11, 105, 88, 19, 67, 115, 122], rfl⟩
def s46Sample : (Nat × Nat) := (0x360e1c23664991d5cb8d1266552870a356216650a0b325c30a747568b345c18160cd18f1a1183260fd728706c18d3a0992d326183, 30)
def s46Witnesses := unpackWitnesses s46StockWords [2323, 17418, 33034, 49555, 65697, 82371]
def s46Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xc0300c0300c0300c0300c02f1bc2f0b86e0b82d1b42d0b42b2ac2a1a8291a0644902137c9a55cd524c903400d307001 0x4136246811e708b41439c209b104d8726c3d369b9b0a3563da03b361f37471a87b383b391c9b4dcd85dab1ad01a0accb6261b02ed016430aa0053382738124308a0040f41f360e69c6b40326d17360a6ac4b4e21a10ed0063ac29ce10df066d8235409a8003f 10 4 10 6 1 4
def s46Data : (Nat → Nat × Nat) := fun i => decodeNode 5 15 0x3419ce2da0cb3894d8e37559c26724cda89b1015a1b13b607680e861900367059c0a86110021e849b04d389a014da19b02d585a70b42168027584e709be136c26a84d4087e0 i
def s46Tags := dagTraceTags s46Mask 30 (dagTagBases s46StockWords 0x4c4b89a827542483e26d1508ea561ac8402716d8aa9a3 0x4c4b89ec375534ab68edb52a7b7e5afb633797d8ea9af 30) 18 s46Data
def s46States := dagTrace s46Mask s46StockWords 18 s46Data
def s46MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s46Moves := dagMoves s46MoveCert
theorem s46Autos : DagMovesOK s46Mask s46Goal 128 s46Moves := dagMovesOfCheck (by decide +kernel)
def s46Check := dagCheckNode s46Mask s46Goal s46Chart (dagKnownCloses s46Goal s46Cuts) 37 s46States s46Moves s46Links s46Sample s46Tags
def s46RootAt (token : Nat) : Bool :=
  let s := rootState s46StockWords 18 token
  !dagAllowedRoot s46Witnesses s.2.1 || dagLocal s46Mask s46Goal s46Chart (dagKnownCloses s46Goal s46Cuts) s ||
  dagRef 37 s46States s46Moves s46Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46RootBlock0 : treeBlock 0 32 s46RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46RootBlock32 : treeBlock 32 32 s46RootAt = true := by decide +kernel
theorem s46Roots : dagCheckRoots s46Mask s46Goal s46Chart (dagKnownCloses s46Goal s46Cuts) s46Witnesses (dagRef 37 s46States s46Moves s46Links 0) s46StockWords 18 = true := (@treeBlock_merge 0 32 32 s46RootAt s46RootBlock0 s46RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block0 : treeBlock 0 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block16 : treeBlock 16 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block32 : treeBlock 32 5 s46Check = true := by decide +kernel
theorem s46Blocks : treeBlock 0 37 s46Check = true := (@treeBlock_merge 0 16 21 s46Check s46Block0 (@treeBlock_merge 16 16 5 s46Check s46Block16 s46Block32))
theorem s46Known : Known s46Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s26Stock) s11Stock) s34Stock) s12Stock) s19Stock) s24Stock) s41Stock) s30Stock) s39Stock) s14Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46StockEven : CapLower s46Mask s46StockWords s46Goal 18 := by
  apply dagCapLower _ _ _ _ s46Autos _ _ _ s46Known _ s46Roots s46Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s46StockWords; decide +kernel
  · decide +kernel
  · simp only [s46Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : CapLower s46Mask s46StockWords s46Goal 19 := antiCapEvenToOdd (fuel := 9) (p := 1) (n := 33) (by decide +kernel) (by decide +kernel) (by decide +kernel) s46StockEven
def s47Mask : Nat := 0x33333333333333333333333333333333
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [0, 2, 3, 4, 5, 6]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 19, s47Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : CapLower s47Mask s47StockWords s47Goal 19 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 13]) s46Stock (by decide +kernel)
def s48Mask : Nat := 0x55555555555555555555555555555555
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [1, 2, 3, 4, 5, 6]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48StockWords, 17, s48Goal)
def s48Witnesses := unpackWitnesses s48StockWords [1034, 18452, 33034, 49684, 66342, 82758]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : CapLower s48Mask s48StockWords s48Goal 17 := by
  apply essentialLift (witnesses := s48Witnesses) (cut := s32Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s32StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s32Stock
  · decide +kernel
def s49Mask : Nat := 0xffffffffffffffff
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [0, 1, 2, 3, 4, 5]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 19, s49Goal)
def s49Cuts : List (Nat × List Nat × Nat × Nat) := [s32Fact, s31Fact, s30Fact, s29Fact, s28Fact, s27Fact]
def s49Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 25, 44, 50, 3, 5, 6, 9, 12, 17, 18, 24, 13, 19, 11, 14, 21, 22, 26, 28, 15, 23, 27, 29], rfl⟩
def s49Sample : (Nat × Nat) := (0x78770c0b871a249924c91c994c19c281c19b3236656ac, 13)
def s49Witnesses := unpackWitnesses s49StockWords [1549, 17418, 33933, 49418, 65939, 82081]
def s49Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x3f 2 1 6 1 1 1
def s49Data : (Nat → Nat × Nat) := fun i => decodeNode 1 7 0x7e i
def s49Tags := dagTraceTags s49Mask 13 (dagTagBases s49StockWords 0x112a946129d2a6a59642 0x11ead56d2ddab6b5d743 13) 18 s49Data
def s49States := dagTrace s49Mask s49StockWords 18 s49Data
def s49MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s49Moves := dagMoves s49MoveCert
theorem s49Autos : DagMovesOK s49Mask s49Goal 128 s49Moves := dagMovesOfCheck (by decide +kernel)
def s49Check := dagCheckNode s49Mask s49Goal s49Chart (dagKnownCloses s49Goal s49Cuts) 1 s49States s49Moves s49Links s49Sample s49Tags
def s49RootAt (token : Nat) : Bool :=
  let s := rootState s49StockWords 18 token
  !dagAllowedRoot s49Witnesses s.2.1 || dagLocal s49Mask s49Goal s49Chart (dagKnownCloses s49Goal s49Cuts) s ||
  dagRef 1 s49States s49Moves s49Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RootBlock0 : treeBlock 0 32 s49RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RootBlock32 : treeBlock 32 32 s49RootAt = true := by decide +kernel
theorem s49Roots : dagCheckRoots s49Mask s49Goal s49Chart (dagKnownCloses s49Goal s49Cuts) s49Witnesses (dagRef 1 s49States s49Moves s49Links 0) s49StockWords 18 = true := (@treeBlock_merge 0 32 32 s49RootAt s49RootBlock0 s49RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block0 : treeBlock 0 1 s49Check = true := by decide +kernel
theorem s49Blocks : treeBlock 0 1 s49Check = true := s49Block0
theorem s49Known : Known s49Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s27Stock) s28Stock) s29Stock) s30Stock) s31Stock) s32Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49StockEven : CapLower s49Mask s49StockWords s49Goal 18 := by
  apply dagCapLower _ _ _ _ s49Autos _ _ _ s49Known _ s49Roots s49Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s49StockWords; decide +kernel
  · decide +kernel
  · simp only [s49Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : CapLower s49Mask s49StockWords s49Goal 19 := antiCapEvenToOdd (fuel := 9) (p := 1) (n := 33) (by decide +kernel) (by decide +kernel) (by decide +kernel) s49StockEven
def s50Mask : Nat := 0xffffffff00000000ffffffff
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [0, 1, 2, 3, 4, 6]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 21, s50Goal)
def s50Cuts : List (Nat × List Nat × Nat × Nat) := [s40Fact, s39Fact, s33Fact, s27Fact, s23Fact, s37Fact, s20Fact, s36Fact, s5Fact, s13Fact, s1Fact, s17Fact, s4Fact, s2Fact, s0Fact, s16Fact, s9Fact, s10Fact]
def s50Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 76, 82, 25, 73, 81, 6, 12, 18, 24, 3, 5, 89, 13, 19, 77, 83, 14, 22, 26, 28, 88, 67, 69], rfl⟩
def s50Sample : (Nat × Nat) := (0xa9321878a1ca87b140e183664e4c9b24d12a940987b06068c354acc9950868928621c226449992c185121c1a183383051897249838b123449530b12160ea448a162c1b344d18b120685a744e99b54870c8d08b878c1ac99264a6cc, 52)
def s50Witnesses := unpackWitnesses s50StockWords [1549, 17418, 33933, 49418, 65939, 82371]
def s50Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x222088822208882220888222088822208882201880220088022008802200880220088021e187061c087021c0860a1808602180860216185821418502140840a0e183060c083020a182820818186060818206081820608182022808202080820207f89fe07f81f647b91e647791da27681da07681d247389c83708dc206e91b816d85a686905a40678d9e064998c3618d8225e917815b95626532d42550053c24d113214c052c24a8522448811a44589049400900040010004000fc23a28de533a0c262d98a6829048eb1fa05550eb428900cc001 0x3b0dc75048e8093dcda3982477398ec9f3d5a43aa8874678e6a33c99c3933871671e5011c99c3940471670e0ce19cdae71a0661bd9ece1953ba6a6c3f34198ce1913ba626c3e340df3438546e3a6c5b354df341b99c37404e05038c9b168d536b48571b8d90118540e5a6c6b808c0a072136364d06b809949b1a81564a6c69691cb341960270b4e61684bace36d412d9ce561e4d0a519d3a731b4661e8cb3419202703425c670b4709547971c14636a8a80918a042fa7053048c334182022fb405e531b27014818288f05d9a1b9011719c6c27658384b734169362c9b158340ae3a9400d2b4d0d5808aace1514769a82d24fca69d9493928a6cd036ca04093e0226b384b5068e9dd1536621a049503829b13e0226338464ef809b110d0219a04e35284681053626c044c670909dd013625cd04a80892ce1213623cd0468088b01311a1e0b39c067088a0d0d3ba1273414da809b2fe021fb383f8087cce2f2021e338b3507749de7d361d1c33336e5a6ac7cd0090d4b83533c680b06f8d8d41101162706d8d4cd1a0312026c3d4ac6f8d0d4100117a6a664d01e8e92a1be323503c045ba759d4d85e6d4a4d58c1a00e1a879010ed9c592779c4d86a6dca0d58b9a00d1a92c680ea681cc043869c6ece0c5409b275354d94a704d0d5ca1a0211bc67340ca0218b42306705e9b0b8e1929b5953405b342b207d4c05a880858d3cada19533f2967250ce09d47d3283a5505489fc993b92a76244e6469b48936509b621204400987e020f3431d67238ce06d418d277194e6309b45d360b1c31536e286ac4cd009404916871cce6359c08a83104ee1e9cc393686a6c0c80916d0e219cc3b380b506149dc25398426d074d90c70e10dbc29ab823400c40c147b820eb031be0435004040003f 14 5 11 7 1 5
def s50Data : (Nat → Nat × Nat) := fun i => decodeNode 7 18 0x399693e58511559e545194e0241671059c3e9a0ea0236690d66831808c41531690bd4a2d4e8ac7a2b9a0a602296a8a204279a09a0226680954c259a08d9c239a089362236288d0221d48a68216708547214ec8539214d884812180874d49a808619c189a05a02166705936169a05602158085141944ee5139944da513614808399c0e1d22a020867022680680819a706670193a864d818d5869a0160205684159c054d814e1859a011a784686119f84672119c0451e113b844ec1139844da1136042041013048080da1836720d9c035060d3b834e60d36834d80ce18336e0cd5833400e0202506093b824e60936824d80a0201506053b814e60536814d80481811ee0475811be046a01010041f80 i
def s50Tags := dagTraceTags s50Mask 52 (dagTagBases s50StockWords 0x89a3900b96aa10e6a2d1043386878d643881945f11402a398459705293c4600ba72914c4c2e714 0xe8a9904b9eaad9f7b2e2453b960fcfc1b8a3dc5b5a462a35c57942529fdde12fa72955c4e2e717 52) 20 s50Data
def s50States := dagTrace s50Mask s50StockWords 20 s50Data
def s50Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 4, 3, 5, 6] 0 i.val)
def s50Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 4, 3, 5, 6] 0 i.val)
def s50MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [6, 13]), s50Move0Map, s50Move0Inverse)]
def s50Moves := dagMoves s50MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Autos : DagMovesOK s50Mask s50Goal 128 s50Moves := dagMovesOfCheck (by decide +kernel)
def s50Check := dagCheckNode s50Mask s50Goal s50Chart (dagKnownCloses s50Goal s50Cuts) 120 s50States s50Moves s50Links s50Sample s50Tags
def s50RootAt (token : Nat) : Bool :=
  let s := rootState s50StockWords 20 token
  !dagAllowedRoot s50Witnesses s.2.1 || dagLocal s50Mask s50Goal s50Chart (dagKnownCloses s50Goal s50Cuts) s ||
  dagRef 120 s50States s50Moves s50Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50RootBlock0 : treeBlock 0 32 s50RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50RootBlock32 : treeBlock 32 32 s50RootAt = true := by decide +kernel
theorem s50Roots : dagCheckRoots s50Mask s50Goal s50Chart (dagKnownCloses s50Goal s50Cuts) s50Witnesses (dagRef 120 s50States s50Moves s50Links 0) s50StockWords 20 = true := (@treeBlock_merge 0 32 32 s50RootAt s50RootBlock0 s50RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Block0 : treeBlock 0 16 s50Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Block16 : treeBlock 16 16 s50Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Block32 : treeBlock 32 16 s50Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Block48 : treeBlock 48 16 s50Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Block64 : treeBlock 64 16 s50Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Block80 : treeBlock 80 16 s50Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Block96 : treeBlock 96 16 s50Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Block112 : treeBlock 112 8 s50Check = true := by decide +kernel
theorem s50Blocks : treeBlock 0 120 s50Check = true := (@treeBlock_merge 0 64 56 s50Check (@treeBlock_merge 0 32 32 s50Check (@treeBlock_merge 0 16 16 s50Check s50Block0 s50Block16) (@treeBlock_merge 32 16 16 s50Check s50Block32 s50Block48)) (@treeBlock_merge 64 32 24 s50Check (@treeBlock_merge 64 16 16 s50Check s50Block64 s50Block80) (@treeBlock_merge 96 16 8 s50Check s50Block96 s50Block112)))
theorem s50Known : Known s50Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock) s9Stock) s16Stock) s0Stock) s2Stock) s4Stock) s17Stock) s1Stock) s13Stock) s5Stock) s36Stock) s20Stock) s37Stock) s23Stock) s27Stock) s33Stock) s39Stock) s40Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50StockEven : CapLower s50Mask s50StockWords s50Goal 20 := by
  apply dagCapLower _ _ _ _ s50Autos _ _ _ s50Known _ s50Roots s50Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s50StockWords; decide +kernel
  · decide +kernel
  · simp only [s50Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : CapLower s50Mask s50StockWords s50Goal 21 := antiCapEvenToOdd (fuel := 10) (p := 2) (n := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel) s50StockEven
def s51Mask : Nat := 0xffff0000ffff0000ffff0000ffff
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [0, 1, 2, 3, 5, 6]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51StockWords, 17, s51Goal)
def s51Witnesses := unpackWitnesses s51StockWords [1549, 17418, 33933, 49418, 65697, 82371]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : CapLower s51Mask s51StockWords s51Goal 17 := by
  apply essentialLift (witnesses := s51Witnesses) (cut := s28Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s28StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s28Stock
  · decide +kernel
def s52Mask : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [0, 1, 2, 4, 5, 6]
def s52Fact : (Nat × List Nat × Nat × Nat) := (s52Mask, s52StockWords, 17, s52Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : CapLower s52Mask s52StockWords s52Goal 17 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 13]) s51Stock (by decide +kernel)
def s53Mask : Nat := 0xffffffffffffffffffffffffffffffff
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s53Cuts : List (Nat × List Nat × Nat × Nat) := [s50Fact, s47Fact, s46Fact, s49Fact, s52Fact, s42Fact, s51Fact, s48Fact, s15Fact, s29Fact, s45Fact, s28Fact, s32Fact, s43Fact, s44Fact, s14Fact, s38Fact, s12Fact, s24Fact, s11Fact, s3Fact, s22Fact, s25Fact, s41Fact, s21Fact, s35Fact, s18Fact, s30Fact, s31Fact, s19Fact, s8Fact, s34Fact]
def s53Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 25, 73, 81, 3, 5, 6, 24, 44, 50, 108, 114, 89, 13, 19, 88, 38, 56, 67, 69, 11, 21, 71, 15], rfl⟩
def s53Sample : (Nat × Nat) := (0x2187161d8912a161c11626307468a2c134626cc1c1de6c281b8f04c1b57226462874c8b2e4ddb3a7270a1c3072674e834666c9cdb1d32e992c1838631e2860e5c91a163422c1b5628d12cd18a14a104a150a0160cd99b3270c1260fc705cb230670629d1dbb070678b0689264bb72b265183, 65)
def s53Witnesses := unpackWitnesses s53StockWords [1549, 17418, 33933, 49418, 65939, 82081, 98755]
def s53Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xf240f240f240f240f240f221f201f1e1f1e0f1e0f1e0f1e0f1e0f1e0f1c1f1a1f181f180f161f0e4f0e0f0e0f0e0f0e0f0c1f0c0f0c0f0c0f0c0f0a1f081f080f080f080f080f080f080f080f080f080f080f080f080f080f080f080f061f022f020f020efe2efa2ef62ef41ef02ee65ee41ee40ee40ee40ee40ee40ee40ee40ee40ee40ee40ee40ee40ee40ee40ee40ee40ee21ee01eda3ed81ed80ed80ed80ed61ed60ed22ed01ed00ece1ecc1ecc0ecc0ecc0ecc0ecc0ecc0eca1eca0eca0eca0eca0ec81ec23ec20ec20ebe2ebe0eaaaeaa0ea81ea23ea01e9e1e9e0e9c1e9c0e9c0e982e980e961e960e960e960e960e960e960e960e960e960e960e960e960e960e960e922e920e920e8e2e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8e0e8a2e843e840e840e840e840e840e840e840e840e840e840e840e840e840e840e840e840e840e840e840e821e820e820e7e2e7a2e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e7a0e781e780e780e780e761e760e760e741e721e720e720e720e720e720e720e720e701e700e6c2e6c0e682e642e621e620e620e620e620e620e620e620e620e5e2e5e0e5e0e5a2e581e580e580e580e580e580e580e580e580e580e580e580e580e580e580e580e580e580e542e540e540e540e540e502e4a3e4a0e3e6e307e2e1e2c1e225e185e142e102e100e100e027e020e020dfc3df63df22df20df20df20df01dee1de45de21de01dda3dd81dd61dd60dd22dd20dd01dc65dc60db87db04da84da80da61da03d9e1d9e0d9c1d9c0d982d980d961d8e4d8c1d78ad761d722d6a4d662d660d660d660d641d640d640d621d601d5e1d5c1d544d540d521d501d500d500d484d442d421d420d401d400d400d3a3d3a0d324d301d2c2d263d241d221d201d200d200d200d1e1d1a2d1a0d1a0d1a0d1a0d181d180d180d123d120d0e2d083d061cfc5cfa1cf62cec5ce63ce60ce60ce41ce40ce21ce20ce01cd46cd40cd40cc67cc22cbe2cbe0cb64cae4caa2ca81ca61ca22c9a4c9a0c9a0c8c7c882c804c7c2c7c0c706c684c623c5c3c5a1c581c523c501c446c440c3e3c3e0c364c1cdc1a1c124c0e2c0a2c043bfc4bfa1bf81bf61bf22bec3bea1be24bde2bd83bce5bca2bc62bc41bc21bc01bbe1bb64bb41bae3baa2baa0baa0baa0ba24ba20b985b980b980b8e5b8c1b882b880b823b7e2b7a2b762b760b6e4b6a2b662b641b602b546b540b540b540b540b540b540b502b4c2b4c0b463b460b422b401b400b3c2b3c0b3a1b3a0b3a0b3a0b3a0b324b320b320b320b2a4b262b260b1e4b1a2b124b120b0e2b0e0b0e0b0e0b0a2b043afe3afc1afa1af81af42af40af40af21af20af20af01af00aee1aec1aec0aea1ae24ae01adc2ada1ada0ada0ada0ada0ad81acc6ac44abc4abc0ab44aaa5a9e6a983a904a884a7c6a7a1a781a742a721a647a640a621a620a528a466a3c5a3a1a381a342a340a229a1c3a0a9a081a0619fe49f459f409f029e469e409e219e019d469d219d209c859c809c049c009bc29ba19ba09ac79aa19a4399e3998398c698c098c0988297a79724972096479529946693c5934492489186908890428fc48ec88e068d468c488b2989ea8907880887e187e087268720860984ca83e782aa816a802a7eea7ea27e627e037dc27c4c7c217be27b26793078287728764775a574897461730b71ab6fb06f436e866cce6b6b6a4969e368e8674d672166e26645654864a5646263496321626662416148608660425f865e0c5d655cc55c065b2759ac58895861576855cd552554c3534c5131512050474f674ea64d4b4c484b294ac34a0648ab47c7464c448e430c430042e142e042c1424442404221418540c640253f473e483da53ce63baa3a893a2339e2398338c6388237e537e0378336a736433640360235a3346a32ec30b230052ee92d6c2c2a29762713247522cd20ef1ef01bd91a8a18af163414cb11b90ef60bd909d0098208c607a9068905c60392003b0001 0x5e46a1789a85e0041792805e29d1780f45e49c1794045e26817801e5de021778dc5de6d1779a45dc461773385b635176b4c5c86a1763405c66a1759c05c4041708dc5dacf1701a85db3417626c5be3717582a5b40216f1a85d442174c145d534173b385b2351748485d0431744d05b00217383cdcc6d372a805c06d16b8085cd03572c045ac021723485c0a01724d0dc2d3b6f3385c69b1709ce5be6d16f1a05ba3517102a5aa021709b05c13416f9a45a80216f27c5ba9f1699a05b9011693385a26816e4045a0ce16e4d059ece3694045a4ce369a6c5b66d5689a05b61616d2805aa3716d2705a83716c83c5b01036b9b4dac6d16a0e85ae7616b1cc5aa9f16a1b45a5013683385a6161694045a0ce1694d059ece168858da1011683385a134167b38d029b1581aa4963534040455ed0d40338ca4a0d292774949b341a6c5866d53f1a0cae3ad280df498355248d4490351238d4cff0113eb3849a9d9669025983d967404d6ea074126c5847053e1a059b0135bb425990116128259303563c04ceace14ba7648c681659025943d965d9c4d6095228085956716333848802162b384863512100852c37164c045789d73926c52a6a9208d44800211f8d45936716433847c3511e808591031643384783511d8d458f34354b4dceece14a27647468163d9c58b06b3a3385269d91c9a05883f56303658ace339a6c5246a91c0d4d3ed0738b385229d91b9a046c6816240446a681618585841311a0085720f51980858212152c185810515e34c5186a1458dc5816735ec1ad750115fb3857aa695da805749b1450dc57c0d9190085126a15ea7c5103715e59c5769c1438dc4620215d34850c6a15c040572d215c288508371180d456b34154b4dcf4ce1179a045c6815b84c56d34152a8dcec9b1168d456d671160d44563511500856b3433db384526815ad9ccf2ce1141a05683d9138085690111300853ed073c33844a681120d454b06111808566121590314440215940854ad634aa8052a73158b38442021583385366811000843e35157cd0d530394d404528a390f1a05247034fc0c522a3157d9c5330110e9a055c3f75703d55d0110e1a055a1095604843602155b4855334152c0e549025514044343515503e553671534155430114fb384323515403e54e0f1534d043002152d9c42e0215259c546ce14f03d42c0215159c5430110a8d45401014fc044283514f408426023481b44240214ecd9539343479b44220234d4d05350134734251ca39081a0d304394c102d369d14d9b45356714cc0451aa09079a05316710700852f3414ab41528ce14726c5186d9068d452f67149b38d126d9060d45249b3440ea41602148b38d0c6d9050d45103a14b0e852b671438e8412021431b452967149c04524d6948b3851a9b1040d4520761479cc40e0214759c51a9b1429aa40c3514659cd130134435ad0cce345a7e5169f54527c5129b1441da50e6d1431a050a35102808508071404044eed0f37b384089b101a6c5061613fc0450410939a75cdc9b1011a04eca35392754e09b1009a0400350ff9a03fc68140b383fa35138b41cdace0fe26c3f6681404044f4d0d37b383f49b13726c3f26813c3414dace0fc26c501341363383ee9b13e8e74fe09cfb26c4fc1613ec044f8108fa8d43e8680f98d43e46813dcd04ecd353d3383e2680f80d44f76713cb383de6813c3383dc6813d59c4f30113c3383da6813bcd04ed0393ac044e4d38f61a04ef6713a4044e6d6938b383d6680f50d44ed670f48d44eb6713a4043d068139b383ce3513959c3cc35138c043ca68337c044e0d0d37b383c89b3373383c66813859c3c4680f09a0cdb010f026c4df3413734f4dace536338cd29ccefa6c4d2ce12f9b64d6101350104bc401328f44b43a1320f44b23a13101c4d2ce1309b64d3011343384bc6d5329a94c2681344044c66a5301a04ce079332884c437132c044c89b1319a04c440930c044c09b12fb384bc9d92e26c4b46d92fc044b69b12f4044ba9b12e4044b69b12c1aa4b50112ca6c4b035129b384a53412b8644a30112b0424aa7812a0f04a9011294d04a60c12959c49e3c5268d94a20c52806449f0112704249b01126064c5aa3720a75c029b1169cd482705009a0c806a7001a04803d5000d4c7e9d6ffa6c47e704ff9a0496ce1109b5bfa681100dec56a06ff26c4487051e1b53f668125404c5ed0f02338474a0d0f2773f49b30126c4706d4fc9a0c4ad06fe33846ea04fc26c495342fbb3843a9dcfba6cc06ce11aa813ec9b1248584900d92382abe6682f926cc686a6fa9a0be89b1234d045ad3520b41474ce30d28dbd89b1069aabd46812359c4870691f341472ce2f426c4186a9228364880a921b38480a651c26c468736f39a041637915b4146ece30a281bca9b1051aa480d912127c484d311eb404836712041a47f0111f33847a9c91e26c4626a6f31a04123791234c478d011d8484756711cc04470d691bb38c32a06f5a6c4106a91b03d46a0c51a358466a210bb4c464d2118a8040a37117cd045b03914c04434a06f8a6c4570311803c45f6711440444ace10ca81bda9b11703dbe06811533c45b67116404456ce11226c42e706f49a045503114d9c451012f7a6c44e1091302a44b011123424289d6f726c42ed3111b484450230f4d043d0130d34e434d0908338c1aa09069cec166d10ba8cc126d1049004429d3101b44403d10a340c14a010f83043d6710ec04c32d0907b384107090e03143702109a704356710cc04430d550bb4242ccf50ab384289b109b40424a9108a98c0e7010859cc1f01107b38c0c9d9031c2c1c1090703641b67106404416d69053384129d50426c40e6c5031a040a3a902404402d0cfd3383e2a0cf62773c89b1002993f29b0f81d93ea736f19a03fcd04fc3383dca06f026c4093410134f3f8ce4fbb383e8a3cf5a77bbe9b101833400d65013383d4764f99cd3ce6a4f19a04036710041a3ff010ff3383f69b0f49c13cc6a4f11a03fa6a4f09a03f9010fdb423ca9d4f026c3f5340fcb4f3f0ce4fbb383e4a3cf6a773be9b0fb0333e0d64fab4d3e8ce0f52993e6a34f926c3e3670f841a3df010f73383d2a04f6a6c3d9670f5c043d4d68f4b423d0ce0f3a9a3cca08f2a6c3c9342f1b4fbc0ce6efb383c6a3cf12773c29ccf026d3be9b2cba8db8e9d6a126c32e734e39c12f66aca11a09d43ac750df1ae352e31a9a82680e30f52823527481f1d204c6b008b8a9d6a026c38a704a01a09d03ac740df1b83546a8d41a8020ef3383ba6dcbc9b5a7c680bc0de1a6022caa81a7e9b0c51c13806d49e1a09ce3ac728df1b6354690d43b9012ceb43a8cce0dea832ec9dc9da6ca2a70e771b71c66ac689a0a869b0dd1b52ea6ac9d1a09d63ac710df1a0352c5b41a7ace0dca812e89dc9ca6ca24706731b71c26ac6d1a119e680ee4d0a70ce0b9a772709b2701b71c06ac6c9a119c680ec0dbbb006ea2b3836ca049ba6c9da6dc6f9ab1b0684669a03b6160ed0363b20a8ec404b34d0ea233836aa0c9b26ca267086e9aa3ae108eb0363aa0aa999a01980229926c196352d99a9a6a68065008a689b0648d43a9344e94d0396d3ccbb4d38ed04deb38364a3eb528d35c9de9426c2aa6a8640d418e022921a018c020ea668394d24de33834e424628d43a60d8e959c39b068e635b388d04e1339376ce0da29bb569de90a6c2a86a8878f3188350e885b3a00dce783639c0a8e6b3838ca64dd26c366736d51aba40680a98de186020cab41372ce2b0a81b509de8f26c2a46a8d30ff184350e640438cd92b49c13546a6939a02a2378608083979a0e4a7c3829b0d283d180020e54d0392d30e1b40360734e41a9a44680a80de3481245f80817c020e3d9c38d068e2c04388ce0e1a723809b0d49a9a3e680a78de3460cc5e808385340e0b4e314d30e0340ad0a34d4275a4c9b0a71aa178350df84a37c120ded9c379014ddc04374d68dcb3835ea0eb3a81b029de92a6c29a6a8d10ff176350dc03f36e0f4db03136a03cda404366d605d0083659a0d8a883609f4d7a6c3420f45c80835d9a2d5cd0b5509ad44042cad32d6b4a35ad24d6348356ce0d52a6352a00d426c2903705c00834f340d340434ad34d2349346d04d1338342a368ea6c28e6a8d003633e0a8cecd033303ccbc0e321010c4a8f30aa0cb5281a629b05b8d42d26d6969a016c020cc40d32b030c7c04b0ca34b4281a569b05a8d433c0f0ced9c323014c7404316ce0c22832cea04c0a77a549b0c00ff168350ce03f3360f4cd00f166022981a0164020cce68331010c9b3c2fe0c45880832f670cb40432ace0c526c2ca706919a03280fc58008327030c11c13246d6961a015e020c8cd015c350c859c31f014c740430ea0e97a6ca223fc568d431a108c602a158020c5c04314d08c32832c29d69726c156350550083139a2c3cd0b0d010b2b4c310d20c3b3830c9b05480830b9a0c24d0307020c134a2fc0c45400830334053808301340bfc0e2fca0694a6c2fa138be02aaed340bdc0f2ed012b7b4fad4d38b7b432d4d08ae3392b4ce2aaa822aa738530d4aeb012b4a82aa66d0a890214a020bde682caa32a79b429e400520082f49d4bca742b29b2bc1b42f03d051808ae9342b434e2c2d02a928029c738510d42ee0c0bb59c2eb06cba4052e7010b835badcd0eb3b422b0ce0a69c2a1a3fc508d42e40c4b8e68ae1010b8338ad8a08b62762b69b2a61b62984085000813e020b7e682dd340b6c082d8a98b5a8e2be9c0a510e13c020b559c2d306cb44052cf010b33552cad08b233f2c6cf4b13382c29b28603f2c00cc4e8082bed00af2a42baa62a59c0138020ae6682b6d984d8d42b5672ac4042b2cfcac338a929d8a49c2a163fc858f3134352ab8422ae0d8ab00f2ab670aa4042a6d68a93382a2a6ca827f29e9d4a726d29a9b0a61db2966c4a51ab292680a40ea28e0fc85027132020a3404284d0c9db38262a0c942772389b04c1a0282a649d26c2607649a9cd24e6ae8d9a012e3509fb41272ce09728124c9de8c26c12c680a34d0286d3c9eb39270ce09a28f24a9de8ba6c2106cc4a9a028a0cca201b282d64a1b38248764999cd25a6dc901a92366804a0d4285670a0c1a2810109fb382789b0919c123e6a48d1a01263509f1a9232680490d427b0109e342256a0c8f2752309b0489a02773409d34f272ce49c338264a3c9527722e9b2881b31206809b83326c06c9835926ad349a338248a6499a8d2649b0478d42636709841a25f0109733825aa6c91a812589fc95a6d2549b0948ff20e39c470d425167093c1b24d01492c04248d6891b42244cfc90b38240a688fa8223c9b2870ff23a3cc468d42393428db4fa30ce68bb38236a3c8d2772329cc8c26d22e9b2831b320c69c461a022b3408b03c22b670893382280f48980d2250108833821a9dc8426c2023d87c0ea223340861cd20e6807f84c20a1007b81e2210108728320c9b0821021ec3a887cd0218a348726c2146a87a04c2061007e02a21b3408634e216ce0851ce2120d8790341f40a07801c21101083a8320c9b0811021f23a87f9c120a6d4821a01e8404818f520435080c04200a0c7fa821fc9b47ea6c1f840c7d8eb1e43a47d0dd1f23507c4041eea0c7b26c1ea70c7a1c21e66ac791aa1e2680780ea1dd3407540f1c701074b651c4ce073c0d1c3010778241dd67075c1b1cd014704041da0fc760251d309475c041d59a074ce61d134073c041cace0734d01cb038720241c76707141b1c3014704041be0fc6f0251ba0346e4d09b70106db389b53406dc0e1b50146cc041b00fe68c041aed0c68b3896ea0e642779309b0641c316e6dc531ab1306806b3599a0ce2631d99987365b1b79866a64b9a01644646510d1823dc528df1283506bd9c1ad0686ac049a4ce06926c9a870e581c19586de5f1ab97a6a6499a01a840c5810117c3dc5e8f51583ac520df126352699a9924680698e914637c490d499f0106934296aa0e6127592c9b05e1c31566d4511ab12268068cd01a0d3c67b3919cce265a8f9689de4aa6c19273c5d9b71426ac481a019a0cc63359198d3465b38164a646528d1929b04f9d99546de5d1ab91e6806459c18f06c6341a18b01462404186d6861338182a6c60283160a045fa7f17c9dc5ea751789b45da6c17476c5c9c393a706539b71706ae469a01323785bd9c16d06c5ac0516901059b5b164d6858b43160d0857b3f15cce456b38158a0c55a6c15476c549c31506dc4e9b514e6ae471a014d67252c1b94501650c0414ad6c52343146cfc51339142ce05029b13ea6a4f28393aa0a4e27f13c9dc4ea761389cc4da6d1349b24c9b61324084c4d012ed3c4b33912ace04a28f1269dc492731229b44826c11e73c471b711a6ac461a090701045b43106ce233a838f29de2326c0f270c339b70aa6ac231a087040c1c0f78523ac148df03835045359904ce23b9d98fa736331b78e86a6229a00c44643d90d0e43dc2a0df0843521b83785007c1281303602045d9c11506844c04908ce04226c91070e301c18b86de379ab8dc6a6209a011040c301010de3dc370f50b83ac298df082350438438680dc1a02b84807c120130400240d00890c6a6201a010c3a4290df0803504282884607c1181303e0240c808903010423428caa0e39a758889b0369c30b66d4289ab07e6821b1030663d6138eb04437c0f0d503035041cd0104d3c40b39100ce23e28f8c89de21a6c0f473c361b70a06ac1f1a007243e1a8f78643ce130eb04237c0e8d502e3503f8330fc03c3bb590fad343e3380c4a643da8d0f49b0271d98b46de359ab87a6800b0080f36703c41b0ef0683b4050eb0103a35a0e6ce03929b0e2a0c302810e09fc37a770dc9d436a6d0d89b0359db0d470e261c18ae6dc349ab876680240de0d00fc1782702a02033d9c0cd06c32c050c901031b5b0c4d6830b430c0d082fb3f0bcce42eb380b8a0c2da6c0b476c2c9c30b06dc261b50ae6ae1e1a08620fc2b0330280202ad9c8a906e28c058a10102a35b0a6d0c2933f0a2ce42833809ea6c2729a89aa0e262828969fc26a770989d825a730949b424a6c8906d82410285c0fc1703308e09c0980808d34022b4f088ce421b38084a3c20a770809cc1fa6d07c9b01e9cf0786dc1d9ab074682180f305a39c090d4872ce01ca6c0716701bc1b06d0141ac04068a0c19a6c06501018a830609b0179c305c6ac169a00581081582a05407814d9c05106c13c0504d01012b5b048d0c11b3f044ce410b3883d0160ec04040d0c0fb3f03cce40eb380393420db4f830ce60bb38036a3c0d2770329cc0c26d02e9b20b1cf8286de0a9ab8246800b10f02a3dc0a0eb02637c090d40233420834f81ace606338020a3c07a7701c9cc06a6d0189b2059cf8126de051ab80e6800590f0143dc048eb01037c038d400c13e028378080cc0282b00809e0181f00604c010090020200007f 16 5 11 10 1 5
def s53Data : (Nat → Nat × Nat) := fun i => decodeNode 10 21 0x404b80d05c007ae03496ab38b12685789b2bc0555e4d0aa02454f342a10795040da42025213428b4d94582aa2cd8513342883494427ca1d3e50d3426d0b11b2708c81e434102163b1041cc8213e40c6d2060b1024d07e02c3ef341e0670f0404762023af011d6b38e859c73ece38ace1c1b38de0366f19c377011b70b0db84c6d824361671ad670d68366b53e357671aa4e0d53486a5a4344a21a1098cdd9c65ece31f0118d090c2c085fd9c2f4ce179b38ba4045cc212e612170690b603e5aece2d00f968078b44d059ece2cd67164670b259c58e022c610163808b14085866cabd3415e368ad59c566022b367158b38aa8e8546ce2a16714e808a735a5399c29c7614c398a659c52936295671494faa4a7c5253629276949368a49a05246a292071480b0a30425159c27f3413904e9c8584e20226e10937b389859c4ae02256ce12bb389359c492ce2450112267090d9c4820223f6711b9a08c34f4619ca30ce118080880104420220f010fe03c7f2883f6021f69b0fb3407d9023ee021f49b0fa8087bc043cd361e7010f24d8794043c5361e2350f10c8770423b4f01d5010e50607159c384189c2190e08086f84237e021bc190d96706a4d033c2c19c0d8ce0546759c3141b18a0a8c56706234c302ce17d068be8085f3382f93917cd00bd0905ed9c2f202178d68bc6705e03d2f018978d60bb5105d3482e5401720f0b6b385a83d2d6ce163010b167058c0c2c2ce15d010ae0845702a2ba02158d08ac690554082a53a1483d0a406051d9c28a021440c4a28104fd9c27a0213cd549e6844f33d2799c13c9b09e6804eaa42754c13b6709b6704d83626ece1350109a6b44d3382693a9349b09a3624d1a026875135340960664b338256ce129068948084a338250d492701092684494d0245a7922ce49167048833245a6920ce09051a4826c242ce11f0688f80847b3823d3611f6708e8084735a239a111cce08e534472822393611d3408d51e46a772353991a9b48d4d846b3821cdb90f340810b040036200151010107f0843f8361fc150ff9a07706c3bd9c1d82d8ec0dc7606c3b02a1d99c0eb01073cd0394d01c5a60e26a471b3837c1a1be020dece06f4e437cd01b9a70dcd006e094370481bace0db0146d80836b5a1b59c0da0fc6d07a368311b4078db0106c6b0366681ad440d69f46b4d835e681a9a48d4d206a670352a61a9400d49b06a9a034c041a5a68d2d246968234b381a5468d20d8690543483c19ace0ca0fc6507a3280f197340c501062b3830c041859c0c20fc61818301b5182680bf6705e80a2f404178210bc0a85e8082e342173340b4d205a6702d26c16b340b3340598102cb4a166680b13405781c2ba8115c270ae0a857cd02a27514d3a0a63d0530602959c1460d8a30145180828831147340a0ce050cd0274d013a0409ca984e51c2759c1360d89b0144d80826b55135a109acfc4d67a26b381353609a0cc4d680262a41314c0999a04b6cc25d9c1299f894ce04a06c2500f12ace093010496b424b381254d8929fc494ea24a6d1253609276c49362249ab124d00923a84907e24cd01101988806c4467021d9c10a0d08501042670211a910602080d08409a01fb4f0fd9c87ece03f0661f81b0fda687cce03e51a1f26c0face07b0683d8081eb380f54d87a9fc3d4da1ea6c0f47f87b6703c8361e4050f202078d683c6841e33f0f19c078a683c5041e26c0f0798793403b51e1da770ed398769b43b4d81d83c0dece06c0f43601a1b4040d268065010319a01826c0c26805ed382f670179ce0bc1b05f0102e5061726c0b8da85a6802d1ea168d40b602058a0c2c5041626d0b13605840c2c1d6160dd0b06a0590102b50615a6c0ace18567082b356159aa0acd00563a82b0481459c09c1f84e09427808136680967304b3402580812cd008e0704609023b381141b08a028450102207e11025088068453402181c0fc0507a0203c0fc1eb380dc1a06e0203640c1b1d20d34206668030d3c186720c33806019830d34176700ba8d05d3602f670168360b41a05a0282d010166b40b3380594d82ca0c164fe0b2770593a82c9b4164d80b1db058e182c6ac16b380ac1b0560282b010156b60ab5a055a182ad081567e0ab390559c02aa0c154d80a9db054e182a6dc153560ad9c051ad828d0c1467e0a3390519c028a6c145340a2770513b0289cc144da0a26c050810293401369e09b3904d9c026a3c134ee09a7304d368269b01339e099b704cd582668013b380841a0420202040c10086080e903c1401ed080e9a006b4f0359c81ace00d0660680f035a6818ce00c51a0626c032ce01706c0b83405c0502e02016d680b67005a9b02d418169fc0b4ee05a7502d368169b00b3b6059c302cd58160fc0bb380541b02a028150100a6b60535a029a1814d080a67e053390299c014a0c0a4d8051db028e18146dc0a3560503302ace012d6c0968604b3f0259c812ce00953604a9a0253b8129d8094e604a6d025360124080904e04cd0021a7810ce4086700428f0213b8109cc084da0426c020e78106dc08356041a00213600f670068360340501a0200ca0c064d8034040154180a9b005386029ab014d000a108050540281e016ce00906c0480a02404011ad808d0c0467e023390119c008d0c0367e01b3900d9c0073400251e01277009398049b4024d80110f0087b8043ac021be010d400a68002a3c014ee00a73005368029b00121e008f70047580237c011a80084f0041580209c0102600809004040021fc00 i
def s53Tags := dagTraceTags s53Mask 65 (dagTagBases s53StockWords 0x4554716957034610042a7e9c82083148408585a58051130e0468057cc800c559691e960282aa033830c56c808ce04489bfd20c0b0386be113 0x45515716dd7835618842e7f9c8218b54a609c87a78251b32e447885facca1cd79095e9f06a3ae033d33d475058ef065a9bfb44d0d0786fe19b 65) 24 s53Data
def s53States := dagTrace s53Mask s53StockWords 24 s53Data
def s53Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 4, 3, 5, 6] 0 i.val)
def s53Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 4, 3, 5, 6] 0 i.val)
def s53MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [6, 13]), s53Move0Map, s53Move0Inverse)]
def s53Moves := dagMoves s53MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Autos : DagMovesOK s53Mask s53Goal 128 s53Moves := dagMovesOfCheck (by decide +kernel)
def s53Check := dagCheckNode s53Mask s53Goal s53Chart (dagKnownCloses s53Goal s53Cuts) 755 s53States s53Moves s53Links s53Sample s53Tags
def s53RootAt (token : Nat) : Bool :=
  let s := rootState s53StockWords 24 token
  !dagAllowedRoot s53Witnesses s.2.1 || dagLocal s53Mask s53Goal s53Chart (dagKnownCloses s53Goal s53Cuts) s ||
  dagRef 755 s53States s53Moves s53Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock0 : treeBlock 0 16 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock16 : treeBlock 16 16 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock32 : treeBlock 32 16 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock48 : treeBlock 48 16 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock64 : treeBlock 64 16 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock80 : treeBlock 80 16 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock96 : treeBlock 96 16 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock112 : treeBlock 112 16 s53RootAt = true := by decide +kernel
theorem s53Roots : dagCheckRoots s53Mask s53Goal s53Chart (dagKnownCloses s53Goal s53Cuts) s53Witnesses (dagRef 755 s53States s53Moves s53Links 0) s53StockWords 24 = true := (@treeBlock_merge 0 64 64 s53RootAt (@treeBlock_merge 0 32 32 s53RootAt (@treeBlock_merge 0 16 16 s53RootAt s53RootBlock0 s53RootBlock16) (@treeBlock_merge 32 16 16 s53RootAt s53RootBlock32 s53RootBlock48)) (@treeBlock_merge 64 32 32 s53RootAt (@treeBlock_merge 64 16 16 s53RootAt s53RootBlock64 s53RootBlock80) (@treeBlock_merge 96 16 16 s53RootAt s53RootBlock96 s53RootBlock112)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block0 : treeBlock 0 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block8 : treeBlock 8 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block16 : treeBlock 16 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block24 : treeBlock 24 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block32 : treeBlock 32 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block40 : treeBlock 40 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block48 : treeBlock 48 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block56 : treeBlock 56 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block64 : treeBlock 64 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block72 : treeBlock 72 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block80 : treeBlock 80 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block88 : treeBlock 88 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block96 : treeBlock 96 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block104 : treeBlock 104 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block112 : treeBlock 112 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block120 : treeBlock 120 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block128 : treeBlock 128 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block136 : treeBlock 136 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block144 : treeBlock 144 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block152 : treeBlock 152 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block160 : treeBlock 160 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block168 : treeBlock 168 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block176 : treeBlock 176 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block184 : treeBlock 184 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block192 : treeBlock 192 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block200 : treeBlock 200 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block208 : treeBlock 208 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block216 : treeBlock 216 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block224 : treeBlock 224 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block232 : treeBlock 232 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block240 : treeBlock 240 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block248 : treeBlock 248 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block256 : treeBlock 256 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block264 : treeBlock 264 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block272 : treeBlock 272 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block280 : treeBlock 280 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block288 : treeBlock 288 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block296 : treeBlock 296 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block304 : treeBlock 304 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block312 : treeBlock 312 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block320 : treeBlock 320 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block328 : treeBlock 328 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block336 : treeBlock 336 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block344 : treeBlock 344 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block352 : treeBlock 352 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block360 : treeBlock 360 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block368 : treeBlock 368 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block376 : treeBlock 376 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block384 : treeBlock 384 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block392 : treeBlock 392 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block400 : treeBlock 400 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block408 : treeBlock 408 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block416 : treeBlock 416 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block424 : treeBlock 424 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block432 : treeBlock 432 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block440 : treeBlock 440 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block448 : treeBlock 448 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block456 : treeBlock 456 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block464 : treeBlock 464 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block472 : treeBlock 472 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block480 : treeBlock 480 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block488 : treeBlock 488 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block496 : treeBlock 496 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block504 : treeBlock 504 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block512 : treeBlock 512 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block520 : treeBlock 520 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block528 : treeBlock 528 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block536 : treeBlock 536 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block544 : treeBlock 544 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block552 : treeBlock 552 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block560 : treeBlock 560 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block568 : treeBlock 568 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block576 : treeBlock 576 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block584 : treeBlock 584 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block592 : treeBlock 592 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block600 : treeBlock 600 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block608 : treeBlock 608 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block616 : treeBlock 616 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block624 : treeBlock 624 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block632 : treeBlock 632 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block640 : treeBlock 640 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block648 : treeBlock 648 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block656 : treeBlock 656 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block664 : treeBlock 664 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block672 : treeBlock 672 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block680 : treeBlock 680 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block688 : treeBlock 688 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block696 : treeBlock 696 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block704 : treeBlock 704 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block712 : treeBlock 712 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block720 : treeBlock 720 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block728 : treeBlock 728 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block736 : treeBlock 736 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block744 : treeBlock 744 8 s53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Block752 : treeBlock 752 3 s53Check = true := by decide +kernel
theorem s53Blocks : treeBlock 0 755 s53Check = true := (@treeBlock_merge 0 376 379 s53Check (@treeBlock_merge 0 184 192 s53Check (@treeBlock_merge 0 88 96 s53Check (@treeBlock_merge 0 40 48 s53Check (@treeBlock_merge 0 16 24 s53Check (@treeBlock_merge 0 8 8 s53Check s53Block0 s53Block8) (@treeBlock_merge 16 8 16 s53Check s53Block16 (@treeBlock_merge 24 8 8 s53Check s53Block24 s53Block32))) (@treeBlock_merge 40 24 24 s53Check (@treeBlock_merge 40 8 16 s53Check s53Block40 (@treeBlock_merge 48 8 8 s53Check s53Block48 s53Block56)) (@treeBlock_merge 64 8 16 s53Check s53Block64 (@treeBlock_merge 72 8 8 s53Check s53Block72 s53Block80)))) (@treeBlock_merge 88 48 48 s53Check (@treeBlock_merge 88 24 24 s53Check (@treeBlock_merge 88 8 16 s53Check s53Block88 (@treeBlock_merge 96 8 8 s53Check s53Block96 s53Block104)) (@treeBlock_merge 112 8 16 s53Check s53Block112 (@treeBlock_merge 120 8 8 s53Check s53Block120 s53Block128))) (@treeBlock_merge 136 24 24 s53Check (@treeBlock_merge 136 8 16 s53Check s53Block136 (@treeBlock_merge 144 8 8 s53Check s53Block144 s53Block152)) (@treeBlock_merge 160 8 16 s53Check s53Block160 (@treeBlock_merge 168 8 8 s53Check s53Block168 s53Block176))))) (@treeBlock_merge 184 96 96 s53Check (@treeBlock_merge 184 48 48 s53Check (@treeBlock_merge 184 24 24 s53Check (@treeBlock_merge 184 8 16 s53Check s53Block184 (@treeBlock_merge 192 8 8 s53Check s53Block192 s53Block200)) (@treeBlock_merge 208 8 16 s53Check s53Block208 (@treeBlock_merge 216 8 8 s53Check s53Block216 s53Block224))) (@treeBlock_merge 232 24 24 s53Check (@treeBlock_merge 232 8 16 s53Check s53Block232 (@treeBlock_merge 240 8 8 s53Check s53Block240 s53Block248)) (@treeBlock_merge 256 8 16 s53Check s53Block256 (@treeBlock_merge 264 8 8 s53Check s53Block264 s53Block272)))) (@treeBlock_merge 280 48 48 s53Check (@treeBlock_merge 280 24 24 s53Check (@treeBlock_merge 280 8 16 s53Check s53Block280 (@treeBlock_merge 288 8 8 s53Check s53Block288 s53Block296)) (@treeBlock_merge 304 8 16 s53Check s53Block304 (@treeBlock_merge 312 8 8 s53Check s53Block312 s53Block320))) (@treeBlock_merge 328 24 24 s53Check (@treeBlock_merge 328 8 16 s53Check s53Block328 (@treeBlock_merge 336 8 8 s53Check s53Block336 s53Block344)) (@treeBlock_merge 352 8 16 s53Check s53Block352 (@treeBlock_merge 360 8 8 s53Check s53Block360 s53Block368)))))) (@treeBlock_merge 376 192 187 s53Check (@treeBlock_merge 376 96 96 s53Check (@treeBlock_merge 376 48 48 s53Check (@treeBlock_merge 376 24 24 s53Check (@treeBlock_merge 376 8 16 s53Check s53Block376 (@treeBlock_merge 384 8 8 s53Check s53Block384 s53Block392)) (@treeBlock_merge 400 8 16 s53Check s53Block400 (@treeBlock_merge 408 8 8 s53Check s53Block408 s53Block416))) (@treeBlock_merge 424 24 24 s53Check (@treeBlock_merge 424 8 16 s53Check s53Block424 (@treeBlock_merge 432 8 8 s53Check s53Block432 s53Block440)) (@treeBlock_merge 448 8 16 s53Check s53Block448 (@treeBlock_merge 456 8 8 s53Check s53Block456 s53Block464)))) (@treeBlock_merge 472 48 48 s53Check (@treeBlock_merge 472 24 24 s53Check (@treeBlock_merge 472 8 16 s53Check s53Block472 (@treeBlock_merge 480 8 8 s53Check s53Block480 s53Block488)) (@treeBlock_merge 496 8 16 s53Check s53Block496 (@treeBlock_merge 504 8 8 s53Check s53Block504 s53Block512))) (@treeBlock_merge 520 24 24 s53Check (@treeBlock_merge 520 8 16 s53Check s53Block520 (@treeBlock_merge 528 8 8 s53Check s53Block528 s53Block536)) (@treeBlock_merge 544 8 16 s53Check s53Block544 (@treeBlock_merge 552 8 8 s53Check s53Block552 s53Block560))))) (@treeBlock_merge 568 96 91 s53Check (@treeBlock_merge 568 48 48 s53Check (@treeBlock_merge 568 24 24 s53Check (@treeBlock_merge 568 8 16 s53Check s53Block568 (@treeBlock_merge 576 8 8 s53Check s53Block576 s53Block584)) (@treeBlock_merge 592 8 16 s53Check s53Block592 (@treeBlock_merge 600 8 8 s53Check s53Block600 s53Block608))) (@treeBlock_merge 616 24 24 s53Check (@treeBlock_merge 616 8 16 s53Check s53Block616 (@treeBlock_merge 624 8 8 s53Check s53Block624 s53Block632)) (@treeBlock_merge 640 8 16 s53Check s53Block640 (@treeBlock_merge 648 8 8 s53Check s53Block648 s53Block656)))) (@treeBlock_merge 664 48 43 s53Check (@treeBlock_merge 664 24 24 s53Check (@treeBlock_merge 664 8 16 s53Check s53Block664 (@treeBlock_merge 672 8 8 s53Check s53Block672 s53Block680)) (@treeBlock_merge 688 8 16 s53Check s53Block688 (@treeBlock_merge 696 8 8 s53Check s53Block696 s53Block704))) (@treeBlock_merge 712 24 19 s53Check (@treeBlock_merge 712 8 16 s53Check s53Block712 (@treeBlock_merge 720 8 8 s53Check s53Block720 s53Block728)) (@treeBlock_merge 736 8 11 s53Check s53Block736 (@treeBlock_merge 744 8 3 s53Check s53Block744 s53Block752)))))))
theorem s53Known : Known s53Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s34Stock) s8Stock) s19Stock) s31Stock) s30Stock) s18Stock) s35Stock) s21Stock) s41Stock) s25Stock) s22Stock) s3Stock) s11Stock) s24Stock) s12Stock) s38Stock) s14Stock) s44Stock) s43Stock) s32Stock) s28Stock) s45Stock) s29Stock) s15Stock) s48Stock) s51Stock) s42Stock) s52Stock) s49Stock) s46Stock) s47Stock) s50Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53StockEven : CapLower s53Mask s53StockWords s53Goal 24 := by
  apply dagCapLower _ _ _ _ s53Autos _ _ _ s53Known _ s53Roots s53Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s53StockWords; decide +kernel
  · decide +kernel
  · simp only [s53Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : CapLower s53Mask s53StockWords s53Goal 25 := antiCapEvenToOdd (fuel := 12) (p := 1) (n := 33) (by decide +kernel) (by decide +kernel) (by decide +kernel) s53StockEven

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [16, 12]⟩, ⟨.and, [17, 15]⟩, ⟨.not, [18]⟩], 19⟩
def rawVec : List (BitVec 128) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def goalVec : BitVec 128 := 0x511150007131700051115030713ff
def targetFn (x : Fin 7 → Bool) : Bool := (26307949055901646067965828968944639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hRaw : hcsCheckPow (fun r => (rawVec.map fun v => v.getLsbD r) == List.ofFn fun j : Fin 7 => r.testBit j.val) 7 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hGoal : hcsCheckPow (fun r => goalVec.getLsbD r == targetFn (fun j : Fin 7 => r.testBit j.val)) 7 0 = true := by decide +kernel

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 targetFn 13 := by
  have hFan : PEqualNP.MetaComplexity.FanInTwo witness := by simp [witness, PEqualNP.MetaComplexity.FanInTwo]
  exact ⟨witness, hFan, by decide, hcsUpper (n := 7) rawVec goalVec targetFn witness hFan hRaw hGoal (by decide +kernel)⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 targetFn t → 13 ≤ t := by
  intro t h
  have root : CapLower (fullMask 128) (rawVec.map BitVec.toNat) goalVec.toNat 25 :=
    capLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s53Stock
  exact hcsLower (n := 7) rawVec goalVec 13 25 targetFn hRaw hGoal (by decide) (by decide) root t h
end PEqualNP.Outside.V_meta_97246__k13_aux

open PEqualNP.Outside.V_meta_97246__k13_aux in
theorem PEqualNP.Outside.V_meta_97246__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (26307949055901646067965828968944639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (26307949055901646067965828968944639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  exact ⟨upper, lower⟩
