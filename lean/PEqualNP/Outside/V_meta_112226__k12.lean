import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112226__k12_aux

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
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaaaaaaaa55555555aaaaaaaa55555555, 0), (0xaaaaaaaa00000000aaaaaaaa, 31)], [(0x55555555000000005555555500000000, 31)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x30303030303030303030303030303030, 2)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcc33cc33cc33cc33cc33cc33cc33cc33, 0), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x33003300330033003300330033003300, 6)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf00ff00ff00ff00ff00ff00ff00ff00f, 0), (0xf000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f00, 4)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f00f0ff0f00f0ff0f00f0ff0f00f0f, 0), (0xf0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f0000, 12)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff0000ffff0000ffff0000ffff0000ff, 0), (0xff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff0000, 8)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff0000ff00ffff00ff0000ff00ff, 0), (0xff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff00000000, 24)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff00ff00ff0000ff00ff00ff00ff, 0), (0xff00ff00ff00ff00, 56)], [(0xff00ff00ff00ff0000000000000000, 56)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff00000000ffffffff00000000ffff, 0), (0xffff000000000000ffff0000, 16)], [(0xffff000000000000ffff00000000, 16)])
def moveStage12 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffff0000000000000000ffffffff, 0), (0xffffffff00000000, 32)], [(0xffffffff0000000000000000, 32)])
def moveStage13 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x55555555555555555555555555555555, 1)], [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 1)])
def moveStage14 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x33333333333333333333333333333333, 2)], [(0xcccccccccccccccccccccccccccccccc, 2)])
def moveStage15 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4)], [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 4)])
def moveStage16 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff00ff00ff00ff00ff00ff00ff, 8)], [(0xff00ff00ff00ff00ff00ff00ff00ff00, 8)])
def moveStage17 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff0000ffff0000ffff0000ffff, 16)], [(0xffff0000ffff0000ffff0000ffff0000, 16)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9, moveStage10, moveStage11, moveStage12, moveStage13, moveStage14, moveStage15, moveStage16, moveStage17]
def sBase : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def sGoal : Nat := 0xffffffffffffffe0ffffccc0f0000000
def s0Mask : Nat := 0x101010100000000010101010
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [3, 4, 6]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[28, 76, 84, 92, 28, 28, 28, 28, 28, 28, 28, 28, 12, 20, 68, 4, 12, 12, 12, 12, 12, 12, 12, 12], rfl⟩
def s0Sample : (Nat × Nat) := (0x1930a541872254287224c, 6)
def s0Witnesses := unpackWitnesses s0StockWords [3604, 19980, 42508]
def s0Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x40e1 0xba06d4208007 5 2 9 1 2 2
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x22e i
def s0Tags := dagTraceTags s0Mask 6 (dagTagBases s0StockWords 0x357ab 0x54a8 6) 8 s0Data
def s0States := dagTrace s0Mask s0StockWords 8 s0Data
def s0Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 3, 5, 6] 0 i.val)
def s0Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 3, 5, 6] 0 i.val)
def s0Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 6, 4, 5, 3] 0 i.val)
def s0Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 6, 4, 5, 3] 0 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [8]), s0Move0Map, s0Move0Inverse), ((moveSchedule moveStages [10]), s0Move1Map, s0Move1Inverse)]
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
theorem s0Stock : CapLower s0Mask s0StockWords s0Goal 8 := by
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
def s1Mask : Nat := 0x50000000500000005000000050
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [1, 5, 6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : CapLower s1Mask s1StockWords s1Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 4, 11, 14, 15]) s0Stock (by decide +kernel)
def s2Mask : Nat := 0x44000000440000004400000044
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [2, 5, 6]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 8, s2Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : CapLower s2Mask s2StockWords s2Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 11, 14, 15]) s0Stock (by decide +kernel)
def s3Mask : Nat := 0x404000004040000040400000404
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [3, 5, 6]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 8, s3Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : CapLower s3Mask s3StockWords s3Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [11, 14, 15]) s0Stock (by decide +kernel)
def s4Mask : Nat := 0x10001000100010001000100010001
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [4, 5, 6]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 8, s4Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : CapLower s4Mask s4StockWords s4Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [9, 8, 15]) s0Stock (by decide +kernel)
def s5Mask : Nat := 0x20002000200020002000200020002
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [4, 5, 6]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 8, s5Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : CapLower s5Mask s5StockWords s5Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [9, 8, 13, 15]) s0Stock (by decide +kernel)
def s6Mask : Nat := 0x40004000400040004000400040004
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [4, 5, 6]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 8, s6Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : CapLower s6Mask s6StockWords s6Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [9, 8, 14, 15]) s0Stock (by decide +kernel)
def s7Mask : Nat := 0x55000000550000005500000055
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [1, 2, 5, 6]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 10, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [4900, 21282, 37638, 58118]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : CapLower s7Mask s7StockWords s7Goal 10 := by
  apply essentialLift (witnesses := s7Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s1Stock
  · decide +kernel
def s8Mask : Nat := 0x111111110000000011111111
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [2, 3, 4, 6]
def s8Witnesses := unpackWitnesses s8StockWords [3608, 19988, 36364, 58376]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : CapLower s8Mask s8StockWords s8Goal 10 := by
  apply essentialLift (witnesses := s8Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s9Mask : Nat := 0xaa000000aa000000aa000000aa
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [1, 2, 5, 6]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 10, s9Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : CapLower s9Mask s9StockWords s9Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 5, 11, 13]) s8Stock (by decide +kernel)
def s10Mask : Nat := 0x505000005050000050500000505
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [1, 3, 5, 6]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 10, s10Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : CapLower s10Mask s10StockWords s10Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 11]) s8Stock (by decide +kernel)
def s11Mask : Nat := 0x4444444444444444
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [2, 3, 4, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 12, s11Goal)
def s11Cuts : List (Nat × List Nat × Nat × Nat) := []
def s11Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[30, 38, 42, 50, 46, 54, 58, 62, 30, 30, 30, 30, 34, 14, 22, 26, 6, 10, 18, 2, 34, 34, 34, 34], rfl⟩
def s11Sample : (Nat × Nat) := (0x72a34791261cb89322c7912a1c79132, 9)
def s11Witnesses := unpackWitnesses s11StockWords [3866, 20246, 36622, 54022]
def s11Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x8c1182304608c1182303e4744d89a0b21640a901a001 0xee6cada02cd4240879b038f07428341c300c30dc2e6c69a028d42408226d1e6cd9abd5a7c9a1c5a098eb94e7d0dfccdb88d584d4182b1427501f4c1b10130c0f08090408000f 11 5 10 4 2 5
def s11Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0x1e1c1cc6e49b11a880853699b0856427209903c8124082078 i
def s11Tags := dagTraceTags s11Mask 9 (dagTagBases s11StockWords 0xbaa6f5cea 0x22a63452a 9) 12 s11Data
def s11States := dagTrace s11Mask s11StockWords 12 s11Data
def s11Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 3, 5, 6] 0 i.val)
def s11Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 3, 5, 6] 0 i.val)
def s11Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s11Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s11Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 2, 5, 6] 0 i.val)
def s11Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 2, 5, 6] 0 i.val)
def s11MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [8]), s11Move0Map, s11Move0Inverse), ((moveSchedule moveStages [6]), s11Move1Map, s11Move1Inverse), ((moveSchedule moveStages [7]), s11Move2Map, s11Move2Inverse)]
def s11Moves := dagMoves s11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Autos : DagMovesOK s11Mask s11Goal 128 s11Moves := dagMovesOfCheck (by decide +kernel)
def s11Check := dagCheckNode s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) 15 s11States s11Moves s11Links s11Sample s11Tags
def s11RootAt (token : Nat) : Bool :=
  let s := rootState s11StockWords 12 token
  !dagAllowedRoot s11Witnesses s.2.1 || dagLocal s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s ||
  dagRef 15 s11States s11Moves s11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11RootBlock0 : treeBlock 0 16 s11RootAt = true := by decide +kernel
theorem s11Roots : dagCheckRoots s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s11Witnesses (dagRef 15 s11States s11Moves s11Links 0) s11StockWords 12 = true := s11RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block0 : treeBlock 0 15 s11Check = true := by decide +kernel
theorem s11Blocks : treeBlock 0 15 s11Check = true := s11Block0
theorem s11Known : Known s11Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : CapLower s11Mask s11StockWords s11Goal 12 := by
  apply dagCapLower _ _ _ _ s11Autos _ _ _ s11Known _ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11StockWords; decide +kernel
  · decide +kernel
  · simp only [s11Cuts, List.not_mem_nil]
    intro b h
    exact False.elim h
def s12Mask : Nat := 0x222222220000000022222222
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [2, 3, 4, 6]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 12, s12Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : CapLower s12Mask s12StockWords s12Goal 12 := dagShiftLower (width := 128) (moveSchedule moveStages [12, 13, 14]) s11Stock (by decide +kernel)
def s13Mask : Nat := 0x444444440000000044444444
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [2, 3, 4, 6]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 12, s13Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : CapLower s13Mask s13StockWords s13Goal 12 := dagShiftLower (width := 128) (moveSchedule moveStages [12]) s11Stock (by decide +kernel)
def s14Mask : Nat := 0x5500550055005500
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [1, 2, 4, 5]
def s14Cuts : List (Nat × List Nat × Nat × Nat) := []
def s14Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[28, 42, 30, 46, 56, 58, 60, 62, 28, 28, 28, 28, 26, 44, 14, 24, 40, 10, 12, 8, 26, 26, 26, 26], rfl⟩
def s14Sample : (Nat × Nat) := (0x1cb8c381c7943858b8c1c, 6)
def s14Witnesses := unpackWitnesses s14StockWords [5416, 19992, 36364, 54538]
def s14Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0xf 2 1 4 1 1 1
def s14Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s14Tags := dagTraceTags s14Mask 6 (dagTagBases s14StockWords 0xd9daea 0x191aa8 6) 8 s14Data
def s14States := dagTrace s14Mask s14StockWords 8 s14Data
def s14MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s14Moves := dagMoves s14MoveCert
theorem s14Autos : DagMovesOK s14Mask s14Goal 128 s14Moves := dagMovesOfCheck (by decide +kernel)
def s14Check := dagCheckNode s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) 1 s14States s14Moves s14Links s14Sample s14Tags
def s14RootAt (token : Nat) : Bool :=
  let s := rootState s14StockWords 8 token
  !dagAllowedRoot s14Witnesses s.2.1 || dagLocal s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s ||
  dagRef 1 s14States s14Moves s14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14RootBlock0 : treeBlock 0 16 s14RootAt = true := by decide +kernel
theorem s14Roots : dagCheckRoots s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s14Witnesses (dagRef 1 s14States s14Moves s14Links 0) s14StockWords 8 = true := s14RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block0 : treeBlock 0 1 s14Check = true := by decide +kernel
theorem s14Blocks : treeBlock 0 1 s14Check = true := s14Block0
theorem s14Known : Known s14Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : CapLower s14Mask s14StockWords s14Goal 8 := by
  apply dagCapLower _ _ _ _ s14Autos _ _ _ s14Known _ s14Roots s14Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s14StockWords; decide +kernel
  · decide +kernel
  · simp only [s14Cuts, List.not_mem_nil]
    intro b h
    exact False.elim h
def s15Mask : Nat := 0xaa00aa00aa00aa00
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [1, 2, 4, 5]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 8, s15Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : CapLower s15Mask s15StockWords s15Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [13]) s14Stock (by decide +kernel)
def s16Mask : Nat := 0x5050505050505050
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [1, 3, 4, 5]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 8, s16Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : CapLower s16Mask s16StockWords s16Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [6]) s14Stock (by decide +kernel)
def s17Mask : Nat := 0xa0a0a0a0a0a0a0a0
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [1, 3, 4, 5]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 8, s17Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : CapLower s17Mask s17StockWords s17Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 13]) s14Stock (by decide +kernel)
def s18Mask : Nat := 0x303030300000000030303030
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 3, 4, 6]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 10, s18Goal)
def s18Witnesses := unpackWitnesses s18StockWords [8900, 19988, 36364, 57989]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : CapLower s18Mask s18StockWords s18Goal 10 := by
  apply essentialLift (witnesses := s18Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s19Mask : Nat := 0x505050500000000050505050
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [1, 3, 4, 6]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 10, s19Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : CapLower s19Mask s19StockWords s19Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [0]) s18Stock (by decide +kernel)
def s20Mask : Nat := 0xf0000000f0000000f0000000f0
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 1, 5, 6]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 10, s20Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : CapLower s20Mask s20StockWords s20Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 4, 11, 14, 15]) s18Stock (by decide +kernel)
def s21Mask : Nat := 0x5050000050500000505000005050
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [1, 3, 5, 6]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 10, s21Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : CapLower s21Mask s21StockWords s21Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 2, 11]) s18Stock (by decide +kernel)
def s22Mask : Nat := 0x300030003000300030003000300030
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 4, 5, 6]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 10, s22Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : CapLower s22Mask s22StockWords s22Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [9, 8]) s18Stock (by decide +kernel)
def s23Mask : Nat := 0x220022002200220022002200220022
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [2, 4, 5, 6]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 10, s23Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : CapLower s23Mask s23StockWords s23Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 1, 9, 8, 14, 15]) s18Stock (by decide +kernel)
def s24Mask : Nat := 0x2020202020202020202020202020202
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [3, 4, 5, 6]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 10, s24Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : CapLower s24Mask s24StockWords s24Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 1, 3, 2, 8, 14, 15]) s18Stock (by decide +kernel)
def s25Mask : Nat := 0x4444000044440000444400004444
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [2, 3, 5, 6]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 10, s25Goal)
def s25Witnesses := unpackWitnesses s25StockWords [4898, 21794, 37638, 58118]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : CapLower s25Mask s25StockWords s25Goal 10 := by
  apply essentialLift (witnesses := s25Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s2Stock
  · decide +kernel
def s26Mask : Nat := 0x500050005000500050005000500050
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [1, 4, 5, 6]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 10, s26Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : CapLower s26Mask s26StockWords s26Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 8]) s25Stock (by decide +kernel)
def s27Mask : Nat := 0x440044004400440044004400440044
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [2, 4, 5, 6]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 10, s27Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : CapLower s27Mask s27StockWords s27Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [8]) s25Stock (by decide +kernel)
def s28Mask : Nat := 0x880088008800880088008800880088
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [2, 4, 5, 6]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 10, s28Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : CapLower s28Mask s28StockWords s28Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 13]) s25Stock (by decide +kernel)
def s29Mask : Nat := 0x4040404040404040404040404040404
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [3, 4, 5, 6]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 10, s29Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : CapLower s29Mask s29StockWords s29Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [7, 6]) s25Stock (by decide +kernel)
def s30Mask : Nat := 0x10101010101010101010101010101010
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [3, 4, 5, 6]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 10, s30Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : CapLower s30Mask s30StockWords s30Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [7, 6, 9, 14, 17]) s25Stock (by decide +kernel)
def s31Mask : Nat := 0xff000000ff000000ff000000ff
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 1, 2, 5, 6]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 14, s31Goal)
def s31Cuts : List (Nat × List Nat × Nat × Nat) := [s20Fact, s9Fact, s7Fact, s2Fact]
def s31Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[38, 39, 69, 70, 96, 71, 97, 98, 99, 100, 101, 102, 68, 37, 67, 34, 36, 65, 66, 7, 35, 6, 64, 32], rfl⟩
def s31Sample : (Nat × Nat) := (0x3a645892c54a9e24643843260d1a0e189151268315226, 13)
def s31Witnesses := unpackWitnesses s31StockWords [8900, 21284, 37666, 54022, 74373]
def s31Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xe0e0e0e0d1b2b0b0a1a0a0a01901 0x159c31bc59f8ace139ca3383cee69ccb36926c1b402350204001f 8 4 10 4 1 4
def s31Data : (Nat → Nat × Nat) := fun i => decodeNode 4 14 0x1bc83f23385ce473819dc67319b466c16804d4102041f0 i
def s31Tags := dagTraceTags s31Mask 13 (dagTagBases s31StockWords 0xdbad6addbf6ca69a 0x11a742dda70c9692 13) 14 s31Data
def s31States := dagTrace s31Mask s31StockWords 14 s31Data
def s31MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s31Moves := dagMoves s31MoveCert
theorem s31Autos : DagMovesOK s31Mask s31Goal 128 s31Moves := dagMovesOfCheck (by decide +kernel)
def s31Check := dagCheckNode s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) 13 s31States s31Moves s31Links s31Sample s31Tags
def s31RootAt (token : Nat) : Bool :=
  let s := rootState s31StockWords 14 token
  !dagAllowedRoot s31Witnesses s.2.1 || dagLocal s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) s ||
  dagRef 13 s31States s31Moves s31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootBlock0 : treeBlock 0 32 s31RootAt = true := by decide +kernel
theorem s31Roots : dagCheckRoots s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) s31Witnesses (dagRef 13 s31States s31Moves s31Links 0) s31StockWords 14 = true := s31RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block0 : treeBlock 0 13 s31Check = true := by decide +kernel
theorem s31Blocks : treeBlock 0 13 s31Check = true := s31Block0
theorem s31Known : Known s31Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s7Stock) s9Stock) s20Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : CapLower s31Mask s31StockWords s31Goal 14 := by
  apply dagCapLower _ _ _ _ s31Autos _ _ _ s31Known _ s31Roots s31Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s31StockWords; decide +kernel
  · decide +kernel
  · simp only [s31Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s32Mask : Nat := 0x5555555555555555
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [1, 2, 3, 4, 5]
def s32Witnesses := unpackWitnesses s32StockWords [4900, 19992, 36372, 52748, 70406]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : CapLower s32Mask s32StockWords s32Goal 14 := by
  apply essentialLift (witnesses := s32Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s11Stock
  · decide +kernel
def s33Mask : Nat := 0xaaaaaaaaaaaaaaaa
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [1, 2, 3, 4, 5]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 14, s33Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : CapLower s33Mask s33StockWords s33Goal 14 := dagShiftLower (width := 128) (moveSchedule moveStages [13]) s32Stock (by decide +kernel)
def s34Mask : Nat := 0x333333330000000033333333
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 2, 3, 4, 6]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 14, s34Goal)
def s34Witnesses := unpackWitnesses s34StockWords [8900, 19992, 36372, 52748, 74373]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : CapLower s34Mask s34StockWords s34Goal 14 := by
  apply essentialLift (witnesses := s34Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s12Stock
  · decide +kernel
def s35Mask : Nat := 0x330033003300330033003300330033
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 2, 4, 5, 6]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 12, s35Goal)
def s35Witnesses := unpackWitnesses s35StockWords [8900, 25281, 38944, 55312, 74373]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : CapLower s35Mask s35StockWords s35Goal 12 := by
  apply essentialLift (witnesses := s35Witnesses) (cut := s4Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s4StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s4Stock
  · decide +kernel
def s36Mask : Nat := 0xf0f0f0f000000000f0f0f0f0
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 1, 3, 4, 6]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 12, s36Goal)
def s36Witnesses := unpackWitnesses s36StockWords [8900, 25412, 36372, 52748, 74373]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : CapLower s36Mask s36StockWords s36Goal 12 := by
  apply essentialLift (witnesses := s36Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s37Mask : Nat := 0xf0f00000f0f00000f0f00000f0f0
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [0, 1, 3, 5, 6]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 12, s37Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : CapLower s37Mask s37StockWords s37Goal 12 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 11]) s36Stock (by decide +kernel)
def s38Mask : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [1, 2, 4, 5, 6]
def s38Cuts : List (Nat × List Nat × Nat × Nat) := [s28Fact, s9Fact, s23Fact, s5Fact]
def s38Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[39, 49, 69, 51, 53, 71, 81, 83, 97, 99, 55, 85, 65, 67, 35, 37, 21, 33, 17, 19, 7, 23, 5, 3], rfl⟩
def s38Sample : (Nat × Nat) := (0x47860e14b151a7878d2e5274cab5874d2b54a9e0c5, 12)
def s38Witnesses := unpackWitnesses s38StockWords [5029, 21411, 39073, 54151, 74373]
def s38Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xe0e0e0e0d1d0b2b0a1a0a0a01901 0x159c31a859d0ace139ca3383cee69ccb36926c1b402350204001f 8 4 10 4 1 4
def s38Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0xd473a3e7173939c19dcce666d33616809a840820f8 i
def s38Tags := dagTraceTags s38Mask 12 (dagTagBases s38StockWords 0xee9dd603c3571aa 0x489b460302569a8 12) 14 s38Data
def s38States := dagTrace s38Mask s38StockWords 14 s38Data
def s38MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s38Moves := dagMoves s38MoveCert
theorem s38Autos : DagMovesOK s38Mask s38Goal 128 s38Moves := dagMovesOfCheck (by decide +kernel)
def s38Check := dagCheckNode s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) 13 s38States s38Moves s38Links s38Sample s38Tags
def s38RootAt (token : Nat) : Bool :=
  let s := rootState s38StockWords 14 token
  !dagAllowedRoot s38Witnesses s.2.1 || dagLocal s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) s ||
  dagRef 13 s38States s38Moves s38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootBlock0 : treeBlock 0 32 s38RootAt = true := by decide +kernel
theorem s38Roots : dagCheckRoots s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) s38Witnesses (dagRef 13 s38States s38Moves s38Links 0) s38StockWords 14 = true := s38RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block0 : treeBlock 0 13 s38Check = true := by decide +kernel
theorem s38Blocks : treeBlock 0 13 s38Check = true := s38Block0
theorem s38Known : Known s38Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s23Stock) s9Stock) s28Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : CapLower s38Mask s38StockWords s38Goal 14 := by
  apply dagCapLower _ _ _ _ s38Autos _ _ _ s38Known _ s38Roots s38Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s38StockWords; decide +kernel
  · decide +kernel
  · simp only [s38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s39Mask : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [1, 3, 4, 5, 6]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 14, s39Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : CapLower s39Mask s39StockWords s39Goal 14 := dagShiftLower (width := 128) (moveSchedule moveStages [6]) s38Stock (by decide +kernel)
def s40Mask : Nat := 0x22222222222222222222222222222222
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [2, 3, 4, 5, 6]
def s40Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact, s24Fact, s23Fact, s5Fact]
def s40Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[29, 49, 53, 57, 69, 73, 81, 97, 61, 77, 101, 105, 65, 21, 25, 37, 41, 33, 17, 13, 45, 5, 9, 1], rfl⟩
def s40Sample : (Nat × Nat) := (0x5b956b533754bd5bb52b55bf4cd95ae52e10b14cc942c60d12ad54e92b5469d32760e183260c532e4a9d, 24)
def s40Witnesses := unpackWitnesses s40StockWords [3737, 20117, 36493, 55441, 74373]
def s40Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xb405a02d01680b405a02d01680b30d982cc1660b305982cc1660b305982cc1660b305982cc1660b305982cc1660b305982cc1660b305982c07600af0d782b07542a71d3069053699b04c8a641266930498240720090048024011c28e047023811a18d046823031808c04602301123890448224110188044022010e1870430614306283041060430208104082002eab6b532995dc8f03c59928a523ea1b2082c05e001 0x62038c20d3800e300105f078bca035cd42b8e8d6350ac3a170d46a0dc54038b66d3646e2c81c5e670ba9b170db2d9b553341b43ab2c6a2d02a4b010b23d160082bb38564d8aa681507b290d4ca010a69d348d4290e8c94d892681440e2701c504e89e3a13814271bc4d038929b1301e259b44a1b892ce1201e2381c3f502789f4b136531c1963404c404586a2302a4504d8807910091926d2b4d9446ae54d0110eb151a8860ad0813e081f410267c9dced39d29b7a13564a3dc8475a04043f6707c9b0e8d91c9b13134140406f47f4e8dd941a840104f41f0e81d1401079010ed9c1d28239502609b0e0da9b9b4363416a37ad06ed98dc931a86a078d00e9981c1301065010c5411827e9c353246807074890d42f0845c0fab40f168122c67256ce28cdbc89a0231ee22350a81b94833a803e5004c9e0213338254d84070490de919a0901a8360786804114042167040a087d3f0f26c1d384386823c6a0d842190103440864750c03e1704c2cce4559c0a1b7133662468444d0080f70f1be1c35034198601b0b67214ce02536041b7073660c68414d0420f7831bf04356046a020370303e0402404040001f 13 5 11 7 1 5
def s40Data : (Nat → Nat × Nat) := fun i => decodeNode 7 18 0xe5b069040841078fd9c384d8e0db3836ae015381e8d80836670d13634340d07b344e8c47431038a13a201d080de1c038601e15368506e14670481e1103834150c04c30090c0562c138b0262e020967025360907c26020867021410850220da8836820d00803c200e880382202075041d3f070841c1f070241d9c86670181b86066180986808159c054d814de853401602046701141044fc11360438410d0040841081031d40c1f0304c0d9c8267008db8236608d082340087b821be086a02066080d82672059c014d804db8136604d081340041b8103e040481010040f80 i
def s40Tags := dagTraceTags s40Mask 24 (dagTagBases s40StockWords 0xab759cdecb12778ee33b916bfe22e5 0x41cdec9002112a3fb9162cee2c1 24) 16 s40Data
def s40States := dagTrace s40Mask s40StockWords 16 s40Data
def s40Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s40Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s40MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [6]), s40Move0Map, s40Move0Inverse)]
def s40Moves := dagMoves s40MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Autos : DagMovesOK s40Mask s40Goal 128 s40Moves := dagMovesOfCheck (by decide +kernel)
def s40Check := dagCheckNode s40Mask s40Goal s40Chart (dagKnownCloses s40Goal s40Cuts) 99 s40States s40Moves s40Links s40Sample s40Tags
def s40RootAt (token : Nat) : Bool :=
  let s := rootState s40StockWords 16 token
  !dagAllowedRoot s40Witnesses s.2.1 || dagLocal s40Mask s40Goal s40Chart (dagKnownCloses s40Goal s40Cuts) s ||
  dagRef 99 s40States s40Moves s40Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40RootBlock0 : treeBlock 0 32 s40RootAt = true := by decide +kernel
theorem s40Roots : dagCheckRoots s40Mask s40Goal s40Chart (dagKnownCloses s40Goal s40Cuts) s40Witnesses (dagRef 99 s40States s40Moves s40Links 0) s40StockWords 16 = true := s40RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Block0 : treeBlock 0 16 s40Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Block16 : treeBlock 16 16 s40Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Block32 : treeBlock 32 16 s40Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Block48 : treeBlock 48 16 s40Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Block64 : treeBlock 64 16 s40Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Block80 : treeBlock 80 16 s40Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Block96 : treeBlock 96 3 s40Check = true := by decide +kernel
theorem s40Blocks : treeBlock 0 99 s40Check = true := (@treeBlock_merge 0 48 51 s40Check (@treeBlock_merge 0 16 32 s40Check s40Block0 (@treeBlock_merge 16 16 16 s40Check s40Block16 s40Block32)) (@treeBlock_merge 48 32 19 s40Check (@treeBlock_merge 48 16 16 s40Check s40Block48 s40Block64) (@treeBlock_merge 80 16 3 s40Check s40Block80 s40Block96)))
theorem s40Known : Known s40Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s23Stock) s24Stock) s12Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : CapLower s40Mask s40StockWords s40Goal 16 := by
  apply dagCapLower _ _ _ _ s40Autos _ _ _ s40Known _ s40Roots s40Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s40StockWords; decide +kernel
  · decide +kernel
  · simp only [s40Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s41Mask : Nat := 0xf000f000f000f000f000f000f000f0
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 1, 4, 5, 6]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 12, s41Goal)
def s41Witnesses := unpackWitnesses s41StockWords [8900, 21284, 39460, 54022, 74373]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : CapLower s41Mask s41StockWords s41Goal 12 := by
  apply essentialLift (witnesses := s41Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s1Stock
  · decide +kernel
def s42Mask : Nat := 0x30303030303030303030303030303030
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [0, 3, 4, 5, 6]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 12, s42Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : CapLower s42Mask s42StockWords s42Goal 12 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 5, 11, 15, 16]) s41Stock (by decide +kernel)
def s43Mask : Nat := 0x44444444444444444444444444444444
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [2, 3, 4, 5, 6]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 18, s43Goal)
def s43Cuts : List (Nat × List Nat × Nat × Nat) := [s13Fact, s11Fact, s29Fact, s27Fact, s3Fact, s6Fact, s25Fact, s2Fact]
def s43Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[30, 38, 42, 50, 70, 74, 82, 98, 46, 54, 58, 78, 34, 66, 14, 22, 26, 6, 10, 18, 2, 34, 34, 34], rfl⟩
def s43Sample : (Nat × Nat) := (0x1da8d320d189321ca8d3e2c987461d2891e25487262cc874e2cd8d3a851912a356a152347a1622c7872e45891328528b56449871e, 30)
def s43Witnesses := unpackWitnesses s43StockWords [3866, 20246, 36622, 54022, 74502]
def s43Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x23b047608ec11d823a0c7408e811d02390c7018e011c0238047008e011c0238047008e011c0238047008e011c0238047008d85198e33046608cc1198233046608c45188231046208c41180630045e18b4516822b144e489c113061d4c3a087030e021c0438086850d021a0434086810d021a0434086050c02170c2e085c10a8a140c2238403070a0c1416182830486080c0e1800f00020004000800100020004000800100020004000800100020003fe17fc0fe89fd03fa07ec4fd81fa0bf407e42fc05f803f007e00fc01f613ea17d40fa81f313e607c44f881f00be007b84f701e263be3768aea19d2138cc7104df95b5536a06a58d4819f5320f628cc21984030615e16b7296a22c675844ab2d48728654e169a1132125e349548e251b0a2e445448891100a20041948094ff11fc13ec67b14ec51cc636d66924cf199a231cc6380c60982530406080a2f92501fa832e451a08ac0b700c5401b8001 0x1700402e0da05c1a41b703816e0402dc2015a8340b505036c0a02d80e0599000b21e836a0702d40805a2800b00201689c16c4740588340af0201649d02cd9c15926c0b23403623a5ec46ec528d40b1052562074e94040571a45b11e85620d02c47a0578340b13681609f02bcda0572740ac0805540d02a8140548f40ae67055a3d8aa07b0540ea0ad1b81580402ac6e0550100a91b815ace02b13b055a6c0aa36c1526812906a0540080a703854e3d829c750d1b380a34d814c0f02947a0529b42a41ec1483a82906e051b380a24d8544ce02893605081c2a11ec1423a9a4540a48a754584d8b22704e44da9ac1a02912021223d41606a25002a3a003c14004867ce404f90809e07813c430a38800470f419d05013a07123540b4827538d382b206d4234809480f529920413810919d9ca2b3384864ee8e89ccd9d369ab26c18636e2e86cc218d583a1a70673420ac680a5ce104d84228d818120d30a1c8604d03c09901812901061540c2aa6c0853826aa6805f47503e8de0651a81300f425c0684b40428d67011a9b0610e08ca9be8543401084042547f1aa0d417c03c0f80481900404a40408f6850a69b0d4cd004490217b1d40f637824c210c902a09203c1230102419c047a6c18b36a3046a6148d00458f50821d26a43502381f0450350880682f40781e80903180808d6843029d4204da8439021791d40f2378211a604634808b500af03d01e02603a81008a500513010a1d9c044a6c08836810e6805e080bbc0e98511a80f01049e0149a8808084398504700208da1be10c57a2006f43d01f02613d04007a0680e6030205401bc9c00792000e436021a02227b382855041009d95f4e113e9020711b00fe7011dcd4042c04084684106ce020941040a6c07f36a89c6815e0811b10d42780840c4020a020204033827f5040fe9d81f93633b9c247736c8c26815dc811bb8f63611a84ee1081dc1b0308085763846ec6d89d88103b0f60701b00fb0101f1a103db3807a5040f29b2134d003c1020771bc0ec3501d4211b00080731b80dc1309b0200360340723500d64001d2020389a826f2044e4ce49c59c039a770724da0e29b1130d00380d426a06c0d40a81a404037c0406e6840dace01b141035a6c44b3406be3501a80802f8080691b80c843098c800318f40680900cf010994e10311000601b80cc0f016c0c0308f40658080c8d0818d410b11b584a3400c43d4d286a12f04215c03c0b8048988e10311b60613544c04081807b12f90205f1ec0bc108174d212e04205c06c4b670816cdb12d04205a06c0b20a0162020aa1c175236a2a46a4524d002a1012521ea0a43a41246a02b83d056670eaa9dc5213612a9b704f3560906801560202a3420536700a4a08138da8a39a005120409a3781286a02803104401a49f01013d9c12728204e4ece9a708534db12690204d1ec098360130d412590204b1ec494708128db1243380494ee0909b091cdb8239ab04634008a690910e10221b62430840860d810814020c0504080847ace00f53621f9c343638287c6fd8ccdaa199a941f342828680cfc8199b10133e1fea663d4ccc74a168df4251b663e354c506a01f84303608207c0fc8cc1a81982912d03e24a06c0b40981280f01f0120280200f5a131ca834324eaa7270ccc8daa161ab42434e47240c0c87a8960eb1241ce05837c0906da1e02633c0340780380ed9c31c27741e4da8269b14e0dba159ab42334e63c684c4cd011c0f712b1d624639c0ac6f8118db01e1aa0263510e81399d01b03a01e0120200e60281c40403768606cd080d59c81a3380335040649b04c4e18981b712936b03a686048d00189030301ee0523d50a86f98e8d53121a805e10c0b82109301e0260240360240680411640522b80805ad0c0b19c815b3822a5060549dd07136a08a6c2293840526d80a0d50139a052620464c3d8c646a11304202606c0440300640411240522380804ad0c0919c811b384104d86306800886e00c0d42210840420d80800410f40401f68603cce1c754188ea7780f4d843a70c074db80e1ab30f34043640c8688100d8f701a1ec2323a84607300c8de0181b442e10805c1b08b02a11504c02c0780540d109b380144ee0269b1c48db8891ab10f34221c6808487b8090eb0111be02036c03c6a8070d420d06e01a0ac4300f88581b00c02601603c0280480480820767240cce00213b803a6d0064d8c0a6dd014d5a011a1401340a0a3dcc1475a020df4031b6604354c046a10283700505620807c40c0d80201300301e0040240040400001f 15 5 11 8 4 5
def s43Data : (Nat → Nat × Nat) := fun i => decodeNode 8 19 0x1a4b00813c0725c0847a708c6711268224da3ca7c76368ecce1c99c35a766b4d8d66d9acd0358086b1d4b40f154da290dc4c670929b11c75218124121080430fc0e1f8423d084760f0e8061d03d3901a73010dc7f1bc04350846a078d6021a338344d8680f8d1a119b483250064a00c136179b42f3405f010b202153422a67054a08a93615338294ec529b0a60213b42276704ea089d3613902271bc4e3509c2113c04244ee469b48d36118d42380844d08899c11282224d844040886e10848208083e0f07a020db421b504366d868d50d0f61a1ec3210860d20b8361736c2c0d858140b4041507a2ace0520209b421367026a084c810983113670249d8487b091a8111ec226d8413b87a6c0f3561e6803cd2069b60c06c180a0320284c0409086120fc25a10400e086700e03c1e0283404066860cd08199c83338065040c9b01881830f7060860c10819a182b39056700a9dc14db029aa053400a0d815a1823390467008370101b020080468606ce00cdb819ab031ee063d80c6f018da0306c060780c0d01a77024d8043ac086f810db021aa043500815810130201e04024080401277014da029b00415808130101e0202404040081f00 i
def s43Tags := dagTraceTags s43Mask 30 (dagTagBases s43StockWords 0x28692d2cde1b45c951ace958cc56b249d5a2c7 0x2508000040c959aca84cd952906ae780c5 30) 18 s43Data
def s43States := dagTrace s43Mask s43StockWords 18 s43Data
def s43Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 3, 5, 6] 0 i.val)
def s43Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 3, 5, 6] 0 i.val)
def s43Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s43Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 4, 6, 5] 0 i.val)
def s43Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s43Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s43Move3Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 2, 5, 6] 0 i.val)
def s43Move3Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 2, 5, 6] 0 i.val)
def s43Move4Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 6, 5] 0 i.val)
def s43Move4Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 6, 5] 0 i.val)
def s43Move5Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 2, 6, 5] 0 i.val)
def s43Move5Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 2, 6, 5] 0 i.val)
def s43Move6Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 3, 6, 5] 0 i.val)
def s43Move6Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 3, 6, 5] 0 i.val)
def s43Move7Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 2, 3, 5, 6] 0 i.val)
def s43Move7Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 4, 2, 5, 6] 0 i.val)
def s43MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [8]), s43Move0Map, s43Move0Inverse), ((moveSchedule moveStages [12]), s43Move1Map, s43Move1Inverse), ((moveSchedule moveStages [6]), s43Move2Map, s43Move2Inverse), ((moveSchedule moveStages [7]), s43Move3Map, s43Move3Inverse), ((moveSchedule moveStages [6, 12]), s43Move4Map, s43Move4Inverse), ((moveSchedule moveStages [7, 12]), s43Move5Map, s43Move5Inverse), ((moveSchedule moveStages [8, 12]), s43Move6Map, s43Move6Inverse), ((moveSchedule moveStages [6, 7]), s43Move7Map, s43Move7Inverse)]
def s43Moves := dagMoves s43MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Autos : DagMovesOK s43Mask s43Goal 128 s43Moves := dagMovesOfCheck (by decide +kernel)
def s43Check := dagCheckNode s43Mask s43Goal s43Chart (dagKnownCloses s43Goal s43Cuts) 185 s43States s43Moves s43Links s43Sample s43Tags
def s43RootAt (token : Nat) : Bool :=
  let s := rootState s43StockWords 18 token
  !dagAllowedRoot s43Witnesses s.2.1 || dagLocal s43Mask s43Goal s43Chart (dagKnownCloses s43Goal s43Cuts) s ||
  dagRef 185 s43States s43Moves s43Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43RootBlock0 : treeBlock 0 32 s43RootAt = true := by decide +kernel
theorem s43Roots : dagCheckRoots s43Mask s43Goal s43Chart (dagKnownCloses s43Goal s43Cuts) s43Witnesses (dagRef 185 s43States s43Moves s43Links 0) s43StockWords 18 = true := s43RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block0 : treeBlock 0 16 s43Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block16 : treeBlock 16 16 s43Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block32 : treeBlock 32 16 s43Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block48 : treeBlock 48 16 s43Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block64 : treeBlock 64 16 s43Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block80 : treeBlock 80 16 s43Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block96 : treeBlock 96 16 s43Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block112 : treeBlock 112 16 s43Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block128 : treeBlock 128 16 s43Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block144 : treeBlock 144 16 s43Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block160 : treeBlock 160 16 s43Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block176 : treeBlock 176 9 s43Check = true := by decide +kernel
theorem s43Blocks : treeBlock 0 185 s43Check = true := (@treeBlock_merge 0 96 89 s43Check (@treeBlock_merge 0 48 48 s43Check (@treeBlock_merge 0 16 32 s43Check s43Block0 (@treeBlock_merge 16 16 16 s43Check s43Block16 s43Block32)) (@treeBlock_merge 48 16 32 s43Check s43Block48 (@treeBlock_merge 64 16 16 s43Check s43Block64 s43Block80))) (@treeBlock_merge 96 48 41 s43Check (@treeBlock_merge 96 16 32 s43Check s43Block96 (@treeBlock_merge 112 16 16 s43Check s43Block112 s43Block128)) (@treeBlock_merge 144 16 25 s43Check s43Block144 (@treeBlock_merge 160 16 9 s43Check s43Block160 s43Block176))))
theorem s43Known : Known s43Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s25Stock) s6Stock) s3Stock) s27Stock) s29Stock) s11Stock) s13Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : CapLower s43Mask s43StockWords s43Goal 18 := by
  apply dagCapLower _ _ _ _ s43Autos _ _ _ s43Known _ s43Roots s43Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s43StockWords; decide +kernel
  · decide +kernel
  · simp only [s43Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s44Mask : Nat := 0x88888888888888888888888888888888
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [2, 3, 4, 5, 6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : CapLower s44Mask s44StockWords s44Goal 18 := dagShiftLower (width := 128) (moveSchedule moveStages [13]) s43Stock (by decide +kernel)
def s45Mask : Nat := 0x50505050505050505050505050505050
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [1, 3, 4, 5, 6]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 14, s45Goal)
def s45Cuts : List (Nat × List Nat × Nat × Nat) := [s30Fact, s21Fact, s26Fact, s19Fact]
def s45Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[28, 38, 30, 46, 52, 70, 76, 84, 100, 54, 60, 78, 68, 14, 20, 36, 22, 44, 6, 12, 4, 68, 68, 68], rfl⟩
def s45Sample : (Nat × Nat) := (0xa342c7a25489322641c7962e2d5966c89192341cb8a1c, 13)
def s45Witnesses := unpackWitnesses s45StockWords [4900, 19988, 36364, 54022, 74502]
def s45Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xe38e38381 0x13393ce2a6c26824d4102001f 6 3 10 3 1 3
def s45Data : (Nat → Nat × Nat) := fun i => decodeNode 1 11 0x673ce2d040883e i
def s45Tags := dagTraceTags s45Mask 13 (dagTagBases s45StockWords 0x7388ab72955a68ea 0x70802a60841a48a2 13) 14 s45Data
def s45States := dagTrace s45Mask s45StockWords 14 s45Data
def s45Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 2, 1, 5, 4, 6] 0 i.val)
def s45Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 2, 1, 5, 4, 6] 0 i.val)
def s45MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [5, 11]), s45Move0Map, s45Move0Inverse)]
def s45Moves := dagMoves s45MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Autos : DagMovesOK s45Mask s45Goal 128 s45Moves := dagMovesOfCheck (by decide +kernel)
def s45Check := dagCheckNode s45Mask s45Goal s45Chart (dagKnownCloses s45Goal s45Cuts) 5 s45States s45Moves s45Links s45Sample s45Tags
def s45RootAt (token : Nat) : Bool :=
  let s := rootState s45StockWords 14 token
  !dagAllowedRoot s45Witnesses s.2.1 || dagLocal s45Mask s45Goal s45Chart (dagKnownCloses s45Goal s45Cuts) s ||
  dagRef 5 s45States s45Moves s45Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45RootBlock0 : treeBlock 0 32 s45RootAt = true := by decide +kernel
theorem s45Roots : dagCheckRoots s45Mask s45Goal s45Chart (dagKnownCloses s45Goal s45Cuts) s45Witnesses (dagRef 5 s45States s45Moves s45Links 0) s45StockWords 14 = true := s45RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Block0 : treeBlock 0 5 s45Check = true := by decide +kernel
theorem s45Blocks : treeBlock 0 5 s45Check = true := s45Block0
theorem s45Known : Known s45Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s19Stock) s26Stock) s21Stock) s30Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : CapLower s45Mask s45StockWords s45Goal 14 := by
  apply dagCapLower _ _ _ _ s45Autos _ _ _ s45Known _ s45Roots s45Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s45StockWords; decide +kernel
  · decide +kernel
  · simp only [s45Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s46Mask : Nat := 0x55005500550055005500550055005500
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [1, 2, 4, 5, 6]
def s46Witnesses := unpackWitnesses s46StockWords [5416, 19992, 36364, 54538, 74760]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : CapLower s46Mask s46StockWords s46Goal 10 := by
  apply essentialLift (witnesses := s46Witnesses) (cut := s14Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s14StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s14Stock
  · decide +kernel
def s47Mask : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [1, 2, 4, 5, 6]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 10, s47Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : CapLower s47Mask s47StockWords s47Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [13]) s46Stock (by decide +kernel)
def s48Mask : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [1, 3, 4, 5, 6]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48StockWords, 10, s48Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : CapLower s48Mask s48StockWords s48Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 13]) s46Stock (by decide +kernel)
def s49Mask : Nat := 0xffffffff00000000ffffffff
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [0, 1, 2, 3, 4, 6]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 16, s49Goal)
def s49Witnesses := unpackWitnesses s49StockWords [8900, 25412, 36376, 52756, 69132, 90757]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : CapLower s49Mask s49StockWords s49Goal 16 := by
  apply essentialLift (witnesses := s49Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s12Stock
  · decide +kernel
def s50Mask : Nat := 0xffff0000ffff0000ffff0000ffff
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [0, 1, 2, 3, 5, 6]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 16, s50Goal)
def s50Witnesses := unpackWitnesses s50StockWords [8900, 21284, 37666, 54562, 70406, 90757]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : CapLower s50Mask s50StockWords s50Goal 16 := by
  apply essentialLift (witnesses := s50Witnesses) (cut := s31Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s31StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s31Stock
  · decide +kernel
def s51Mask : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [0, 1, 2, 4, 5, 6]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51StockWords, 16, s51Goal)
def s51Witnesses := unpackWitnesses s51StockWords [8900, 21284, 37666, 55328, 70406, 90757]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : CapLower s51Mask s51StockWords s51Goal 16 := by
  apply essentialLift (witnesses := s51Witnesses) (cut := s31Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s31StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s31Stock
  · decide +kernel
def s52Mask : Nat := 0x33333333333333333333333333333333
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [0, 2, 3, 4, 5, 6]
def s52Fact : (Nat × List Nat × Nat × Nat) := (s52Mask, s52StockWords, 18, s52Goal)
def s52Witnesses := unpackWitnesses s52StockWords [8900, 19992, 36372, 52748, 71696, 90757]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : CapLower s52Mask s52StockWords s52Goal 18 := by
  apply essentialLift (witnesses := s52Witnesses) (cut := s40Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s40StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s40Stock
  · decide +kernel
def s53Mask : Nat := 0x55555555555555555555555555555555
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [1, 2, 3, 4, 5, 6]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53StockWords, 20, s53Goal)
def s53Witnesses := unpackWitnesses s53StockWords [4900, 19992, 36372, 52748, 70406, 90886]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : CapLower s53Mask s53StockWords s53Goal 20 := by
  apply essentialLift (witnesses := s53Witnesses) (cut := s43Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s43StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s43Stock
  · decide +kernel
def s54Mask : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54StockWords : List Nat := projectDAGStock s54Mask sBase [1, 2, 3, 4, 5, 6]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54StockWords, 20, s54Goal)
def s54Witnesses := unpackWitnesses s54StockWords [5029, 20121, 36501, 52877, 70535, 90757]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : CapLower s54Mask s54StockWords s54Goal 20 := by
  apply essentialLift (witnesses := s54Witnesses) (cut := s44Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s44StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s44Stock
  · decide +kernel
def s55Mask : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55StockWords : List Nat := projectDAGStock s55Mask sBase [0, 1, 3, 4, 5, 6]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55StockWords, 18, s55Goal)
def s55Cuts : List (Nat × List Nat × Nat × Nat) := [s45Fact, s42Fact, s37Fact, s18Fact, s20Fact, s41Fact, s36Fact, s22Fact, s30Fact, s21Fact, s17Fact, s48Fact, s16Fact]
def s55Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[28, 29, 38, 39, 30, 31, 46, 47, 52, 53, 69, 70, 14, 15, 21, 37, 20, 36, 6, 68, 22, 7, 23, 44], rfl⟩
def s55Sample : (Nat × Nat) := (0x5bf43462cd8ac5599071e5a7472e4b156ae1d30b464ad474e2c98a1c4b9471c58b8bd78950ab559b16bd8918a5489322641e7d2a71ebc7cf2e7e245, 34)
def s55Witnesses := unpackWitnesses s55StockWords [8900, 21284, 36372, 52748, 70406, 90757]
def s55Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x14a029405280a5014a029405280a5014a029405280a5014a029405280a5014a029405280a5014a029405280a5014a02930d241a40548029005200a40148029005200a40148028f0d1c1a38147028d0d1a0a30345868a0d140a28145028a05121a2034386860d0a1a0c541828114fe29f833f027d0cf819f013e027b0cf419e813d027814f009dc33b827514e629cc1388a700ce009bc337066d0cd819b0136026b0cd419a43338a660cc6396172c025614ac095432a82521ca40948129025204a409443280650049e193c127824f049c1934326824d049a0934126824d049a0934126824d049a0934126824d049a0930326024c04980930125864b04941928125024a049029201240248049009201240248048e191c1238247048e091c1238247048e091c1238247048e091c1238245148a09141228245048a09141228245048a09141228245048a091032186420c821904120063e147c08c5b18062f0c4aa88870f121c14342854b090e10141c28305050a08140a38141018a001c0007fc2fc99f713ec17d80fb01f413e617c82f885ed23d627a44f405e70bcc17904f109e203c2176ccea1dce338e770c8e105be237826dcad899a1832ac6486c3317682e825d00b8116e12da15a86b38d660aca158c4b105610abe256c8ad815b02b605644a99951129e252c8a299421a7484dc696a92a1a5404a429215211a3a446868c09161228244468599081a0273dd47b04f411e423c427880ed21ce6342e5f48a9a934f23d6403c7558ccf152427183e805ef08d80ca801c0001 0x4b47a2580d12d3509601c4a4742503a1271d193280c95406566d10c1b88581042c0822e0d1161e8939c245c156403d30e06892a8c4ac142540412438091900488e02200a1290389401049c0823e3a30d050930484941e2486d1231b891040478da23a3a11c3688d9b4464d42300711e3688d1b44840e2326a1204f88e9c047cda23cce11d4ec8e26d46d36234687193408c8d446015622079110248500845c1a22c091150608a274448802260a11236088828444142200a1101d0868e843c0e21a3d10e4f8869b442c152180c10b020850e842874212071090385b0343e87b136073046877fb38411419fe9b2f636d5e9a03e4759ec3a8bd1a95b0362d8155360789b0245a900268745fd010fe6717aa82af1361ea6d8bc3415a9022d47b5343a89a1bc741b44201420e040e7368580f44181420a040e636882010394da15e3d1034e9721b43907455c0d0ae0516f280378da166432dd3686e8e8b71401b86d2db5006d9b440d405b46a2d71d06b81cb8d40204151010916ca742ac80203036f3504800423fc0e1fb012f16845d26cad0e11326a8fe03b71274ab47a1fb010921b87e0102446e1203708f1b8460dc3ec1e1f4070f90204c10022c6e12e4008a1b8448102206e10e370c11a8430102547a10a370c00107328e395461a03d8f806c7b8323d8081e3010ea6706f282358e1554408cf1ec7a8113d1441ba730e43806d1b4b4c7a5460d0e351c6ca80b44e0544400ce1ec7984a3c8191e3010e9670712823347b1920a0f0500709cc3bc741dc0a0ed80952840381471903d8c71e87604e3ac251d5010e96706fa823613b1a86daa81ec7440539e021ccce4e56706ea813913a9c69b4e24d8709b1380d09be680d31d55c8d4a9c1518c0787f0106f404375a11b8ce4db6706d282365361b0680d21d15c0d435c1b18a0787e010689b6a987b1883a8d68086ab39b519c5a6a0ad14d86a1a034c811a43a0d11a96183630c0f0fa020d080a67c043399c99ace0cc4fd52a7632d369949b0c9384641a131cd018c408c51ec620d430c1b56e020c136861054305471803d8821e85f84a2fcdb17c0d8bd0385d338280db178074b9369508f42ec2413e6d89d1d05c1b4278801750128e1b94a100a106e172a08b83525b8f62706f15ea30b60685a4042cda1154708981ea500d42d41a95c700a71e955b40298e0169010ad5044b8f527c6a167010b267155a6c2acd053c3509e01056282290db1620f8b080857b382b93a95a9b0ac340518ea2846a13a020ab4ec511b625474955010a96725433829d4114c9b0a536c521a028c811443509c0114f276284e11283a4821e85040427d9c13c9d89d3844e0f6244861183d89b0384cb38260db1163d89a03a4b9b6240811143d88909843028254da10a3d09980847902250d511c408841d44c40425d9c12c9b0953404a0d42080411a408831d44983e24a02122ce0904d8449c123cd011c3508d0104640522e02114ce0895044426d21d3610c70885340420d420c041043a87f1d0408489f8da0fc3a0800903f9c21f8db0fa3d87c07d3e1b61f0754f60d87b0553d01e1e8094e103e6f81b314041c1a78ded34626712da8d939414769b05b39a2c1b7138db0766822e204170f68807504037a790843c8369e0150f0078770223b010986020dad0c616712ba83935414749b05736e269b60e8d045a4082d1ed0f8ea07c6f4ea10c7506f3a02b1d00f8e6044729a238cd01c2028df0106c69a3734199d9ccc0ce0694ec3326c930db4726805521a290e91107407e354371a91603609c1403a0481401036cd01b2070d70146a80934b4e9959c0d2a38654d9219b48d8d00863a0361a8340420a4200260206781e3334e195a1496a085136a211b48ac8104c3d01c1bc3204a18c0c0c5014618083034317d9c4b4a0e564ef252768e1360b270c35341150f6878750363785e07e2e819172680b70105a6702aa8d16536468680501d41f0d408c1502e040120102c4d115e680ad0105569c2a33914d9c0a4a38514d9199a01408707a3504f06c0c834058080220204e80a26c04131a1896ce44a67024a831213f88e9dc464da22a6c110e10866d842340208f68c86a44a0d840054080080fda787c7383d36c110f60546e0781283b80a1d4040e5a1870ce0375061b2770d53606870c3336e191b60c4d04483d8211d50d0de0c01f85e0a82e80a16c040b1a1856ce42a67014a760a13604e70826340128f60906a04610c1905211009084040410141f8080f338075418389b41b4d80d1a006475030350170840b02a05404428d0c1450609a77848e1c226de1036c09103044758203a80f07c0740503602418d0e0a67304b38031418169dc0a4da04a6c820e1c0e6de0636d029a1810d001040c071d6030ea0146a8083520306c0182a8080f004048010100003f 15 5 11 9 1 5
def s55Data : (Nat → Nat × Nat) := fun i => decodeNode 9 20 0x3511303913050f4020f3038e9020e9020e7090e4078e4368e21b8e2080e1038d64f8d4368d4670d34ecd34dad34d8d3342d31a8d3054d3068d1048d1060cf4e8cd050cd360c7050c41d0bf038aa4f8a4368a40608d0208d1d07e0387c05073020730507202072020715006a0a86881a65084650386303a62808600205d07859038590205906c4f0644f0204f0224e5104d0944c0644c8084b500491d049050498084809c4709447808466704680a458084567245670454ea454da454d84536245342453404580844684446724467044504444d8443404406c44808426724234042204421d0421a84280a418084167241670414fc414da414d841384413424134041204411ec411a84106c410a84051c3e1ec3e36c3d06c3d0383c03a3b0903a8083650433352331ec330682f06a2e8082b8082a6702a07c2980828670284ea284d828340284ec27808266722667026504264d82636c2634026204261a8263842580822670224ec22384221ec220382103a208081c8081a6701a4d81a3401a1a81a07c1980818670184d818340181a8180101880a178081767017504174da174d81738417340171a817010171d41609015090133841136c111ec111d410054100241006c0f03c0f0220f0200f06e0e03e0e0220e9a20d9a00d80a0d8080d6820d9a00c81c0c80a0c8080c51c0c0840c81e0b69c0b6840b0940b0300b80a0a8080a6860a6700a07e0a0320a9a00980809670094d8099a2089a0088080869c08672086700851c084d80821c0806c0880a0780807686076720767007506074fe074ee074da074d8073840736c07340071ec070540769e0639c0636c060940680a05808056860567005506054ee054d8053860536e0536c053400507e050540580a04808046860467204670044ec044d80438404340041ec041a80408604012040100480a038080367003506034da034d803340031d4031a803084030540301003506024ee02206021d6021d40207c0280a0180801506014ee014da014d801206011d6011d4011aa011a80105401024010100107e00 i
def s55Tags := dagTraceTags s55Mask 34 (dagTagBases s55StockWords 0xd8b49af16a52a9c58a6095d48a1d958cae6556308fa4a22543f 0x8b062b228c1030131440a3d918c2c6536500ba4b22543e 34) 18 s55Data
def s55States := dagTrace s55Mask s55StockWords 18 s55Data
def s55Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 2, 1, 5, 4, 6] 0 i.val)
def s55Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 2, 1, 5, 4, 6] 0 i.val)
def s55MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [5, 11]), s55Move0Map, s55Move0Inverse)]
def s55Moves := dagMoves s55MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Autos : DagMovesOK s55Mask s55Goal 128 s55Moves := dagMovesOfCheck (by decide +kernel)
def s55Check := dagCheckNode s55Mask s55Goal s55Chart (dagKnownCloses s55Goal s55Cuts) 302 s55States s55Moves s55Links s55Sample s55Tags
def s55RootAt (token : Nat) : Bool :=
  let s := rootState s55StockWords 18 token
  !dagAllowedRoot s55Witnesses s.2.1 || dagLocal s55Mask s55Goal s55Chart (dagKnownCloses s55Goal s55Cuts) s ||
  dagRef 302 s55States s55Moves s55Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock0 : treeBlock 0 32 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock32 : treeBlock 32 32 s55RootAt = true := by decide +kernel
theorem s55Roots : dagCheckRoots s55Mask s55Goal s55Chart (dagKnownCloses s55Goal s55Cuts) s55Witnesses (dagRef 302 s55States s55Moves s55Links 0) s55StockWords 18 = true := (@treeBlock_merge 0 32 32 s55RootAt s55RootBlock0 s55RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block0 : treeBlock 0 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block16 : treeBlock 16 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block32 : treeBlock 32 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block48 : treeBlock 48 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block64 : treeBlock 64 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block80 : treeBlock 80 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block96 : treeBlock 96 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block112 : treeBlock 112 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block128 : treeBlock 128 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block144 : treeBlock 144 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block160 : treeBlock 160 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block176 : treeBlock 176 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block192 : treeBlock 192 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block208 : treeBlock 208 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block224 : treeBlock 224 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block240 : treeBlock 240 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block256 : treeBlock 256 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block272 : treeBlock 272 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block288 : treeBlock 288 14 s55Check = true := by decide +kernel
theorem s55Blocks : treeBlock 0 302 s55Check = true := (@treeBlock_merge 0 144 158 s55Check (@treeBlock_merge 0 64 80 s55Check (@treeBlock_merge 0 32 32 s55Check (@treeBlock_merge 0 16 16 s55Check s55Block0 s55Block16) (@treeBlock_merge 32 16 16 s55Check s55Block32 s55Block48)) (@treeBlock_merge 64 32 48 s55Check (@treeBlock_merge 64 16 16 s55Check s55Block64 s55Block80) (@treeBlock_merge 96 16 32 s55Check s55Block96 (@treeBlock_merge 112 16 16 s55Check s55Block112 s55Block128)))) (@treeBlock_merge 144 80 78 s55Check (@treeBlock_merge 144 32 48 s55Check (@treeBlock_merge 144 16 16 s55Check s55Block144 s55Block160) (@treeBlock_merge 176 16 32 s55Check s55Block176 (@treeBlock_merge 192 16 16 s55Check s55Block192 s55Block208))) (@treeBlock_merge 224 32 46 s55Check (@treeBlock_merge 224 16 16 s55Check s55Block224 s55Block240) (@treeBlock_merge 256 16 30 s55Check s55Block256 (@treeBlock_merge 272 16 14 s55Check s55Block272 s55Block288)))))
theorem s55Known : Known s55Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s16Stock) s48Stock) s17Stock) s21Stock) s30Stock) s22Stock) s36Stock) s41Stock) s20Stock) s18Stock) s37Stock) s42Stock) s45Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : CapLower s55Mask s55StockWords s55Goal 18 := by
  apply dagCapLower _ _ _ _ s55Autos _ _ _ s55Known _ s55Roots s55Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s55StockWords; decide +kernel
  · decide +kernel
  · simp only [s55Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s56Mask : Nat := 0xffffffffffffffffffffffffffffffff
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56StockWords : List Nat := projectDAGStock s56Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s56Cuts : List (Nat × List Nat × Nat × Nat) := [s54Fact, s55Fact, s53Fact, s43Fact, s52Fact, s50Fact, s51Fact, s31Fact, s49Fact, s33Fact, s39Fact, s10Fact, s47Fact, s24Fact, s4Fact, s15Fact, s35Fact, s34Fact]
def s56Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[28, 29, 30, 31, 38, 39, 42, 43, 69, 70, 48, 49, 34, 35, 6, 68, 14, 22, 15, 21, 7, 23, 26, 27], rfl⟩
def s56Sample : (Nat × Nat) := (0x37ad6c536acab11f2d6b915289321eb963c30e03265abcc581ca96e52ad512a8920b460b151322e7d43059b11262cd8cb15870cc989921cb1d3a2544b152b52d5872e893142a831471e2c7916236ee246874d1a78384ddb5bb54b930711ab4a9e245, 56)
def s56Witnesses := unpackWitnesses s56StockWords [8900, 21284, 36376, 52756, 69132, 86790, 107141]
def s56Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x12b825704ae095c12b825704ae095832b02550ca8195012a025404a61948328865104a2094412882500c9e193c127824e0c98292c325824b0492292412482480c9009201240248049009201240248049009201240248049009201240248049009201240246148c09105218641147a48f411e823d047a08ec51c0e34246618cc11982320c6408c43188231046018bc317062c145808a47148229045208a41148229045208a41148229045208a41138a260c4c08981130226044c08943110e220444088811086210442088411082200c40087c30f821e0c3a187030e02191c3018585098e130426084830886110422084410882110422083c505920b0416082c105820b0416082c10506090c0a481030202030c0608083010202040217fc4ff81fc1bf807ec2fb91f703ee07dc0fb81f703ec17d80fa09f403e807cc2f981f303e607cc0f981f303e607cc0f981f303e607cc0f905f203e217c02f801f003e007c00f801f003e007c00f801f003e007bc2f591eb03d607ac0f581eb03d417a80f485e80bd0079c2f305e413c6178c0f181e303c6078c0f105e10bc207802ed19d52b9a872c4e40dbd5b7246d48d891ad2356269c8d115956b26263c8c7818f031e06344c41584230045e10bb096f3ade05b82b7016e02dc05b04b509652ac815884ae955a1ab405680ad015812a465388a49541427094e009995320a5864a8495011f5a383458c89110b3a0a63fcc7c1cf519e243b0a748ce619c44370c6c10d4219a7320a6118be217442d4a590cab3950329084f9499312c324c647147b98e68195c310c5568a43115a210c34706610a9213102030327054808900180001 0x2823a1413509f9a8501a0280d31403a89f1a84f53a27e3a13f3b09f1c04f54027aa313e1d09e90a4f14ca5aa05345189d1144e48a2787813b3a89db594cda6a64d05294ec9d2744e080272d51284ec9b8f64e14a26e7652c382939a9444d2a6c6f53669a9ab4c4d5402689d131680999e04c1a0256a05264ea98b4c4c8f0260d312a4ea98a8f4953aa60429244e8979144bdaa25cd612e680969e04ada6a469d92c1ec912744a9a02429d125680902744ac8b254d612a6b0949e04a08a24cd612854891a8c49c7a24ad312451892b4048541240a012622c92b4c49146248d05215309028c48c8b2450512169a9034c47c8a23ea911d5308d28c4787423a4591c3ac8d9164688b232761194ea8cb584608a230791163b0899cc45c6e22c4591522c8a28c44c8b224451123c8871cc445a72204590f6988711642daa21aa810853267281430f02064510b8487ac1839a062149d10224084b60421ac9e8d34e5682832942f93b20e7810122883364335a61e706505384821b640daca04d54f269a723414054c998a04bd4ee52a731f4d98e069d001ec5e28d2ed3a9489c47c3627fa833f93f9fa6fc6f34e5e34d2e93b1469c86e34a7e2833ed3f9f46fc7b34e7c4143e4f01f1390f69b07034c3dd401c7690df6805c299365469689d4f68147ab56379a11c4d04dd6807a29b3c547994a0cc950259a753cceb9e072cf222c78c0d3bcea9e1364ef6ca58b413b8e71d3350ed3c05b2993b14b190a0ceb3ac751163a6d21cf090e16c87428c38e721bcd60c754a6328139e049ccd58df69c7134d375a61caa6cb55027211638e721c5060e18127035637da71bcd34dd698592813153b9b86d8da8286d9e036a72184a30c4b485c359365a6982a00b04ec6b9d53660695c9d0b69c86c4e031e1295ea30c05046bc252b5a11ac738d19a86a9e02d9ac9a8d58c76865627634ceb1a4458d1b4867c24341a6186a90c49c864365329ac98cd04ab4ec67c09339ad992d34b568266a96305471549d8cc22c5b4e432e70191094ca83264c182c9a618ad08a954854274322d318f398c684c62b6630153189390c381261356305a7152a64af5026027729da117e708b68485c41a2d606168d68b36b05f2a62b152160a68ab51c5528c2f491179030bb6985d28c2da0c97305cb881e54a822dceb91c6fcb69b45ac1a2c9ad15ea68b481e59c0d2c9a115ca38a8504589d7234df959064b081e57b422b94715a75c8c37e564da2ae0d955068a96b45429a29ce594ca989d5485029a27d4c136a389a5185292229206146d30a251850c1b2760c94103c9f81a4f4db2766d13935c9b8364d41a254ec13273094380491d8260e61206d0973b4489cc24ce011e6d09569a4cb4124946930a04974ee4b10a25607128d389150249a75249a7122d089051c47a82239b291ad04893c8459d8220e010c6d88136847425231a110a79087384419b423a7311b0988c6cc451e6210e61046d0896b245b4d2154c9149dc898344435a21d4d908a048683642b5a211a1106a688250440b4f201478fe9dc7e3cc3a9e41e0ed0ee7607339c391cc1f4910f90307b6983d1cc1e60d8eb0647881e3bc0d1da6d8eb368749ae39c1b1ca0d0e2798693c8359da19ce70cc7307024437c0c1b9a60da7306c83634c191ae078d536c699b4344d719e0d8cd068656b628b59191ab8b2d3c5869a27b43139a08c6a6c3b5323129711147872a0c38502182770a5398c275c183660a1a71808b0bed045e6802ea811714005e9dc284e60b9b304cd38b706c518322d417166078b10344d6862634215d4d85ca644251e1ba830b13a8ac75c1f37e2ab4e151a60a69d0529b628cda1426b89f06c4e83426b5b131ad082a6c4b51e16a8d0d54184a75c4a39624b5a121ac08e9d0468361dc191160b88903c436b617359109a7882d0c3450619a820ad3b08075c1e37e1fa8e0f94607aa003c9b61dcda0ea6b87306c388341bb5b0d9a785ad34356861a29b0cd4d0549d8243ae191cb0c54d06136c2f9ae1741a0b607058d682b5341528e08ceb83a72c299b6144d709d4d04ca382581e1234f08da184473821384101b607e0d83cd6c1d6860e1da06ce10346d8193680c4db05e6b82c7681539c0a4db04e6b8247681139c0840f03e0581cd3c0d6960634302d9f814a3c095160428301d3f80c9dc054e6021cb00cdf8046cc0134e0007f 15 5 11 9 1 5
def s56Data : (Nat → Nat × Nat) := fun i => decodeNode 9 20 0x351393a9323b1281d124215213c1096b3084e9036a902529013b30169afb500f74e8f63c0f53c0e651ede214de6a8d3680d03c0cf1eccd22cca6b0c63c0bf548be1e8be22cb4698b3682af22cab828a969aa9698a9548a61d0a622ca03ac9e22c9e22c9b6b08b3c87e1b87e22c7822c765187522c733c87169c7022c6a6986922c67540663c066848654e8656c0646b2643c0646c8633846236c626b2616aa61532611ec615065f4fe5f37e5f5065d4fe5d37e5d3c05c9c85b5005b814596ac59536593ae5922c5981a589b2576ca5739c573c05352c523ac5222c52b4851518518124f6ac4f5364f22c4f9c84e8304e8124d6ac4d69c4d69a4d6984d36c4b3c0479c84681a439c04284a4139c413c03d6ac3c3ac3c22c3cb483b6983b812396b63952c3922c399c0388323883038b4c369cc3684c366cc369c835812346ac3469c344ee343843354c312443181830698305183082e2f81e2f3ae2f9b42e8342e81e2d81a2d6842d3ae2d81e2c6842c51c2c3ae2c9b42b8362b8342b6b42b5342b3962b54c2a2442a8182969829518298362881e2881a289b6279b4279ae27836278342768223502234ee232142381c2269c224ea2269c216842151c21504219cc1e84c1e6cc1e69a1d4ee1d8341c6b41c5361c8361b6b41b6841b5341b5041b69e1a51e1a4ee1a3cc19244198181869818398188361781e1781a179b6169b4169ae1683616834163cc15244158181469814398148361381e139b6129b4129ae1283612834126b6116ae115361152e113ae1122c11682106801050210500108360f82e0f81e0f81a0f5360f3ae0f69c0e6980e4e80e9b60d9b40d9ae0d8360d8340d6b60d6b40d51e0d3960d6b40c6b00c4e80c8360b82e0b81e0b6b60b69e0b6860b3ae0b51c0a5180a5000a9b6099b4099ae0983609834096b60969e0968609536095340939609534089b6079ae078340781c076b4075340751c079b6069ae065340651c0681e0569e056860539c053840536c05836046b604686043b4043840436c04368049b6039ae033b40339c039b6029ae023b40239c0281e018160169e01696016860167e0151e0151601506014fe014ee014e6013960137e013660134e010fe00 i
def s56Tags := dagTraceTags s56Mask 56 (dagTagBases s56StockWords 0xca053887ea96e1b5fbc5f21519b615648738586a58aeee628d87687c40d99aeafee52bab9a56618d7f46fc098a15308bf7 0x2003428681444945c8311136b1249234082848eeef019c8548785cdbbaaafe6423ab9256618c7b44fc898a15308bf6 56) 23 s56Data
def s56States := dagTrace s56Mask s56StockWords 23 s56Data
def s56MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s56Moves := dagMoves s56MoveCert
theorem s56Autos : DagMovesOK s56Mask s56Goal 128 s56Moves := dagMovesOfCheck (by decide +kernel)
def s56Check := dagCheckNode s56Mask s56Goal s56Chart (dagKnownCloses s56Goal s56Cuts) 322 s56States s56Moves s56Links s56Sample s56Tags
def s56RootAt (token : Nat) : Bool :=
  let s := rootState s56StockWords 23 token
  !dagAllowedRoot s56Witnesses s.2.1 || dagLocal s56Mask s56Goal s56Chart (dagKnownCloses s56Goal s56Cuts) s ||
  dagRef 322 s56States s56Moves s56Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RootBlock0 : treeBlock 0 16 s56RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RootBlock16 : treeBlock 16 16 s56RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RootBlock32 : treeBlock 32 16 s56RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RootBlock48 : treeBlock 48 16 s56RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RootBlock64 : treeBlock 64 16 s56RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RootBlock80 : treeBlock 80 16 s56RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RootBlock96 : treeBlock 96 16 s56RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RootBlock112 : treeBlock 112 16 s56RootAt = true := by decide +kernel
theorem s56Roots : dagCheckRoots s56Mask s56Goal s56Chart (dagKnownCloses s56Goal s56Cuts) s56Witnesses (dagRef 322 s56States s56Moves s56Links 0) s56StockWords 23 = true := (@treeBlock_merge 0 64 64 s56RootAt (@treeBlock_merge 0 32 32 s56RootAt (@treeBlock_merge 0 16 16 s56RootAt s56RootBlock0 s56RootBlock16) (@treeBlock_merge 32 16 16 s56RootAt s56RootBlock32 s56RootBlock48)) (@treeBlock_merge 64 32 32 s56RootAt (@treeBlock_merge 64 16 16 s56RootAt s56RootBlock64 s56RootBlock80) (@treeBlock_merge 96 16 16 s56RootAt s56RootBlock96 s56RootBlock112)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block0 : treeBlock 0 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block8 : treeBlock 8 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block16 : treeBlock 16 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block24 : treeBlock 24 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block32 : treeBlock 32 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block40 : treeBlock 40 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block48 : treeBlock 48 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block56 : treeBlock 56 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block64 : treeBlock 64 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block72 : treeBlock 72 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block80 : treeBlock 80 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block88 : treeBlock 88 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block96 : treeBlock 96 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block104 : treeBlock 104 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block112 : treeBlock 112 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block120 : treeBlock 120 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block128 : treeBlock 128 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block136 : treeBlock 136 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block144 : treeBlock 144 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block152 : treeBlock 152 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block160 : treeBlock 160 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block168 : treeBlock 168 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block176 : treeBlock 176 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block184 : treeBlock 184 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block192 : treeBlock 192 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block200 : treeBlock 200 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block208 : treeBlock 208 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block216 : treeBlock 216 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block224 : treeBlock 224 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block232 : treeBlock 232 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block240 : treeBlock 240 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block248 : treeBlock 248 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block256 : treeBlock 256 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block264 : treeBlock 264 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block272 : treeBlock 272 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block280 : treeBlock 280 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block288 : treeBlock 288 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block296 : treeBlock 296 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block304 : treeBlock 304 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block312 : treeBlock 312 8 s56Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Block320 : treeBlock 320 2 s56Check = true := by decide +kernel
theorem s56Blocks : treeBlock 0 322 s56Check = true := (@treeBlock_merge 0 160 162 s56Check (@treeBlock_merge 0 80 80 s56Check (@treeBlock_merge 0 40 40 s56Check (@treeBlock_merge 0 16 24 s56Check (@treeBlock_merge 0 8 8 s56Check s56Block0 s56Block8) (@treeBlock_merge 16 8 16 s56Check s56Block16 (@treeBlock_merge 24 8 8 s56Check s56Block24 s56Block32))) (@treeBlock_merge 40 16 24 s56Check (@treeBlock_merge 40 8 8 s56Check s56Block40 s56Block48) (@treeBlock_merge 56 8 16 s56Check s56Block56 (@treeBlock_merge 64 8 8 s56Check s56Block64 s56Block72)))) (@treeBlock_merge 80 40 40 s56Check (@treeBlock_merge 80 16 24 s56Check (@treeBlock_merge 80 8 8 s56Check s56Block80 s56Block88) (@treeBlock_merge 96 8 16 s56Check s56Block96 (@treeBlock_merge 104 8 8 s56Check s56Block104 s56Block112))) (@treeBlock_merge 120 16 24 s56Check (@treeBlock_merge 120 8 8 s56Check s56Block120 s56Block128) (@treeBlock_merge 136 8 16 s56Check s56Block136 (@treeBlock_merge 144 8 8 s56Check s56Block144 s56Block152))))) (@treeBlock_merge 160 80 82 s56Check (@treeBlock_merge 160 40 40 s56Check (@treeBlock_merge 160 16 24 s56Check (@treeBlock_merge 160 8 8 s56Check s56Block160 s56Block168) (@treeBlock_merge 176 8 16 s56Check s56Block176 (@treeBlock_merge 184 8 8 s56Check s56Block184 s56Block192))) (@treeBlock_merge 200 16 24 s56Check (@treeBlock_merge 200 8 8 s56Check s56Block200 s56Block208) (@treeBlock_merge 216 8 16 s56Check s56Block216 (@treeBlock_merge 224 8 8 s56Check s56Block224 s56Block232)))) (@treeBlock_merge 240 40 42 s56Check (@treeBlock_merge 240 16 24 s56Check (@treeBlock_merge 240 8 8 s56Check s56Block240 s56Block248) (@treeBlock_merge 256 8 16 s56Check s56Block256 (@treeBlock_merge 264 8 8 s56Check s56Block264 s56Block272))) (@treeBlock_merge 280 24 18 s56Check (@treeBlock_merge 280 8 16 s56Check s56Block280 (@treeBlock_merge 288 8 8 s56Check s56Block288 s56Block296)) (@treeBlock_merge 304 8 10 s56Check s56Block304 (@treeBlock_merge 312 8 2 s56Check s56Block312 s56Block320))))))
theorem s56Known : Known s56Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s34Stock) s35Stock) s15Stock) s4Stock) s24Stock) s47Stock) s10Stock) s39Stock) s33Stock) s49Stock) s31Stock) s51Stock) s50Stock) s52Stock) s43Stock) s53Stock) s55Stock) s54Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : CapLower s56Mask s56StockWords s56Goal 23 := by
  apply dagCapLower _ _ _ _ s56Autos _ _ _ s56Known _ s56Roots s56Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s56StockWords; decide +kernel
  · decide +kernel
  · simp only [s56Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [13, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [15, 6]⟩, ⟨.and, [8, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩
def rawVec : List (BitVec 128) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def goalVec : BitVec 128 := 0xffffffffffffffe0ffffccc0f0000000
def targetFn (x : Fin 7 → Bool) : Bool := (340282366920938462891525484800827719680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hRaw : hcsCheckPow (fun r => (rawVec.map fun v => v.getLsbD r) == List.ofFn fun j : Fin 7 => r.testBit j.val) 7 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hGoal : hcsCheckPow (fun r => goalVec.getLsbD r == targetFn (fun j : Fin 7 => r.testBit j.val)) 7 0 = true := by decide +kernel

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 targetFn 12 := by
  have hFan : PEqualNP.MetaComplexity.FanInTwo witness := by simp [witness, PEqualNP.MetaComplexity.FanInTwo]
  exact ⟨witness, hFan, by decide, hcsUpper (n := 7) rawVec goalVec targetFn witness hFan hRaw hGoal (by decide +kernel)⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 targetFn t → 12 ≤ t := by
  intro t h
  have root : CapLower (fullMask 128) (rawVec.map BitVec.toNat) goalVec.toNat 23 :=
    capLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s56Stock
  exact hcsLower (n := 7) rawVec goalVec 12 23 targetFn hRaw hGoal (by decide) (by decide) root t h
end PEqualNP.Outside.V_meta_112226__k12_aux

open PEqualNP.Outside.V_meta_112226__k12_aux in
theorem PEqualNP.Outside.V_meta_112226__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891525484800827719680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891525484800827719680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨upper, lower⟩
