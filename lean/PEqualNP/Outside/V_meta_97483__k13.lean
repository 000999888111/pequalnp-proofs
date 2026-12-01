import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97483__k13_aux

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
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x30303030303030303030303030303030, 2)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcc33cc33cc33cc33cc33cc33cc33cc33, 0), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x33003300330033003300330033003300, 6)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccc3333cccc3333cccc3333cccc3333, 0), (0xcccc0000cccc0000cccc0000cccc, 14)], [(0x33330000333300003333000033330000, 14)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccccccc33333333cccccccc33333333, 0), (0xcccccccc00000000cccccccc, 30)], [(0x33333333000000003333333300000000, 30)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf00ff00ff00ff00ff00ff00ff00ff00f, 0), (0xf000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f00, 4)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f00f0ff0f00f0ff0f00f0ff0f00f0f, 0), (0xf0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f0000, 12)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f, 0), (0xf0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f00000000, 28)])
def moveStage12 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff0000ffff0000ffff0000ffff0000ff, 0), (0xff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff0000, 8)])
def moveStage13 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff0000ff00ffff00ff0000ff00ff, 0), (0xff00ff0000000000ff00ff00, 24)], [(0xff00ff0000000000ff00ff00000000, 24)])
def moveStage14 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff00000000ffffffff00000000ffff, 0), (0xffff000000000000ffff0000, 16)], [(0xffff000000000000ffff00000000, 16)])
def moveStage15 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff0000ffff00000000ffff0000ffff, 0), (0xffff0000ffff0000, 48)], [(0xffff0000ffff0000000000000000, 48)])
def moveStage16 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x33333333333333333333333333333333, 2)], [(0xcccccccccccccccccccccccccccccccc, 2)])
def moveStage17 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff00ff00ff00ff00ff00ff00ff, 8)], [(0xff00ff00ff00ff00ff00ff00ff00ff00, 8)])
def moveStage18 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffff00000000ffffffff, 32)], [(0xffffffff00000000ffffffff00000000, 32)])
def moveStage19 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffffffffffff, 64)], [(0xffffffffffffffff0000000000000000, 64)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9, moveStage10, moveStage11, moveStage12, moveStage13, moveStage14, moveStage15, moveStage16, moveStage17, moveStage18, moveStage19]
def sBase : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def sGoal : Nat := 0x3570fff77777fff135f1fff777f7fff
def s0Mask : Nat := 0x88888888
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [2, 3, 4]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 11, 19, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 23, 27, 31, 15, 15, 15, 15, 15, 15, 15, 15], rfl⟩
def s0Sample : (Nat × Nat) := (0x1e2cb932e1cd931e1cd8b, 6)
def s0Witnesses := unpackWitnesses s0StockWords [1423, 17295, 33687]
def s0Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x40e1 0xba06d4208007 5 2 9 1 2 2
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x22e i
def s0Tags := dagTraceTags s0Mask 6 (dagTagBases s0StockWords 0x1484a 0x1d9fa 6) 8 s0Data
def s0States := dagTrace s0Mask s0StockWords 8 s0Data
def s0Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s0Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s0Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 2, 5, 6] 0 i.val)
def s0Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 2, 5, 6] 0 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [9]), s0Move0Map, s0Move0Inverse), ((moveSchedule moveStages [10]), s0Move1Map, s0Move1Inverse)]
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
theorem s0Stock : CapLower s0Mask s0StockWords s0Goal 9 := antiCapEvenToOdd (fuel := 4) (p := 7) (n := 15) (by decide +kernel) (by decide +kernel) (by decide +kernel) s0StockEven
def s1Mask : Nat := 0x8888888800000000
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [2, 3, 4]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 9, s1Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : CapLower s1Mask s1StockWords s1Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [18]) s0Stock (by decide +kernel)
def s2Mask : Nat := 0xf0000000f000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 9, s2Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : CapLower s2Mask s2StockWords s2Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s0Stock (by decide +kernel)
def s3Mask : Nat := 0xf0000000f0000000
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 9, s3Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : CapLower s3Mask s3StockWords s3Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14, 18]) s0Stock (by decide +kernel)
def s4Mask : Nat := 0x888888880000000088888888
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [2, 3, 4, 6]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 11, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [1423, 17295, 33687, 51667]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : CapLower s4Mask s4StockWords s4Goal 11 := by
  apply essentialLift (witnesses := s4Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s5Mask : Nat := 0x88888888000000008888888800000000
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [2, 3, 4, 6]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 11, s5Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : CapLower s5Mask s5StockWords s5Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [18]) s4Stock (by decide +kernel)
def s6Mask : Nat := 0xf0000000f0000000f0000000f000
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 5, 6]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 11, s6Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : CapLower s6Mask s6StockWords s6Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s4Stock (by decide +kernel)
def s7Mask : Nat := 0xf0000000f0000000f0000000f0000000
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 5, 6]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 11, s7Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : CapLower s7Mask s7StockWords s7Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14, 18]) s4Stock (by decide +kernel)
def s8Mask : Nat := 0xff00ff0000000000
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 2, 4]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 9, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := []
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[43, 60, 42, 44, 57, 41, 56, 40, 43, 43, 43, 43, 45, 58, 46, 59, 61, 47, 62, 63, 45, 45, 45, 45], rfl⟩
def s8Sample : (Nat × Nat) := (0x7ae572c5ab172a76e5ebc, 6)
def s8Witnesses := unpackWitnesses s8StockWords [5677, 22062, 38061, 54586]
def s8Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0xf 2 1 4 1 1 1
def s8Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s8Tags := dagTraceTags s8Mask 6 (dagTagBases s8StockWords 0x8d9122 0x8fd5ab 6) 8 s8Data
def s8States := dagTrace s8Mask s8StockWords 8 s8Data
def s8MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s8Moves := dagMoves s8MoveCert
theorem s8Autos : DagMovesOK s8Mask s8Goal 128 s8Moves := dagMovesOfCheck (by decide +kernel)
def s8Check := dagCheckNode s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) 1 s8States s8Moves s8Links s8Sample s8Tags
def s8RootAt (token : Nat) : Bool :=
  let s := rootState s8StockWords 8 token
  !dagAllowedRoot s8Witnesses s.2.1 || dagLocal s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s ||
  dagRef 1 s8States s8Moves s8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8RootBlock0 : treeBlock 0 16 s8RootAt = true := by decide +kernel
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 1 s8States s8Moves s8Links 0) s8StockWords 8 = true := s8RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 1 s8Check = true := by decide +kernel
theorem s8Blocks : treeBlock 0 1 s8Check = true := s8Block0
theorem s8Known : Known s8Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8StockEven : CapLower s8Mask s8StockWords s8Goal 8 := by
  apply dagCapLower _ _ _ _ s8Autos _ _ _ s8Known _ s8Roots s8Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8StockWords; decide +kernel
  · decide +kernel
  · simp only [s8Cuts, List.not_mem_nil]
    intro b h
    exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : CapLower s8Mask s8StockWords s8Goal 9 := antiCapEvenToOdd (fuel := 4) (p := 41) (n := 45) (by decide +kernel) (by decide +kernel) (by decide +kernel) s8StockEven
def s9Mask : Nat := 0xf0f0f0f000000000
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 3, 4]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 9, s9Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : CapLower s9Mask s9StockWords s9Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 9]) s8Stock (by decide +kernel)
def s10Mask : Nat := 0xcccccccc000000000000000000000000
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 2, 3, 4]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 9, s10Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : CapLower s10Mask s10StockWords s10Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [6, 10, 19]) s8Stock (by decide +kernel)
def s11Mask : Nat := 0xaaaaaaaa000000000000000000000000
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [1, 2, 3, 4]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 9, s11Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : CapLower s11Mask s11StockWords s11Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 0, 5, 10, 19]) s8Stock (by decide +kernel)
def s12Mask : Nat := 0xff000000ff0000000000000000000000
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 1, 2, 5]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 9, s12Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : CapLower s12Mask s12StockWords s12Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [5, 7, 8, 19]) s8Stock (by decide +kernel)
def s13Mask : Nat := 0xf0f00000f0f000000000000000000000
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 3, 5]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 9, s13Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : CapLower s13Mask s13StockWords s13Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 0, 6, 7, 8, 19]) s8Stock (by decide +kernel)
def s14Mask : Nat := 0xaa00aa00aa00aa00
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [1, 2, 4, 5]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 9, s14Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : CapLower s14Mask s14StockWords s14Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 5, 4, 3]) s8Stock (by decide +kernel)
def s15Mask : Nat := 0xaa00aa00aa00aa000000000000000000
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [1, 2, 4, 5]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 9, s15Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : CapLower s15Mask s15StockWords s15Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 5, 4, 3, 19]) s8Stock (by decide +kernel)
def s16Mask : Nat := 0xc0c0c0c0c0c0c0c00000000000000000
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 3, 4, 5]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 9, s16Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : CapLower s16Mask s16StockWords s16Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 4, 3, 19]) s8Stock (by decide +kernel)
def s17Mask : Nat := 0x55005500000000005500550000000000
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [1, 2, 4, 6]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 9, s17Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : CapLower s17Mask s17StockWords s17Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 5, 4, 3, 15, 17, 19]) s8Stock (by decide +kernel)
def s18Mask : Nat := 0x30303030000000003030303000000000
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 3, 4, 6]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 9, s18Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : CapLower s18Mask s18StockWords s18Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 4, 3, 15, 17, 19]) s8Stock (by decide +kernel)
def s19Mask : Nat := 0xaa000000aa000000aa000000aa0000
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [1, 2, 5, 6]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 9, s19Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : CapLower s19Mask s19StockWords s19Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 4, 15, 18, 19]) s8Stock (by decide +kernel)
def s20Mask : Nat := 0xc0c00000c0c00000c0c00000c0c0000
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 3, 5, 6]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 9, s20Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : CapLower s20Mask s20StockWords s20Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 2, 11, 1, 15, 18, 19]) s8Stock (by decide +kernel)
def s21Mask : Nat := 0xcccccccc00000000
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 2, 3, 4]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 11, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords [6967, 21806, 37678, 54199]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : CapLower s21Mask s21StockWords s21Goal 11 := by
  apply essentialLift (witnesses := s21Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s1Stock
  · decide +kernel
def s22Mask : Nat := 0xaaaaaaaa00000000
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [1, 2, 3, 4]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 11, s22Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : CapLower s22Mask s22StockWords s22Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 9]) s21Stock (by decide +kernel)
def s23Mask : Nat := 0xff000000ff000000
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 1, 2, 5]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 11, s23Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : CapLower s23Mask s23StockWords s23Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s21Stock (by decide +kernel)
def s24Mask : Nat := 0xcccccccc
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 2, 3, 4]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 11, s24Goal)
def s24Witnesses := unpackWitnesses s24StockWords [1807, 17807, 33679, 50071]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : CapLower s24Mask s24StockWords s24Goal 11 := by
  apply essentialLift (witnesses := s24Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s25Mask : Nat := 0xaaaaaaaa
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [1, 2, 3, 4]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 11, s25Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : CapLower s25Mask s25StockWords s25Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [0]) s24Stock (by decide +kernel)
def s26Mask : Nat := 0xff000000ff00
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 1, 2, 5]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 11, s26Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : CapLower s26Mask s26StockWords s26Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s24Stock (by decide +kernel)
def s27Mask : Nat := 0xf0f00000f0f0
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 3, 5]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 11, s27Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : CapLower s27Mask s27StockWords s27Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 0, 14]) s24Stock (by decide +kernel)
def s28Mask : Nat := 0xff00ff0000000000ff00ff0000000000
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [0, 1, 2, 4, 6]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 11, s28Goal)
def s28Witnesses := unpackWitnesses s28StockWords [5677, 22062, 38061, 54586, 71276]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : CapLower s28Mask s28StockWords s28Goal 11 := by
  apply essentialLift (witnesses := s28Witnesses) (cut := s8Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s8StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s8Stock
  · decide +kernel
def s29Mask : Nat := 0xf0f0f0f000000000f0f0f0f000000000
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 1, 3, 4, 6]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 11, s29Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : CapLower s29Mask s29StockWords s29Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 9]) s28Stock (by decide +kernel)
def s30Mask : Nat := 0xcccc0000cccc0000cccc0000cccc0000
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 2, 3, 5, 6]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 11, s30Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : CapLower s30Mask s30StockWords s30Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s28Stock (by decide +kernel)
def s31Mask : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [1, 2, 3, 5, 6]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 11, s31Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : CapLower s31Mask s31StockWords s31Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 5, 14]) s28Stock (by decide +kernel)
def s32Mask : Nat := 0xcccccccc00000000cccccccc00000000
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 2, 3, 4, 6]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 13, s32Goal)
def s32Witnesses := unpackWitnesses s32StockWords [6967, 21806, 37678, 54199, 72179]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : CapLower s32Mask s32StockWords s32Goal 13 := by
  apply essentialLift (witnesses := s32Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s1Stock
  · decide +kernel
def s33Mask : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [1, 2, 3, 4, 6]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 13, s33Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : CapLower s33Mask s33StockWords s33Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 9]) s32Stock (by decide +kernel)
def s34Mask : Nat := 0xff000000ff000000ff000000ff000000
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 1, 2, 5, 6]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 13, s34Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : CapLower s34Mask s34StockWords s34Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s32Stock (by decide +kernel)
def s35Mask : Nat := 0xf0f00000f0f00000f0f00000f0f00000
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 1, 3, 5, 6]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 13, s35Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : CapLower s35Mask s35StockWords s35Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 5, 14]) s32Stock (by decide +kernel)
def s36Mask : Nat := 0xffff000000000000ffff000000000000
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 1, 2, 3, 6]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 15, s36Goal)
def s36Cuts : List (Nat × List Nat × Nat × Nat) := []
def s36Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[51, 60, 118, 121, 54, 57, 113, 114, 116, 120, 49, 50, 115, 124, 117, 122, 55, 59, 61, 62, 53, 58, 119, 123], rfl⟩
def s36Sample : (Nat × Nat) := (0xf7e7d7874cbef9ebd9d33e7db9f27af1bf66edbaf4e6cfe3c76cfe78f9d1bb3e7c5f3c, 20)
def s36Witnesses := unpackWitnesses s36StockWords [6709, 23610, 39093, 55610, 72179]
def s36Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x198330660cc198330660cc198330660cc1983305c5b4360691d019c320e40480900f941f001 0x71ce28cd8c5a0226a0d020cb7860342f9e766c0b1e05440293e131029068481c239c109b07b4038d41a040cce45e71aa77d339e29b70cd929b792d9c46ae1b4f09a182d02a3dd49e698eb4a73a837d39b688d5426a0a0dc4866202b0e138607c283610130607820240810001f 11 5 10 5 2 5
def s36Data : (Nat → Nat × Nat) := fun i => decodeNode 4 14 0x6f2c34acf24f0910227c710181c6ce0a6c26808d42020b391ce043710cc42b109c41f106c413103c409102041f0 i
def s36Tags := dagTraceTags s36Mask 20 (dagTagBases s36StockWords 0xdb51ad08510af492f6a4940a6 0xdb1daf487918f5de76a79bfa6 20) 14 s36Data
def s36States := dagTrace s36Mask s36StockWords 14 s36Data
def s36Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 3, 2, 4, 5, 6] 0 i.val)
def s36Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 3, 2, 4, 5, 6] 0 i.val)
def s36Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 3, 0, 1, 4, 5, 6] 0 i.val)
def s36Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 3, 0, 1, 4, 5, 6] 0 i.val)
def s36Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [3, 2, 1, 0, 4, 5, 6] 0 i.val)
def s36Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [3, 2, 1, 0, 4, 5, 6] 0 i.val)
def s36MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0, 9]), s36Move0Map, s36Move0Inverse), ((moveSchedule moveStages [1, 6]), s36Move1Map, s36Move1Inverse), ((moveSchedule moveStages [2, 5]), s36Move2Map, s36Move2Inverse)]
def s36Moves := dagMoves s36MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Autos : DagMovesOK s36Mask s36Goal 128 s36Moves := dagMovesOfCheck (by decide +kernel)
def s36Check := dagCheckNode s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) 26 s36States s36Moves s36Links s36Sample s36Tags
def s36RootAt (token : Nat) : Bool :=
  let s := rootState s36StockWords 14 token
  !dagAllowedRoot s36Witnesses s.2.1 || dagLocal s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) s ||
  dagRef 26 s36States s36Moves s36Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootBlock0 : treeBlock 0 32 s36RootAt = true := by decide +kernel
theorem s36Roots : dagCheckRoots s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) s36Witnesses (dagRef 26 s36States s36Moves s36Links 0) s36StockWords 14 = true := s36RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Block0 : treeBlock 0 16 s36Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Block16 : treeBlock 16 10 s36Check = true := by decide +kernel
theorem s36Blocks : treeBlock 0 26 s36Check = true := (@treeBlock_merge 0 16 10 s36Check s36Block0 s36Block16)
theorem s36Known : Known s36Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36StockEven : CapLower s36Mask s36StockWords s36Goal 14 := by
  apply dagCapLower _ _ _ _ s36Autos _ _ _ s36Known _ s36Roots s36Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s36StockWords; decide +kernel
  · decide +kernel
  · simp only [s36Cuts, List.not_mem_nil]
    intro b h
    exact False.elim h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : CapLower s36Mask s36StockWords s36Goal 15 := antiCapEvenToOdd (fuel := 7) (p := 49) (n := 53) (by decide +kernel) (by decide +kernel) (by decide +kernel) s36StockEven
def s37Mask : Nat := 0xffffffff000000000000000000000000
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [0, 1, 2, 3, 4]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 11, s37Goal)
def s37Witnesses := unpackWitnesses s37StockWords [14707, 30963, 46188, 62060, 78323]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : CapLower s37Mask s37StockWords s37Goal 11 := by
  apply essentialLift (witnesses := s37Witnesses) (cut := s10Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s10StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s10Stock
  · decide +kernel
def s38Mask : Nat := 0xffff0000ffff00000000000000000000
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [0, 1, 2, 3, 5]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 11, s38Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : CapLower s38Mask s38StockWords s38Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s37Stock (by decide +kernel)
def s39Mask : Nat := 0xff00ff00ff00ff000000000000000000
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 1, 2, 4, 5]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 11, s39Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : CapLower s39Mask s39StockWords s39Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [7, 13]) s37Stock (by decide +kernel)
def s40Mask : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 1, 3, 4, 5]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 11, s40Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : CapLower s40Mask s40StockWords s40Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [3, 0, 11, 9]) s37Stock (by decide +kernel)
def s41Mask : Nat := 0xcccccccccccccccc0000000000000000
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 2, 3, 4, 5]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 11, s41Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : CapLower s41Mask s41StockWords s41Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 8, 12]) s37Stock (by decide +kernel)
def s42Mask : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [1, 2, 3, 4, 5]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 11, s42Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : CapLower s42Mask s42StockWords s42Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 5, 7, 2, 6]) s37Stock (by decide +kernel)
def s43Mask : Nat := 0xcccccccc00000000cccccccc
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [0, 2, 3, 4, 6]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 13, s43Goal)
def s43Witnesses := unpackWitnesses s43StockWords [1807, 17807, 33679, 50071, 68051]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : CapLower s43Mask s43StockWords s43Goal 13 := by
  apply essentialLift (witnesses := s43Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s44Mask : Nat := 0xaaaaaaaa00000000aaaaaaaa
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [1, 2, 3, 4, 6]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 13, s44Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : CapLower s44Mask s44StockWords s44Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [0]) s43Stock (by decide +kernel)
def s45Mask : Nat := 0xff000000ff000000ff000000ff00
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [0, 1, 2, 5, 6]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 13, s45Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : CapLower s45Mask s45StockWords s45Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s43Stock (by decide +kernel)
def s46Mask : Nat := 0xf0f00000f0f00000f0f00000f0f0
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [0, 1, 3, 5, 6]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 13, s46Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : CapLower s46Mask s46StockWords s46Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 0, 14]) s43Stock (by decide +kernel)
def s47Mask : Nat := 0xff00ff00ff00ff00
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [0, 1, 2, 4, 5]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 15, s47Goal)
def s47Cuts : List (Nat × List Nat × Nat × Nat) := [s26Fact, s2Fact, s23Fact, s14Fact, s8Fact]
def s47Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[43, 30, 29, 57, 60, 11, 13, 14, 26, 42, 44, 25, 27, 15, 46, 61, 31, 45, 58, 59, 62, 47, 63, 27], rfl⟩
def s47Sample : (Nat × Nat) := (0x76addb974e5d1a5ab172a362de9d366878b3665ebc5cb170e74a9eb9, 16)
def s47Witnesses := unpackWitnesses s47StockWords [1807, 18063, 34191, 50587, 67245]
def s47Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x60c182950a108781 0xece18d47ce18d49ce28f353550d430cc80f102001f 7 3 10 3 1 3
def s47Data : (Nat → Nat × Nat) := fun i => decodeNode 2 12 0xce23523553510cd03d02107c i
def s47Tags := dagTraceTags s47Mask 16 (dagTagBases s47StockWords 0xec1b71b1091c96c6e361 0xfd1ff3b30d5df6eecbf1 16) 14 s47Data
def s47States := dagTrace s47Mask s47StockWords 14 s47Data
def s47Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 1, 2, 3, 4, 0, 6] 0 i.val)
def s47Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 1, 2, 3, 4, 0, 6] 0 i.val)
def s47MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [4]), s47Move0Map, s47Move0Inverse)]
def s47Moves := dagMoves s47MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Autos : DagMovesOK s47Mask s47Goal 128 s47Moves := dagMovesOfCheck (by decide +kernel)
def s47Check := dagCheckNode s47Mask s47Goal s47Chart (dagKnownCloses s47Goal s47Cuts) 8 s47States s47Moves s47Links s47Sample s47Tags
def s47RootAt (token : Nat) : Bool :=
  let s := rootState s47StockWords 14 token
  !dagAllowedRoot s47Witnesses s.2.1 || dagLocal s47Mask s47Goal s47Chart (dagKnownCloses s47Goal s47Cuts) s ||
  dagRef 8 s47States s47Moves s47Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RootBlock0 : treeBlock 0 32 s47RootAt = true := by decide +kernel
theorem s47Roots : dagCheckRoots s47Mask s47Goal s47Chart (dagKnownCloses s47Goal s47Cuts) s47Witnesses (dagRef 8 s47States s47Moves s47Links 0) s47StockWords 14 = true := s47RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Block0 : treeBlock 0 8 s47Check = true := by decide +kernel
theorem s47Blocks : treeBlock 0 8 s47Check = true := s47Block0
theorem s47Known : Known s47Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s14Stock) s23Stock) s2Stock) s26Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47StockEven : CapLower s47Mask s47StockWords s47Goal 14 := by
  apply dagCapLower _ _ _ _ s47Autos _ _ _ s47Known _ s47Roots s47Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s47StockWords; decide +kernel
  · decide +kernel
  · simp only [s47Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : CapLower s47Mask s47StockWords s47Goal 15 := antiCapEvenToOdd (fuel := 7) (p := 11) (n := 15) (by decide +kernel) (by decide +kernel) (by decide +kernel) s47StockEven
def s48Mask : Nat := 0xf0f0f0f0f0f0f0f0
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [0, 1, 3, 4, 5]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48StockWords, 15, s48Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : CapLower s48Mask s48StockWords s48Goal 15 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 9]) s47Stock (by decide +kernel)
def s49Mask : Nat := 0xcccccccccccccccc
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [0, 2, 3, 4, 5]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 15, s49Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : CapLower s49Mask s49StockWords s49Goal 15 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s47Stock (by decide +kernel)
def s50Mask : Nat := 0xaaaaaaaaaaaaaaaa
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [1, 2, 3, 4, 5]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 15, s50Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : CapLower s50Mask s50StockWords s50Goal 15 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 5, 14]) s47Stock (by decide +kernel)
def s51Mask : Nat := 0xffffffff00000000
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [0, 1, 2, 3, 4]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51StockWords, 13, s51Goal)
def s51Witnesses := unpackWitnesses s51StockWords [5677, 22062, 38061, 53933, 70325]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : CapLower s51Mask s51StockWords s51Goal 13 := by
  apply essentialLift (witnesses := s51Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s1Stock
  · decide +kernel
def s52Mask : Nat := 0xffff0000ffff0000
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [0, 1, 2, 3, 5]
def s52Fact : (Nat × List Nat × Nat × Nat) := (s52Mask, s52StockWords, 13, s52Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : CapLower s52Mask s52StockWords s52Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s51Stock (by decide +kernel)
def s53Mask : Nat := 0x33333333000000003333333300000000
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [0, 2, 3, 4, 6]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53StockWords, 11, s53Goal)
def s53Witnesses := unpackWitnesses s53StockWords [5677, 21677, 37549, 53941, 71276]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : CapLower s53Mask s53StockWords s53Goal 11 := by
  apply essentialLift (witnesses := s53Witnesses) (cut := s18Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s18StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s18Stock
  · decide +kernel
def s54Mask : Nat := 0x55555555000000005555555500000000
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54StockWords : List Nat := projectDAGStock s54Mask sBase [1, 2, 3, 4, 6]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54StockWords, 11, s54Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : CapLower s54Mask s54StockWords s54Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 9]) s53Stock (by decide +kernel)
def s55Mask : Nat := 0xff000000ff000000ff000000ff0000
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55StockWords : List Nat := projectDAGStock s55Mask sBase [0, 1, 2, 5, 6]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55StockWords, 11, s55Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : CapLower s55Mask s55StockWords s55Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s53Stock (by decide +kernel)
def s56Mask : Nat := 0xf0f00000f0f00000f0f00000f0f0000
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56StockWords : List Nat := projectDAGStock s56Mask sBase [0, 1, 3, 5, 6]
def s56Fact : (Nat × List Nat × Nat × Nat) := (s56Mask, s56StockWords, 11, s56Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : CapLower s56Mask s56StockWords s56Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 5, 14]) s53Stock (by decide +kernel)
def s57Mask : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
abbrev s57Goal : Nat := sGoal &&& s57Mask
abbrev s57StockWords : List Nat := projectDAGStock s57Mask sBase [1, 2, 4, 5, 6]
def s57Fact : (Nat × List Nat × Nat × Nat) := (s57Mask, s57StockWords, 11, s57Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : CapLower s57Mask s57StockWords s57Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 2, 1, 11, 10, 16, 18]) s53Stock (by decide +kernel)
def s58Mask : Nat := 0x55005500550055005500550055005500
abbrev s58Goal : Nat := sGoal &&& s58Mask
abbrev s58StockWords : List Nat := projectDAGStock s58Mask sBase [1, 2, 4, 5, 6]
def s58Fact : (Nat × List Nat × Nat × Nat) := (s58Mask, s58StockWords, 11, s58Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : CapLower s58Mask s58StockWords s58Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 9, 11]) s53Stock (by decide +kernel)
def s59Mask : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
abbrev s59Goal : Nat := sGoal &&& s59Mask
abbrev s59StockWords : List Nat := projectDAGStock s59Mask sBase [0, 3, 4, 5, 6]
def s59Fact : (Nat × List Nat × Nat × Nat) := (s59Mask, s59StockWords, 11, s59Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : CapLower s59Mask s59StockWords s59Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 11, 10, 16, 18]) s53Stock (by decide +kernel)
def s60Mask : Nat := 0x30303030303030303030303030303030
abbrev s60Goal : Nat := sGoal &&& s60Mask
abbrev s60StockWords : List Nat := projectDAGStock s60Mask sBase [0, 3, 4, 5, 6]
def s60Fact : (Nat × List Nat × Nat × Nat) := (s60Mask, s60StockWords, 11, s60Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : CapLower s60Mask s60StockWords s60Goal 11 := dagShiftLower (width := 128) (moveSchedule moveStages [11]) s53Stock (by decide +kernel)
def s61Mask : Nat := 0xffffffff
abbrev s61Goal : Nat := sGoal &&& s61Mask
abbrev s61StockWords : List Nat := projectDAGStock s61Mask sBase [0, 1, 2, 3, 4]
def s61Fact : (Nat × List Nat × Nat × Nat) := (s61Mask, s61StockWords, 13, s61Goal)
def s61Witnesses := unpackWitnesses s61StockWords [1807, 18063, 34191, 50063, 66455]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : CapLower s61Mask s61StockWords s61Goal 13 := by
  apply essentialLift (witnesses := s61Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s62Mask : Nat := 0xffff0000ffff
abbrev s62Goal : Nat := sGoal &&& s62Mask
abbrev s62StockWords : List Nat := projectDAGStock s62Mask sBase [0, 1, 2, 3, 5]
def s62Fact : (Nat × List Nat × Nat × Nat) := (s62Mask, s62StockWords, 13, s62Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : CapLower s62Mask s62StockWords s62Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s61Stock (by decide +kernel)
def s63Mask : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
abbrev s63Goal : Nat := sGoal &&& s63Mask
abbrev s63StockWords : List Nat := projectDAGStock s63Mask sBase [0, 1, 2, 4, 5, 6]
def s63Fact : (Nat × List Nat × Nat × Nat) := (s63Mask, s63StockWords, 17, s63Goal)
def s63Witnesses := unpackWitnesses s63StockWords [1807, 18063, 34191, 50587, 67245, 87660]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : CapLower s63Mask s63StockWords s63Goal 17 := by
  apply essentialLift (witnesses := s63Witnesses) (cut := s47Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s47StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s47Stock
  · decide +kernel
def s64Mask : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
abbrev s64Goal : Nat := sGoal &&& s64Mask
abbrev s64StockWords : List Nat := projectDAGStock s64Mask sBase [0, 1, 3, 4, 5, 6]
def s64Fact : (Nat × List Nat × Nat × Nat) := (s64Mask, s64StockWords, 17, s64Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : CapLower s64Mask s64StockWords s64Goal 17 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 9]) s63Stock (by decide +kernel)
def s65Mask : Nat := 0xcccccccccccccccccccccccccccccccc
abbrev s65Goal : Nat := sGoal &&& s65Mask
abbrev s65StockWords : List Nat := projectDAGStock s65Mask sBase [0, 2, 3, 4, 5, 6]
def s65Fact : (Nat × List Nat × Nat × Nat) := (s65Mask, s65StockWords, 17, s65Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : CapLower s65Mask s65StockWords s65Goal 17 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s63Stock (by decide +kernel)
def s66Mask : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
abbrev s66Goal : Nat := sGoal &&& s66Mask
abbrev s66StockWords : List Nat := projectDAGStock s66Mask sBase [1, 2, 3, 4, 5, 6]
def s66Fact : (Nat × List Nat × Nat × Nat) := (s66Mask, s66StockWords, 17, s66Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Stock : CapLower s66Mask s66StockWords s66Goal 17 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 5, 14]) s63Stock (by decide +kernel)
def s67Mask : Nat := 0xffffffff00000000ffffffff00000000
abbrev s67Goal : Nat := sGoal &&& s67Mask
abbrev s67StockWords : List Nat := projectDAGStock s67Mask sBase [0, 1, 2, 3, 4, 6]
def s67Fact : (Nat × List Nat × Nat × Nat) := (s67Mask, s67StockWords, 19, s67Goal)
def s67Cuts : List (Nat × List Nat × Nat × Nat) := [s36Fact, s51Fact, s33Fact, s32Fact, s54Fact, s29Fact, s22Fact, s5Fact, s37Fact, s17Fact, s18Fact, s21Fact, s28Fact, s9Fact, s53Fact, s8Fact]
def s67Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[60, 44, 51, 118, 121, 103, 107, 39, 43, 54, 57, 101, 55, 59, 119, 123, 47, 111, 61, 62, 45, 115, 46, 109], rfl⟩
def s67Sample : (Nat × Nat) := (0x7ecd7e776cfe74f5cb76b5fafe3ce78d726dd9fe78ebd1bb3ebe572a76e5ab4fdd9eb974ab9f15cb3af1dda9d32db956ace6cdaa5e7cbd78d8b3deb, 34)
def s67Witnesses := unpackWitnesses s67StockWords [5677, 22062, 38061, 53933, 70325, 87660]
def s67Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xec3b0ec3b0ec3b0ec3b0e87a0e4790e4363d8351d0731c8711c4310c06d3a8ea091a04621625090407c01 0x1003c3ece0fc04b89b0e1a03c430f1a03a430e9a0389b0e26cacce0ca732c9b0da89aa9b0d04833342bb382e9b0c1a0983506008a8ce0ba721e39458d42d010aa83289b49a6c9a68088e714350902b229b0804c1e9b0704c1a9b061a71668451a01301242838a9b6226c1070c39ab0c69c29a10868210e78636e08d40609c101b02020003f 10 4 11 6 1 4
def s67Data : (Nat → Nat × Nat) := fun i => decodeNode 5 16 0x79980943411340f4d8b512909099a0734074e46808550654da54d8505654d8409844d8309834d8234e23422340280813861356134e13421340104e10361010107e0 i
def s67Tags := dagTraceTags s67Mask 34 (dagTagBases s67StockWords 0x5eba25a36e47bd52c07139a91d45a188d2eee528ca79a9a54b1 0x1dba25abee67bf53dff71baf1f5dfdced2eee5aecb78a3b54f9 34) 18 s67Data
def s67States := dagTrace s67Mask s67StockWords 18 s67Data
def s67Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 3, 2, 4, 5, 6] 0 i.val)
def s67Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 3, 2, 4, 5, 6] 0 i.val)
def s67MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0, 9]), s67Move0Map, s67Move0Inverse)]
def s67Moves := dagMoves s67MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Autos : DagMovesOK s67Mask s67Goal 128 s67Moves := dagMovesOfCheck (by decide +kernel)
def s67Check := dagCheckNode s67Mask s67Goal s67Chart (dagKnownCloses s67Goal s67Cuts) 33 s67States s67Moves s67Links s67Sample s67Tags
def s67RootAt (token : Nat) : Bool :=
  let s := rootState s67StockWords 18 token
  !dagAllowedRoot s67Witnesses s.2.1 || dagLocal s67Mask s67Goal s67Chart (dagKnownCloses s67Goal s67Cuts) s ||
  dagRef 33 s67States s67Moves s67Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67RootBlock0 : treeBlock 0 32 s67RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67RootBlock32 : treeBlock 32 32 s67RootAt = true := by decide +kernel
theorem s67Roots : dagCheckRoots s67Mask s67Goal s67Chart (dagKnownCloses s67Goal s67Cuts) s67Witnesses (dagRef 33 s67States s67Moves s67Links 0) s67StockWords 18 = true := (@treeBlock_merge 0 32 32 s67RootAt s67RootBlock0 s67RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Block0 : treeBlock 0 16 s67Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Block16 : treeBlock 16 16 s67Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Block32 : treeBlock 32 1 s67Check = true := by decide +kernel
theorem s67Blocks : treeBlock 0 33 s67Check = true := (@treeBlock_merge 0 16 17 s67Check s67Block0 (@treeBlock_merge 16 16 1 s67Check s67Block16 s67Block32))
theorem s67Known : Known s67Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s53Stock) s9Stock) s28Stock) s21Stock) s18Stock) s17Stock) s37Stock) s5Stock) s22Stock) s29Stock) s54Stock) s32Stock) s33Stock) s51Stock) s36Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67StockEven : CapLower s67Mask s67StockWords s67Goal 18 := by
  apply dagCapLower _ _ _ _ s67Autos _ _ _ s67Known _ s67Roots s67Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s67StockWords; decide +kernel
  · decide +kernel
  · simp only [s67Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Stock : CapLower s67Mask s67StockWords s67Goal 19 := antiCapEvenToOdd (fuel := 9) (p := 37) (n := 45) (by decide +kernel) (by decide +kernel) (by decide +kernel) s67StockEven
def s68Mask : Nat := 0xffff0000ffff0000ffff0000ffff0000
abbrev s68Goal : Nat := sGoal &&& s68Mask
abbrev s68StockWords : List Nat := projectDAGStock s68Mask sBase [0, 1, 2, 3, 5, 6]
def s68Fact : (Nat × List Nat × Nat × Nat) := (s68Mask, s68StockWords, 19, s68Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68Stock : CapLower s68Mask s68StockWords s68Goal 19 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s67Stock (by decide +kernel)
def s69Mask : Nat := 0xffffffffffffffff0000000000000000
abbrev s69Goal : Nat := sGoal &&& s69Mask
abbrev s69StockWords : List Nat := projectDAGStock s69Mask sBase [0, 1, 2, 3, 4, 5]
def s69Fact : (Nat × List Nat × Nat × Nat) := (s69Mask, s69StockWords, 17, s69Goal)
def s69Cuts : List (Nat × List Nat × Nat × Nat) := [s37Fact, s38Fact, s39Fact, s40Fact, s41Fact, s15Fact, s11Fact, s42Fact, s16Fact, s13Fact, s12Fact, s10Fact]
def s69Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[93, 94, 103, 107, 118, 121, 71, 75, 77, 78, 85, 90, 79, 95, 87, 91, 111, 119, 123, 125, 126, 117, 122, 109], rfl⟩
def s69Sample : (Nat × Nat) := (0x2ddeebda7cef56abc7f9d376af5e3d729f1f9f1b76bae59f2faf4eb57af19f3774edd9bd6a, 21)
def s69Witnesses := unpackWitnesses s69StockWords [10063, 26319, 42447, 58319, 74195, 91756]
def s69Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x4c261309840c3e01 0x18ce0534020d4e60236cfd9671d27fc536546fe234f09a06879a639d11a850330c0d8403c1010003f 9 4 11 3 3 4
def s69Data : (Nat → Nat × Nat) := fun i => decodeNode 2 11 0x3413520da0f4108fc i
def s69Tags := dagTraceTags s69Mask 21 (dagTagBases s69StockWords 0x11eaa7ab670b3146f625bbeb50e10db8 0x15eaefbb771b7d47b727faefd1fd0ff8 21) 16 s69Data
def s69States := dagTrace s69Mask s69StockWords 16 s69Data
def s69Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 4, 2, 5, 1, 3, 6] 0 i.val)
def s69Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 4, 2, 5, 1, 3, 6] 0 i.val)
def s69Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 3, 2, 4, 5, 6] 0 i.val)
def s69Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 3, 2, 4, 5, 6] 0 i.val)
def s69Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 1, 5, 3, 0, 2, 6] 0 i.val)
def s69Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 1, 5, 3, 0, 2, 6] 0 i.val)
def s69Move3Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 3, 0, 1, 5, 4, 6] 0 i.val)
def s69Move3Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 3, 0, 1, 5, 4, 6] 0 i.val)
def s69Move4Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 5, 0, 4, 3, 1, 6] 0 i.val)
def s69Move4Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 5, 0, 4, 3, 1, 6] 0 i.val)
def s69Move5Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [3, 2, 1, 0, 5, 4, 6] 0 i.val)
def s69Move5Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [3, 2, 1, 0, 5, 4, 6] 0 i.val)
def s69Move6Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 3, 4, 1, 2, 0, 6] 0 i.val)
def s69Move6Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 3, 4, 1, 2, 0, 6] 0 i.val)
def s69MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [7, 13]), s69Move0Map, s69Move0Inverse), ((moveSchedule moveStages [0, 9]), s69Move1Map, s69Move1Inverse), ((moveSchedule moveStages [3, 11]), s69Move2Map, s69Move2Inverse), ((moveSchedule moveStages [1, 6, 14]), s69Move3Map, s69Move3Inverse), ((moveSchedule moveStages [1, 8, 12]), s69Move4Map, s69Move4Inverse), ((moveSchedule moveStages [2, 5, 14]), s69Move5Map, s69Move5Inverse), ((moveSchedule moveStages [4, 6, 10]), s69Move6Map, s69Move6Inverse)]
def s69Moves := dagMoves s69MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Autos : DagMovesOK s69Mask s69Goal 128 s69Moves := dagMovesOfCheck (by decide +kernel)
def s69Check := dagCheckNode s69Mask s69Goal s69Chart (dagKnownCloses s69Goal s69Cuts) 6 s69States s69Moves s69Links s69Sample s69Tags
def s69RootAt (token : Nat) : Bool :=
  let s := rootState s69StockWords 16 token
  !dagAllowedRoot s69Witnesses s.2.1 || dagLocal s69Mask s69Goal s69Chart (dagKnownCloses s69Goal s69Cuts) s ||
  dagRef 6 s69States s69Moves s69Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RootBlock0 : treeBlock 0 32 s69RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69RootBlock32 : treeBlock 32 32 s69RootAt = true := by decide +kernel
theorem s69Roots : dagCheckRoots s69Mask s69Goal s69Chart (dagKnownCloses s69Goal s69Cuts) s69Witnesses (dagRef 6 s69States s69Moves s69Links 0) s69StockWords 16 = true := (@treeBlock_merge 0 32 32 s69RootAt s69RootBlock0 s69RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Block0 : treeBlock 0 6 s69Check = true := by decide +kernel
theorem s69Blocks : treeBlock 0 6 s69Check = true := s69Block0
theorem s69Known : Known s69Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock) s12Stock) s13Stock) s16Stock) s42Stock) s11Stock) s15Stock) s41Stock) s40Stock) s39Stock) s38Stock) s37Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69StockEven : CapLower s69Mask s69StockWords s69Goal 16 := by
  apply dagCapLower _ _ _ _ s69Autos _ _ _ s69Known _ s69Roots s69Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s69StockWords; decide +kernel
  · decide +kernel
  · simp only [s69Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Stock : CapLower s69Mask s69StockWords s69Goal 17 := antiCapEvenToOdd (fuel := 8) (p := 67) (n := 83) (by decide +kernel) (by decide +kernel) (by decide +kernel) s69StockEven
def s70Mask : Nat := 0xffffffff00000000ffffffff
abbrev s70Goal : Nat := sGoal &&& s70Mask
abbrev s70StockWords : List Nat := projectDAGStock s70Mask sBase [0, 1, 2, 3, 4, 6]
def s70Fact : (Nat × List Nat × Nat × Nat) := (s70Mask, s70StockWords, 15, s70Goal)
def s70Witnesses := unpackWitnesses s70StockWords [1807, 18063, 34191, 50063, 66455, 84435]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Stock : CapLower s70Mask s70StockWords s70Goal 15 := by
  apply essentialLift (witnesses := s70Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s0Stock
  · decide +kernel
def s71Mask : Nat := 0xffff0000ffff0000ffff0000ffff
abbrev s71Goal : Nat := sGoal &&& s71Mask
abbrev s71StockWords : List Nat := projectDAGStock s71Mask sBase [0, 1, 2, 3, 5, 6]
def s71Fact : (Nat × List Nat × Nat × Nat) := (s71Mask, s71StockWords, 15, s71Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71Stock : CapLower s71Mask s71StockWords s71Goal 15 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s70Stock (by decide +kernel)
def s72Mask : Nat := 0xffffffffffffffff
abbrev s72Goal : Nat := sGoal &&& s72Mask
abbrev s72StockWords : List Nat := projectDAGStock s72Mask sBase [0, 1, 2, 3, 4, 5]
def s72Fact : (Nat × List Nat × Nat × Nat) := (s72Mask, s72StockWords, 19, s72Goal)
def s72Cuts : List (Nat × List Nat × Nat × Nat) := [s47Fact, s50Fact, s49Fact, s48Fact, s62Fact, s61Fact, s52Fact]
def s72Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[29, 30, 39, 43, 51, 54, 57, 60, 7, 11, 13, 14, 15, 55, 59, 61, 62, 31, 47, 23, 27, 45, 46, 63], rfl⟩
def s72Sample : (Nat × Nat) := (0x7468b871e1dbb35ca8b956ad16ac1e2cd9a74e1d2a6a556a574c9eb95c39aa57af078d, 20)
def s72Witnesses := unpackWitnesses s72StockWords [1807, 18063, 34191, 50063, 66455, 83629]
def s72Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x834c1 0x5012c042ce003f 5 2 11 2 1 2
def s72Data : (Nat → Nat × Nat) := fun i => decodeNode 2 13 0x40499c20fc i
def s72Tags := dagTraceTags s72Mask 20 (dagTagBases s72StockWords 0x1b376966b289f1b670cff8d28748d5 0x9b3fed67b6a9f7b7f8dffcf2977cd7 20) 18 s72Data
def s72States := dagTrace s72Mask s72StockWords 18 s72Data
def s72Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 3, 0, 1, 5, 4, 6] 0 i.val)
def s72Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 3, 0, 1, 5, 4, 6] 0 i.val)
def s72MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [1, 6, 14]), s72Move0Map, s72Move0Inverse)]
def s72Moves := dagMoves s72MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Autos : DagMovesOK s72Mask s72Goal 128 s72Moves := dagMovesOfCheck (by decide +kernel)
def s72Check := dagCheckNode s72Mask s72Goal s72Chart (dagKnownCloses s72Goal s72Cuts) 3 s72States s72Moves s72Links s72Sample s72Tags
def s72RootAt (token : Nat) : Bool :=
  let s := rootState s72StockWords 18 token
  !dagAllowedRoot s72Witnesses s.2.1 || dagLocal s72Mask s72Goal s72Chart (dagKnownCloses s72Goal s72Cuts) s ||
  dagRef 3 s72States s72Moves s72Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72RootBlock0 : treeBlock 0 32 s72RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72RootBlock32 : treeBlock 32 32 s72RootAt = true := by decide +kernel
theorem s72Roots : dagCheckRoots s72Mask s72Goal s72Chart (dagKnownCloses s72Goal s72Cuts) s72Witnesses (dagRef 3 s72States s72Moves s72Links 0) s72StockWords 18 = true := (@treeBlock_merge 0 32 32 s72RootAt s72RootBlock0 s72RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Block0 : treeBlock 0 3 s72Check = true := by decide +kernel
theorem s72Blocks : treeBlock 0 3 s72Check = true := s72Block0
theorem s72Known : Known s72Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s52Stock) s61Stock) s62Stock) s48Stock) s49Stock) s50Stock) s47Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72StockEven : CapLower s72Mask s72StockWords s72Goal 18 := by
  apply dagCapLower _ _ _ _ s72Autos _ _ _ s72Known _ s72Roots s72Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s72StockWords; decide +kernel
  · decide +kernel
  · simp only [s72Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Stock : CapLower s72Mask s72StockWords s72Goal 19 := antiCapEvenToOdd (fuel := 9) (p := 7) (n := 15) (by decide +kernel) (by decide +kernel) (by decide +kernel) s72StockEven
def s73Mask : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
abbrev s73Goal : Nat := sGoal &&& s73Mask
abbrev s73StockWords : List Nat := projectDAGStock s73Mask sBase [0, 1, 2, 4, 5, 6]
def s73Fact : (Nat × List Nat × Nat × Nat) := (s73Mask, s73StockWords, 13, s73Goal)
def s73Witnesses := unpackWitnesses s73StockWords [2839, 19095, 35223, 50071, 68277, 84435]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73Stock : CapLower s73Mask s73StockWords s73Goal 13 := by
  apply essentialLift (witnesses := s73Witnesses) (cut := s19Mask)
  · unfold properWord; decide +kernel
  · unfold Masked; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (old := s19StockWords) (by decide +kernel)
  · exact capLowerEq rfl rfl (by decide +kernel) s19Stock
  · decide +kernel
def s74Mask : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
abbrev s74Goal : Nat := sGoal &&& s74Mask
abbrev s74StockWords : List Nat := projectDAGStock s74Mask sBase [0, 1, 3, 4, 5, 6]
def s74Fact : (Nat × List Nat × Nat × Nat) := (s74Mask, s74StockWords, 13, s74Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Stock : CapLower s74Mask s74StockWords s74Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 9]) s73Stock (by decide +kernel)
def s75Mask : Nat := 0x33333333333333333333333333333333
abbrev s75Goal : Nat := sGoal &&& s75Mask
abbrev s75StockWords : List Nat := projectDAGStock s75Mask sBase [0, 2, 3, 4, 5, 6]
def s75Fact : (Nat × List Nat × Nat × Nat) := (s75Mask, s75StockWords, 13, s75Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75Stock : CapLower s75Mask s75StockWords s75Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [1, 6, 14]) s73Stock (by decide +kernel)
def s76Mask : Nat := 0x55555555555555555555555555555555
abbrev s76Goal : Nat := sGoal &&& s76Mask
abbrev s76StockWords : List Nat := projectDAGStock s76Mask sBase [1, 2, 3, 4, 5, 6]
def s76Fact : (Nat × List Nat × Nat × Nat) := (s76Mask, s76StockWords, 13, s76Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Stock : CapLower s76Mask s76StockWords s76Goal 13 := dagShiftLower (width := 128) (moveSchedule moveStages [2, 5, 14]) s73Stock (by decide +kernel)
def s77Mask : Nat := 0xffffffffffffffffffffffffffffffff
abbrev s77Goal : Nat := sGoal &&& s77Mask
abbrev s77StockWords : List Nat := projectDAGStock s77Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s77Cuts : List (Nat × List Nat × Nat × Nat) := [s72Fact, s68Fact, s66Fact, s67Fact, s65Fact, s69Fact, s64Fact, s63Fact, s71Fact, s76Fact, s4Fact, s44Fact, s46Fact, s45Fact, s70Fact, s74Fact, s57Fact, s58Fact, s6Fact, s47Fact, s48Fact, s73Fact, s43Fact, s50Fact, s75Fact, s49Fact, s54Fact, s19Fact, s59Fact, s62Fact, s56Fact, s25Fact, s61Fact, s15Fact, s1Fact, s55Fact, s60Fact, s27Fact, s20Fact, s26Fact, s17Fact, s36Fact, s53Fact, s33Fact, s34Fact, s35Fact, s32Fact, s16Fact, s24Fact, s3Fact, s18Fact, s41Fact, s39Fact, s31Fact, s30Fact, s5Fact, s37Fact, s40Fact, s52Fact, s7Fact]
def s77Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[51, 60, 19, 44, 93, 94, 103, 107, 118, 121, 29, 30, 61, 62, 31, 125, 126, 95, 119, 123, 111, 115, 124, 23], rfl⟩
def s77Sample : (Nat × Nat) := (0x7ef27dd7dd96e5af9e7e76a57f763f78b939f2faf67cf2ddeffdbd767be5d1a3e7baf1fbe6bddf5e3af474f1d2ae78ddb9f9d0b96e6cf64c2e576e9f8f1bb32e1d6ac364dd385a94d9a5caa7cdf56968d6ac7664f5a9ab4e7c878b6a969d1eb55d32f9e27ce5cb27c7a64edcb7c7b62c, 64)
def s77Witnesses := unpackWitnesses s77StockWords [1807, 18063, 34191, 50063, 66455, 83629, 100819]
def s77Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x30100c04030100c040300c1c02070080bff0eff81bfd06ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bfd02ff40bf912fe40bf902fe40bf902fe40bf902fe40bf902fe40bf902fe40bf902fe40bf902fe40bf902fdc2bf606fd02bf20afc80bf202fc80bf202fc80bee12fb80bee02fb80bee02fb80bee02fb80bee02fb80bee02fb80bee02fb80bee02fb80bee02fb41bed02fb40bed02fb40bed02fb40beb0afac0beb02fac0beb02fac0beb02fac0beb02fac0beb02fa81bea02fa02be706f942be016f800be002f800bdf06f781bdd06f740bdd02f740bdd02f740bdd02f740bdb0af6c0bdb02f6c0bdb02f6c0bdb02f6c0bdb02f681bd80af543bd30af4c0bd302f4c0bd302f481bd106f440bd102f440bd102f440bd102f440bcf0af2c4bcb02f2c0bcb02f1c4bc702f1c0bc702f1c0bc702f142bc502f140bc502f140bc502f140bc502f140bc502f0c2bc00ef000bc002f000bc002f000bc002f000bc002f000bc002f000bc002f000bc002f000bc002efc1bbd0aef40bbd02ef40bbd02ef40bbc06ee82bba02ee80bba02ee80bba02ee80bb80aed43bb502ed40bb502ed40bb502ed40bb502ed40bb502ed40bb502ed40bb502ed40bb502ed40bb502ed40bb406ecc1bb302ecc0bb302ecc0bb302ecc0bb206ec80bb202ec80bb202ebc3bac0eea43ba902ea40ba512e940ba502e940ba502e940ba502e940ba502e940ba502e940ba502e940ba502e901ba402e900ba402e8c1ba206e841ba102e840ba102e840ba102e840ba102e840b9e0ee684b9a02e584b9602e580b9212e480b9202e480b9202e480b9202e480b9202e480b9202e480b9202e480b9202e480b9202e480b9202e480b9202e480b9202e480b9202e480b9202e480b9202e480b9202e441b9006e400b8f06e3c0b8c0ee300b8b06e281b8906e240b860ee180b8602e102b820ae080b8202e080b8202e080b8202e080b8202e080b8202e080b8202e080b8106e040b8102e040b8006e000b8002e000b8002e000b8002e000b7e0adf02b790ede40b7902de40b760edd80b7602dd80b7602dd80b7602dd80b7602dd80b7602dd80b7602dd80b7602dd80b7602dd80b7602dd80b7602dd80b7602dd80b7602dd80b7602dd80b7602dd80b7602dd80b7602dd80b7602db88b6e02db02b6812d904b620ad7c3b5a16d641b570ad542b530ad4c0b5302d4c0b5302d4c0b5302d4c0b5302d442b5102d440b5102d440b5006d400b5002d400b4f06d3c0b4f02d342b4d02d2c2b490ad240b470ad142b4406d082b3e12cd0ab3402ccc1b3302cc81b3106cbc2b2e06cac3b2a06ca80b2906c983b240ac8c1b2206c880b2202c880b2202c60ab1802c600b1316c4c0b1302c4c0b100ec400b0e0ac380b0232bfc3afc0ebdc5af312bc42af006bb82aec0abac1aea06ba80ae906ba40ae902ba01ae802ba00ae802b943ae406b882ae00ab704adc02b5c5ad702b5c0ad50ab540ad406b482ad106b440ad102b440acc16b00cac002afc1abf02afc0abd0aaec2ab90aae40ab902ad44ab112ac01aa52ea901aa306a8c0aa302a842a9e0ea780a9e02a3cfa8f02a3c0a8b12a2c0a8b02a281a8906a240a7e2e9ec3a790a9e01a711e9bc2a6e069ac3a6b029a42a69029a01a670699c0a660698c3a600e9743a5d029740a5c069700a5c029700a5c0296c1a52269480a4e129380a4d069340a4d029283a46129180a450690c2a410a9040a41029040a3e0e8f41a361e8d02a34028c82a300a8a86a241a8747a1d0286c2a1b028681a19068640a18068600a150e8540a140684c1a100e83c1a0c0e8300a0c028300a0b068242a08068182a06028045a00067e479f9027dc29f6067c849f2027c419f1027c019ea1a7a809ea027a419e70a79c09e70279c09e70279429e30a78429dd1277019d81276009d80275829d50675019d30673859cd0673019cb0671469c11270409bf0a6fc09bf026f819be026f809bc0a6f009bb066ec09bb026ec09bb026e429b8066d439b5026d019b0126c009b0026b829ad066ac29ab026ac09ab026ac09aa066a419a9026a019a50e684499e0e674199b0a66819990665c298e26634198a0e608898106600197f065f81976225d029710e5bc296b12580b95f06574295a0e568095a0256809590656019580255c19550a53c69491a4ece937124d429320e4bc392a164a419270a47c891d0a47019161a450291306444290f0a428590a02400a8fe0a3e848f80a3d438f30a3bc48ed0a3b408ed023ac28e22638808e20238028dd0e36448d51235018d20a33458c9122f4c8ba0e2e028b60a2d808b40a2c828b00a2b438ac0629868a116284089f0a2742899122583891162440885321fc687f021f0387b061ec08780e1d43875021d408720e1c02870021c0086e0a1b8086e021b8086e021b0286c0219088620a17c385c0e16c185b02164285902164085902164085416128a845161044840060fc183b120dc482b320a81829060a4082416068a8180a05c181216044180f0a034280b0a02c08090a02408070a00c47fa25fc497ef09fb817ee01f9887e505f9017db25f6817d70df5427d501f28b7bf2def427bb09ee817b70decc47b205ea887a905e9c27a311e8817a105e74479b09e68179809e58279115e30578325dec877519db0975e39d68475125d38374039ce4772d31ca4472709c94272309c80371f05c7c071b11c64271511c48371009c38270d05c30170b05c1c470215bfc36ff01bf036fc01bf006fb05bdc46f701bd816f211bc416f101b8ce6ca65b1066bb25ae426b025a9c969d29a50968e199e55675119a0d66411954f64e1d930263d3d8f4063b098d85634098d0062c218a43628058a006280188c561c1d868261515844460c15808a5ff0d7a175e31576895d31d72c85bc3d6e435b7096bc85a721629d572615b8456915588755b1d5603543554fc453d094e4452c354a435135943855032d3fc44fb113a134e50d38c24dd1935c64cc2d2c9a49a6125c349311230748715210347249194d45e1d168445515130944b0511c443d290cca42731031b40618fd903f114f7543d61cf5413d110f3443bd40ec8b3ac18eac13a80ce94339834e3c938528de8b37220db8436230d74535520d24c33e2cce0632a38c8c731928c28f2f848bb4b2e22cb4122ce08add72af20aa8529a40a34d278549c082691c959324e208e5522b38859520d2481091f53c7c441da5c74c71b86c6b0c19b4464c8189285f8b16954561113a784a9010f6c3cdc0e6342eeb0b224216d0763c15220414c095c001900001 0x21a9a821aa7021ac0421a1012198d421a1a42199a4e15404a1033861026c2151a0a1833c2180d82178d8a16a7021680ca162702160d8e11c04a14b38611a6c2149a0219054e13404a13338218a7c218b3c2181a82179a8218cd02170dc2184d0217b382171a421690d2160d421591821590c215b38e12c04a12b38215298215404a0ea6c215404a0f26c60c9a0a0ba6c60b9a0214a98214298214c04a1426c214c04e1133821426c60e1a0a14404214338e0da6c60d9a0213cd0212404213cd060a338213cd0a09c04609b382130f421340420b0d4212908212c0420a9a02124d020a3382124d0a09c04209b38211a98211298210a98211c04211338a10a6c211c04210a6c20e1a0211404a0d26c20d9a0a10c04210b38a0d26c20d1a021029820fa9820f29820ea98210404e0fb3820f26c21040420fb3820ea6c20c9a0e0fc0420fb38e0c26c20c1a020f40420eb38e0c26c20b9a020e29820da9820d29820e33820da6c20d1a020ca9820c29820ba9820cb3820c26c20b9a060a40420a338609c04209b3820b02820a83c20a404209338209c04a08b3820a4d0209c04208b382094d0a08c04208b38dc5cd09c5c045f8b4b60433f5c5b3820428b1f8a7f1c5a6cdc53389bfa6c208415dc4c042073559bf3382084d0207b389e62719be26c2084d05ad9a0207cd09bda6c5ac9a02074d0dc3c049e6b3e9e627e206a6c2074d0206cd0dc3338dc44049beb38dc2cd09bd404dc24049bcb385a9a6c5a826ce05b48205a88206404998a6c2064045979a0205c0499726c205c042049a0205118204b389969a020459c5963385db9b21fa9a020459cdd3cd0995c04595b381d3a6c2021d92001d89db1be5db1b21fa1a099526c994a6c1ff9241ff1242038e8203cd02010591fe0581f98081fd9181d98e45fd2a41fd1242030e8a034d02034041fc92459226ce02d9c202cd0e00c1699133859126c2009cadfc1161fc10adfb0f21fb0e6202d9c2024d0990b3859026c1fb8ea201b60e01354201348200d9c58e9a0200404dd3338dff27f98e26c1ff9bf1fd1a75d61a158d9a01fc8ff1f58e71e38db1d28d41ffc04dd1b3898d26c1ff4d05d41a01d08081fea94dfe2881fe27cdfda701fd824dfd4d01fd404dd03381d00081fcc0498c26c58a9a0989a6c5899a01fc59c5891a05889a058826c1fb9241fbc041fb59c987a6c5d59a098726c986a6c5d51a0984a6c5849a0dfad9c1facd098433858426c1fad9c1fa4d0983b3858326c1f90e6df9b541f9b485821a0981b38581a6c1f94041f8d9c5a6b381e2a721db9b21eb9a01f8d9cda64d09e240a9cfc045a63381e22721cfa6c1f49d91f31d89db1ca1db1b21eb1a0da53381e11b01f29241f21241f80e81f84d01ce8089e0c081e09b01f78e81d98e45f12a41e01b01f11241f70e81f40641f7d9c9f74d01f7404dcdb389df2709cda6c1f69d91f61a05cd8d41df00c1cd8081f09245a1a6c1f59e41f01241f5c049cd26c58a1a09f559c1f54d0da14049f3b569deb3e9ccb385a126c1f39ca1de9a61cc9a09ef9161ef90a9ec8fe1ec8e61ec0d41f559c1f4cd0da0c041cc1a01f401c1f3d9c1f34049f233fd9fb389cb26c1f29bf1f11b359f1a01f08ff1f00f31e30db1ca8d41f2c04d9e3389ca26c1f24d01c80081f1b549f14d01f1404dce3389c7a6c5ce1a05ea8d41c78081f0c049c9a6c59c9a01f04049c726c5919a01efd9c1ef0341ef05859c26c1ee8581ee0649ed0401ed828d9bb381ee9bc1ee1b21ed9bc9ed1b01ed0fc1ecd9c1ec59c9ebd9c1ebcd0d9b4049de33e59b26c1de1a69ea0fe1ea0e61ec00e1ebd9c1eb4d0d9ac041b11a01ea9e41ea59cd99b381b08d4dbbcd09bbc045e8b4a1e8b3e1e9a889e9cd01e9c04dbac049bab38dbb4049bb3381e926c1e94041e8cd0db9c049e533e9d6b381e82999e4a7e1e7a6c1e8cd0dba4041e84d0db93381e7cd0db8b381e74045e5b3fdb73381e5a7f9e42739b726cdb84d09b84045e2b4a1e2a7e5db9ca1db9bedb7cd09b7c045e234a1e227e5db1ca1db1be1e701c1e69e01e61201e6c041e64041e58105e52881e51c81e49081e54041e4c045e1a881e19bc1d98f01e4034db6c049b5b385e127e1e39e41e3c0498ba6c1e31e41e34049c926c1e2cd0da4c041e1b3e1e0a7e1de1a01e24d01e2d9c1e24d0da44041e128a1e027e1dd90d1d88d41e1d9c1df9b01e14041e0d9c1e04041dfa701df0dc1ded9c1de59cdb54049b53385dda7e1dd9b25dd0fe1dd0f21ddc04db4c049b4b381dd1d81dc9241dd4041dc0581dcc041dc04c1dbcd0d864041d98fe1d90d41db4d01dbd9c1db4d0d85c041c69a01dad9c1da04c1da0581d9d9c1d959cdb44049b43385d8a7e1d89b21d81081d78541d70541d8c041d84045d7b3fdb3b381d7a7f1d72739b3a6cdc1cd09b34041d3a8a1cfa7e97ea6c57e9a01d69c81d6c0457f1a01cf27c99da6c1ce0e69a326c1d62a41c69a41d48e81d58d81d64049d126c1d40fe1cd0e61d59e41d51241d4c04dc14049b23389b2b3857c9a01d41e41d3cd0992b381d31d81d3cd099333857826c1d29d897733857726c1d21d81d19241d11e49c61b01d09241d012498f26c5769a01d34041d2b381d226c1d19b31d11a198b1a01d08f31d00db5760d45759a01cfcd09cf3381cb1d81cfcd0da5c041cf33857ba6c1cc1d91ca9d81c69a61b11a01ca1241c99241c912457a9a09cf4d01cf404d7b33857b26c1cb9d91c89d89c61b21c61a61c81241ce8dc1ce1e41c79241cd8dc1cd1e41c71241ccd9c1cc4041cba6c5799a01cb4041cab381ca273d9ea6c1c99b31c91a71c89a01c80f31c78e71c70db5790d45789a09c626c5751a0db64049b1b381c69b21c61b09a3a6c98526c1c6c041c626c1c5cd01c2c0bdc0c041bd34b1b833f9b03381c5cd01c0c041b03381a6a7f196273174a6c1c5cd01c4c0f1c1c051c04041bf34f1bbb431b7b3f1b33391afb381a627f195a7317426c1629c315e1b71c54151c4c041c42959ac26c1c54d05738d41c4c041c39d55731a01c44d01948d95728d41c3c049aba6c1951a61948e61c30d49a8a6c1c2d9c5721a01c2d9c1c14041c23381b6a7d1b4a719aaa6c19c1b15719a01c24d05711a05700d41c1cd01c140a1b633d97e3381a5a7d56a26c1c1cd0569a6c97c26c1c14d05691a097da6c5679a0dc0cd01c0c0496733819427356726c1c0cd01c0404daa33f966b381ae28f1ab27f193a7317fa6d56626c1571ab96333856326c1bfc151bf4041beb55dae3381bfcd01738d41bf4041be1d51731a01becd01728d41be404dad3381a51b21bd8d4daa4041b2b381bd59c1721a01bd59cdab4041b5b3e1b23381b4a7e1bca6c1a99c91881a51719a01bccd01711a01a90fd1bc0e51708d41bbcd01bac0a1ba1bd16f9a01bbcd01bb4081b99bd16f1a01bb4041bacd016e8d41ba4d01b9c0417f1a01b91191b88d41b859c1a49bd1861a516e1a01b859c1b7cd01b6c0a1b64041b5b4a1b1b381b528d1b4a8a1b426c1a41bd1859a516d9a01b7cd016d1a01b70281b6cd056c8d41b64d05689a01b5cd016c8d41b54d016c0d41b4cd016b8d41b44d016b1a01b383c56a8d41b34d0d7fc041b234a1b1b3e19327116a26c1b34d01b2b4a192a71169a6c1b10de1b2c04d7d3381b24d01691a01b1cd01a39b11851a51689a01b14041681a01b08da9b04d01b04049673381a2a7316726c1b04d01afc049a8b3f966b381ac28f1aaa7f1a227317e26d16626c1569ab9610eb1af0df9af4d01af404963b38163a6c9ae9b21ae9a61ae3381ada951ac26c1ab9a01ae3381ad295965a6c1adc041ad3381ac9a01ac3381aba95965a6c1ab4041aab381ab4049653381aac049653381aa4041a9b491a8b381a1a7e19227219c1be1881b21a81a01aa4d017d26c1a9cd017c9a01a90291a8cd017c26c1a78dd1a84d01a7a6c1a71a61a6cd01a4b3d1a2b381861b219b1a01a64d01a5c041a433d9a23381a1a8a1a09d919f9d819c1ca1859b219a9a01a6d9c1a64d01a233817ba6c19f1d81a5cd097a33817b26c19e9d81a51e019e1241a4d9c1a44d01a3b3817a9a01a3b3c19d9e41851b01a301c1a2d9c9a24d01a240497a33817a26c1a01d919d1d819a1a01530e91990dd95303599901d19c9241a1cd01a159c1a0cd01a026c1799a019b8ea19fc0419f33819ea6c19e1b319d9a119d1a019c8f31918db1790d415c01f19c4d01789a019b92419b59c19acd019a26c5681a019982619926c198b4819733cd9834819833c198c04d98338198338197a6c197338196a6c1964d01944041861be1841a0195cd0d93c0419333819228a1909d918e1d81881ca1859be1839a019659c195cd0193c04192b3817826c1901d918d9d81831a01808dd1951e019492018d12419459cd93cd0193c04d77b38177a6c18f9d918c9d81829a018c12418b9241934d0192c04d77b3817726c18f1d918b1d81851b217d9a01800dd18a9241924d018e9191820d41919e418a12419159c190cd019040418fb3818f26c18e9be1769a01890fe1878f21848d418101118e40418db3818d27318ca6c18c1b318b9a718b1a018a8f318a0e71898db1760d41891e41889241884d01759a01870f01879e41871c018692418659c185cd018526c1751a01849e418459c183cd0183404182b3817da6c1821be1679a0181855181124180c0418026c17fc0417e33817ba7e1782721789b017b27c17fc04964b3817d27e177a7217c9c81759a417f1bc17a9bc1751a417727017e81017e404964b3817c27e17a27217d81117d33817ca7d17c26c1789b21759a617bc0417b33817aa7117a26c1799d91791d81789be1751a65681a0178404177b3817726c1769d91761d81759be1751b21679a0174c0457233f56733817227f16e27316726c174404571b3f56a339566b38171a7f16fa7716da7316a26d166a6c174cd017440457334f569b3956633817328f16f27716d273169a6d16626c1601b71599ab5598f75600eb173b55173338172a95565a6c17259c171cd056533816ca7216926c16b9b21711a01708dd17001d16fcd016f40416eb3e16e59c16dcd016d40456cb3e568b3816ca7e168a6c16c1c116b9be16b1a01578e956a8dd55783516a81d16a4d0169c04564b3816927e168a7216801e1678121674d0166c04166338165a8f165273164a6d16426c15e9ab5590eb95602b16381f163013162cd016240a161a7d16126c162cd01601a01624d015f8d4161cd015f0d41614d01609b115e9a0160a6c16040415fb3e15f1b115e9a015e4d015cb4a15e4d015db4815b9b11599a015d34815b1b11591a015dc0415d33815ccd01588d41580d41578d415c12415bc0415b33815a91915a0d4159c04159338158a7e1582721579b2157404156b38155272157404156338154a72154270156c04156338155a721531b2155a6c155404154b3815426c1539a015326c152cd0d4740bcb2c0494734b8b2b3854d28b51c27f53e2734b226c14d1cb13e1bf11c1b30f31a70b21a0152cd0d5140fcd4405cb1c0495134f8fb3438f2b3f8d43398b1b3855128f51da8351ba7f542a7753da734d426d4b1a6c1511cf1429c313d9bf11d9b711b9b30fb1ab0f29a70d41a10b19a0151b38d4ca73cb0a6c94a9b38f21a78a71a0152415151404150b55d4c33fcb033814f29594a27f8f1a738a6a6c1524d04930d4151c15151404150355cb133814ea958a7a6c14d9d553d1a74929a0150cd015040414fa6c8f01a58a59a051a8f15198e553c0db4908d414f4d014ec04caf3388f0a728f01b214e1a051b0f353c8e553b8d94920d414dc04d4bb3fcafb38949a7f8f12738a626c51a1b25198f253b8e614d4d014b40bcae40414934b8efb3f8a3b3814d59c14c41bd46409cd3c05cadc0414a35b8fab438ef33f8d2b398a333851927f53b27348ea6c1369bf1149b30eb1a60c79a0d290fe9060f20df0e61488d414cc2114c40414baa189026c14b668cc7404d48338ceaa7d8dea7188ca6c5059b148c9a00ea8da0c70d49058264de81a14800814ac2114a404149b61c91b38149668d45415c8e4048ea33e8c6b388dea7e947a6c5451c95289a548e1a00ea0da0c68d4d2883e0de81a147808148c0414833fcad338147a7f8eea738d226d8a1a6c14759c48a26c14759c146409caec048a5338144a89518a7f53aa73489a6c1361be1141b20c51a01290fe1060f20dd0e61440d41358fc1468341464d01451cb4ce1a14889a00c48d41138f0145828145409ca2c048a4b381350fe1130f212883e105832143808144cd04c426c0c40d48a23381444d01439cb4cd9a14879a014301a142cd0d4240ad41c08d4027c1409bd13f9bc47b1a01424d04798d4141c0414133887a1a05398db4790d4140c04878a6c5391a65388e614040413fb388781a013f0db13e8d4d3e59c13e4d0877b38138273477a6cd258f38db0f21258e74db0e61228d413286512e86412200813e59c13dcd0d3640acc3404d3ab4b87733813d29b13b28b137a734cba6d476a6c1369cb1129b30e91a70c29a013491b13211912e118d2910a8da8f21280eb4da0e61218d413d40413cb6013c2a187626c13b86013b4d0cc1c04875b3813510a13106512d86412884a8d983212100813ad9c4c3a6c0c08d413086512d06413a01c120808d39b54139b48d3933c1390f013006512c864138830120008138668937d9c137cd0cc04048c03384c026c52f9e552c1e451f9a00c00d412f86512c06413701c0d781811f808136cd087433812b864472a6c12b0641364d0135b4a1351cb4cb1a14721a012f05912701f11f008d34cd0134c04d342a187126c1341e14711a0d2502612501a133d9cd334d7d324d0133417132c0b132404d2f34acbfb38d31a97d30a8bd3127f8caa6d870a6c1319d71311cb1309bf1301ab12f9a74ca9a14709a012f0fe0bf8d4d2a04a12a03ed2682ad2482612681e12481a123008d2e40412eb3f12e338d2b27fd2ba73cbf26cd2d1bfd2d9b3ce89a78ca1a18701a012d8ff12d0f3d120e712c8df12c0db4ca0d54700d412b83f12b03312a82711201b0e880f0bf00846fa6c12a1241260ea1298641294d01289cb4c99a146f1a00be8d41284d086eb38127a7212710a12686412604a124018125e6886e3384c8a6c1251261249241240e812386486d33846d26c123124122d9cd21cd012240b121c04d1f34acaa338d20a8bd2127f8c926d86ca6c1211cb1209bf1201ab11f9a74c91a146c9a011f0fe0aa0d411e855d1e02611e01a11dcd091d34a11c9b14861a011d4d04858d411cc04c853385179b25170f291c59c11c4d0c844048e6b3e116a7f48426c0e69a69030ff8db0fe1030e70db0e61008d50ff0d410f86510c8640fe80811c59c11bcd0918c0bc83c0491434a8e633e8be33811928b11627f48326c1149cb1129bf0e81a70e59a60bd9a011191b10f11910c11890610a8da8fe0da0e60fe0d411b361c8233811aaa011a1201198601194d0c81c048e533e8bd33811310a0e40e410e06510b86410584a8d983e0fd808118d9c0ba8d410b06411801c917a7c1178fc10a86411703c116e6891659c1164d0cba4048e3b3c8ba3384ba26c50d9e550a1e44fd1a00e38e40ba0d410d86510a06451581e11581d11501c0d78180fd008114cd08bcb3810986447fa6c1090641144d0113a8a1131cb47f1a010d0590fc808112cd08b9b38471a6c1121241088648e700c911cd0111c04911361c7eb388e32721111e147e9a00e30da90283210281a100008110d9c9104d790f4d011041710fc0b10f40490eb5790e33fc7e33890d28a8e2a728b926c10e9d710e1cb10d9b347e1a010d0fe0e28da0b90d490784a10783e90403690203210401e10201a0ff80890c40410cb3f10c33890b27f90ba73ccca6dc7da6c9091bf9099b38e79a78b89a010b8ff10b0f310a8eb10a0e79088db4cc8d547d8d410983f10903310882710801b0e780f0b88081079241070641068401064d01059cb47d1a00b80d4c7cc04105288104a7e0e20d81040641038421018181036681029261021241018e8101064100e681001260ff9240ff59c8fe4d00fec0b0fe4048fdb3fc7c3388fca8a8e1a72895a6c0fd9cb0fd1b347c1a00fc8fe0e18da0958d40fc0558fb8320fb81a0fb4d04fac0bcd1c05ca04040fab4b8fa3438ee33f8d1b398a03380f7a8a0f72884f627e0f62720fb4d0ca0c040fa3438a0b380f928a4f5a7e0f5a720fad9cc8c4040f89d64f51be8fa59c0fa4d08f840a0f81d60f99bc0f94044f8b3fcd1339c9f3380f8a7f0f82778eda738d126d89f26c0f7cd00f7404c9fb3889fa6c0f69a00f64d00f5c040f533fcd0b39c9eb388ed2728d026c0f49d98ec9b20f41a00f34d04efc0bc9e4040efb4b0ec33f89e3384e6a7e0e69b24db0fe0db0f20f2cd04ef40bc9d4040ef34b8ebb3f89d3384e627e0e61b20dd10a4da8fe0da8f20f38100f359c0f2cd04f1c1bccfc05c9dc040f1b5b0ee3430ebb3f8cfb3989db384eb28a4e827f4e5a7e4e92734b726c0eb1ca0e91bf0e81b30e59b20b71a00e110d0df10a4dc8ff4da0fe0dc8f30da0f20d68d40f24210f1c040f1361c8fb380f09200f00600efe680ef59cc8bc048e9b3e8c63388de27e0eea6c4ea9d64e51be4b69a00ea1160b60d40e08590de8564d983e0d60080ee4d00edc0a4ed1bc0ed0fc0ec83c0ec6688ebd9c0ebcd0ce9c0acb5c048e9b4a8b5b388e028d8de28a8d5a6c4e99d64e49bc4b59a00e99160e48f00b58d40e00590de0560d78240d58080eb4040eab3fc9cb380ea27f0e9a7389b26c4e41b289bb380e94d0873b380e89244e700c0e84d08bc3380e79240e700c0e6d9c0e64d00e5c040e533fc813380e4a728bba6c0e41ca0e39b24b49a00e311b0e29190e20dd0e18d40df84d0d50080e14044e0b3fc9ab380e0a7f0e027389aa6c4df9b20df8e60dd83e4dc0320dc0260df4044deb3fc9a3380dea7f0de27389a26c0dd9180dd4d04b41a00b40d40dccd00dc1180db8640db59c0dacd00da4040d9b3fc6db388b7a6c4b39a00b30d40d905b0d88590d804d0d78320d70080d6c044d633fc99b380d627f0d5a73899a6c4d51b20d50e60d48480d44d00d3c0bcabc040d2b4b0cfb3f8cf3398983380c51ca0c31be0be1b20d44d0cac4040d1b430cf339898b380cba7346b26c0c79ca0c29be0bd9b20b71a60d3d9c88b26c4691a00c71160c49080be8f00bd0e60b68da867b38467a6c0c21bc0d30100d2d9cc8dc048c5b380d226c0ce1c90c99a546a9a00c69160c18fe0bc8f20b80e40b60da0d1cd00d140a0d09bd4689a00d00fc0cfd9c8b53384681a00c61160bc0f20bb8f00b78e40b58da8cf59c0cf4d0c6a4048c5b4a8b533e8c127146a26c0c59d60c11be0bb1b00b51a60ce810ca44040ce349897b380cb2720c99b20cd9a00c41080c08fe0ba8f20b40d80cd01c880b380cc9e40ba0f20b48e40b38d80cc01c0cbcd0c754048c13380cb28a0ca9e50ca1e40c99ca0c91a00c390a0c00fe0b98f20c88da0b30d80c801c0c7c040c733fcaab380c6a7f0c62730c5a6d896a6c0c54d00c4b3dcab33889726c0c41bd0c39a74669a00be8f20b80e60b40da0c34d00c2c040c23380c1a7f0c126d87326c0c09bf0c01a74659a00bf9190bf1180be8fe0b78e60b38da0aa0d40be4d00bdc040bd33fc82b380bca7f0bc2730bba720bb26c0ba9bf0ba1b30b99a74661a00b91190b89180b80fe0b78f20b30da0958d40b74040b6b3fc9c3380b627f0b5a730b526d89626c0b49b20b40fe0b38f20b30e60b2cd00b24040ae33f0a9b380a3a7f09e27309526c08a1bf0841b30779a70651a00b2cd00b1c040b134f0adb3f0ac339ca8b380a7a8f0a327f0a0a7709da73098a6d89426c0899bf0839b30771a70649a00608f705c8eb0a926c0949a00b24d00b1c040b034f0aeb3f0abb390a8b380a6a8f0a527f0a027709d27309826d09426c0929cf08e9bf0861b70831b307b1ab0769a706b1a10641a00600f705c0eb0578df0b14040b0b550b03380af9d588f1a00af1150760db4638d40aec040ab3380a29bf0979a18881a00ae59c0adcd00aab380ad26c0a49cb09c9b109a1a588a9a009191b08e10b07d0e50758db06a8d54630d40ac8290570130ac4d00abc040ab34a0aab3e0a428b09c27186726c08d9cb0829b10751a706a1a14619a00aa0120a9cd0ca8c040a933f0a8b38c9128fc8927fc8d273c69a6d86126c0911cf08d1bf0891b307a9ab0749a70699a14611a005b8eb0568dfc5682bc5b81f0a80130a7c040a73550a6b380a6295c9126c0a59150820e70638d40a54040a4b3f0a4339c893380a227f09ba7309726c0a3d9c0a34d00a2b4bc8d3380a228b09b272096a6c09a1b20a19a009011b08c90b0888fd0818f30740e706f0d90690d50630d40a101d0560130a0cd00a040409fb4809f33e08c10b09e8f10688d50628d409e59c09dcd009d40409cb3e09c33809ba8b09b27e09626c09a9c109a1be0999a008f91b08b90b0810f10738e706d8d90680d50620d405982909901d055813098cd0098404097b4bc69b3809728a096a7e09627208b1cb0809b30731a50679a10619a00550df0958120954d0894404094b3f09433888f28f88827f88aa7386726d86126c08f1cf08a9bf0881b30849ab0801a70671a10611a005e8eb0548df85482b85e81f093813093355092b38092295091a7309126c0909d50901b308f9a708f1a008ec0408e33f08db3908d33808ca7f08c27708ba7308b26d08aa6c08a59c089cd0089338088a7d08826c07f9b307f1b20729a70721a60669a007d0f206f0e60878d4087013086811086404085b3e0851b10849a008459c083cd0083404082b3808229b081a7f081271080a6d08026c07f9bf07f1be0719a70661a007e91b07e11907d91807d0fe07c8eb06d8e607c0d405902b05281d07b81107b40407ab3807a288079a7e07927c078a72078270077d9c0774d0076c0407635b075b3f075339074b3807427f073a7307326c0729bf0721be0719b30659a007111b07091907011806f8ff06f0fe06e8f706e0f306d8f206d0d506c8d405d83706c01306b81106b40406ab3f06a339069b3806927f068a77068273067a6d06726c0669be0661b20659a60654d0064c04064338463a8f463273461a6d46126c0639cf0631b30629ab0621a70619a10611a005d0eb0580df45802b45d01f060cd006040405fb3e05f1b105e9a005e0f105d8db05d0d405ccd005c40405bb3805b28805aa7e05a2720599b20590f30588e50580d4057c0405733f056b3805627f055a7305526d054a6c0541be0539b20531a60528f2851cd005240b051c04c49b4bc4d33fc15338849a8b84d27f826a7381526c44d1cb4499bf4351b34409a74151a004d10b0498ff0408f30350e70268db0150d405259cc48a89c44a71c1426c8489c98449b18141a04488fd4448f14348e74400db4140d404883d04483104002703481b014008051cd0051404c5034fc4933fc1d339c14b3885028f84927f82aa7782627381d26d814a6c44f1cf44c9bf4369b74341b34431ab43f9a741c9a14139a004f10f04c8ff0430f703f8f30368eb0340e702a0df0258db01c8d50138d4050c1505040404fb5504f33804ea95c4c273c1326c04e1d584b1b38251a78109a004d9154468f34338e743f0db40d0d404d59c04cc0404c35bc47b4904bb3fc1c339c1233804b29b04aa7f829a77824a7381b26d80fa6c4461bf4331b343e9a740c9a00450ff03c8f30310e70230da0178d404483ec3903282d02602001a04a008049d9c0494d0048c0a04834b047b3dc12b3804728b81026c0469db0461cb0459bd4329b343e1a74191a140c1a004510b03c0f303b8f20308e70300e60228db0170d404484a03903202d02604401f01f01a043808c434d0043404c42b4ac42348042b3e04233cc419b1c411b080a9a00418f10410f043d8db40a8d4040d9cc3fcd004040b03fc04c3c34bc3bb4ac3cb3fc16b38c3f29bc3e28bc3ea7fc2227381826d80a26c03f1db03e9cb03e1bfc2f9b303d9ab03d1a74181a140a1a003c90b03c0ff03b8fe02f8e70220db0168d403b05b03a85903a058c3984bc3904a03983f03903ec3882bc3802781e02603881f03801b41e01a037809037008836cd0036c04c0bb3883628a03627e835a724320f30358e540b8d403559c8344d0034c0b034404833b5b832b4b83333fc18b39c0b338830a8b83028a83127f821a7382127281626c0339db0331cb0329bf0321b70319b382f9a74189a140b1a003110b0308ff0300fe02f8f30218db0210da0160d402f05b02e85902e05882d84b82d04a02d83f02d03e82c83782c03381e03202c81f02c01b01e01a02b80902b00802acd002a404429b3fc1ab39c0f338029a7f02927782427381aa6d80f26c0289ca0281be0279bc4271b20271a6026d9c0264d0025c0442535b424b3fc1a339c0eb3802529b024a7f024277023a7381a26d80ea6c4231ca4229bf4219b34211b24221a74159a002310a0228ff0220f30218e70210e60158d402084d02004a01f83f01f03e41e83341e03201e82701e02601d80801d4d001cc0401c33f01bb39c11b3801b27f01aa7701a273019a6d80e26c0191bf0189b30181a74099a001790a0170fe0168f20160e60158da0154d0014c0401433f013b3801328f012a7f012273011a6d01126c0109cf0101bf00f9b300f1ab00e9a700e1a100d9a000d10f00c8ff00c0f300b8eb00b0e700a8df00a0db0098d50090d400882b00801f0078130074d0806404006b3f006338c05a8fc04a7fc05273c0126dc00a6c8059cf8049bf8051b38021ab8019a78011a18009a040590f4050ff4048f34030eb4028e74040df4038db4010d54008d400584f00503f00483300402b00382700301f00281b00201300180f00100900080800007f 18 6 11 11 2 6
def s77Data : (Nat → Nat × Nat) := fun i => decodeNode 11 22 0x8090bcd242e3490b42a3d69a0f02683bf670efcd23bf21aefc6a3bf670ee6023a6808e599c3929a0e060236f808da268360808cfe0233e670cee0231c670c6a02317670c5d9c2f34d8bccd02f3670bb5362ed340bb4142db078b5e682cd808b36682c9670b26682a19a0a826829e9a0a7602283808a008c27f6709face27c9a09d60226fb38996682656c0985a4261b3897e0225d8089726825b5289693e25a04896a02259808962ce25580893ace24ab38912682446909060223db388e268231b388ae0222b3b28acd022b808896ce21f9a087c0e21cb3886e02219808862682176a885a0221580885202212b388402c20e378824d92093788207e208b38814071ffb387f6681fd3c87eece1f88087d2021ee9a07b2681ea9a07a40e1e680878a021e102077e021db8087681a1d880874a021d0b38732681ccb3872a021c9b38722021c84e07206e1c8b3871ace1c4808702021b98086e0261b8b386d6681b5b386c82c1b1b386c2ce1af8086ae021aa4fe6a9399aa808686021953c864892192808644f21889a061a0217f6705fd3617f3665fcd097f1e65fc6d97f9a05f2021771b85d8f21751b85d4f2174b385ce021734d85ce021726705c9399723665c8d39723405c8799721ce5c86d97280859d361679a0592681628085866816080857c6a15fb385726815b9a0562681569a054a021529a053e0214e9a05360214c1a8532ce1479a0510729439a0506021409a04fe6813e8084f88c93e1a84face13c9a04ec1413b9a04ea681399a04de681369a04d6681340784d2681318084be6812e9a04b60212c1b44b2681298084a60212834c4a19c1238084899c1223404899c11f52a47e0211b80845a681139a0448149129a0446681104d8438d310eb3841e681079a0418f0105b3840e681036784080e102b38406021019a03fece0fd9a03f5360fd8083f19c0fc4d83f0d98fc3423f0d00fc1e63f2680fb2483eace0f99a03e5360f904c3e5360f88083d59c0f34d83cd9c0f14d83c6ce0ee9a03b8f00ed2403b6ce0ea8083aa680e780839e680e53c8392ce0e29a038a020e2670389360e237c38a020e1670385398e14d8384d98e134e384d00e11e6384738e11b6384f20e0248382680df3c8374e00dd248376ce0dc9a0371360dc3c836ece0da9a036a020da670368df0da0aa368920d9808361360d8808350de0d2020342020cf02233d9c0ce4fa339360ce8083359c0cd4e2335360cd3b2334ec0cd37c336020cc670331360cc3b2330ec0cc37c330d90cc9a0326020c96aa3219c0c852a322ce0c79a031cd00c71ba31c0e8c79a031a020c667c31ace0c59a0316020c54fc314e08c537c314d00c503a316680c48083113f0c44e43100f0c4024312680c380830d9c0c351e30d398c34da30d360c303e30c098c39a0306680c09a02fe680be4d82f6020bb67c2ecd88bb3402ee680b98082dd9c0b79a02d8920b38082c99c0b22322c86a0b28082c59c0b14fc2c5390b13642c6020ae8082a99c0aa4d82a2020a767029d360a734029d360a69a028e680a082a27e0209f9a027a0209e4d827a6809d808274d009d808272ce09a842266020995422673409884225e020976c225f340968082559f8954fe256ce0930682466809005023e0488d9a0232680883962200d0889a021e680868082159c0858082120208367020c6d8831a820ece0809a02020207f6c01fd5087f0c01fe6807eb381f40e07d6901f07807c0601f33407b9a01ec0e07b9a01ea680786941e0e58788081dcf0877b381da0b8768161da020763ae1d8e587637e1d8d587634e1d87f07667e1d59c0751fe1d4798751be1d46d87507e1d41987504e1d4920740c81d2680733961ce680724e41c8850720c81c825072cd01c4930712481c4740710c81c492070b381be0586f8081bce586f37e1bcd586f34e1bc7f06f0aa1bc0d06f9a01ba6806d8081b2ce0699a01a5b08685401a0900680c01a268067b381980e0661f81941e065cd01926806403a1900e0649a018e68061514184e58619a01809206080817cf085fb3817a0b85e81617a0205e3ae178e585e3661787f05e67e1759c05d1fe1747985d1d61747385d07e1741985d04e1740d85d2481703205c0801726805b39616d4405a4fc1683205a08416b3405924c164920591d016432059cd016093058248162ce05781615e0205739615cd98571fc15c2a85703415e68055b381526805337814e020524fe1493b8529a0146020503401426804f80813d9f84f3b213cd004f020136ce04c9a01321084b80812db084b24012c3004bcd012ace04a4d812a680498141247e049078127340489a01220204767e11d3f8474e611e680452481166804424811006044b3810e6804380810d9f8434e410ce504336410c8d84323210c6e8431a810e020424fe109398421cc10a020414fe105398412301026803f9a00f88c03e0c80face03d9a00f60203d67e0f42d83d0b20f42683d0640f40403d8080f13f83c4e60f07303c0900f26803ab380e408038b380dd360379a00da0503637a0d87e036b380d6680340200d1a48333400cc0e0333c80c80e0329a00c5450313ca0c4f20313940c4d00311b40c40e0318080c19f8304fe0c1398304da0c26802f67a0bcde82f34e0be6802e8080b99c02e4fe0b93682e37e0b8d382e2320b88c02e1fc0ba6802d8080b59f82d4fe0b53982d4e40b53602d37e0b4d982d34e0b48c82d2300b47f02d1e40b60202c67e0b13f82c4e60b13682c3640b07f02c1e40b07302c9a00aa680288080a2020276aa09d9c0273aa09c8a82780809ace0259a00953602505209668024808091a502467c090090249a008d9f82367008c09823808089aa8226700894a82222a08a0202167e0859c821b3808268020696081458203400800e8209a007e0201f69007d9f01f1e207ece01e9a007a0201e67c0799c01e5160793f01e382078df01e3400780e81e9a00760201d6960754501d4fc0753901d0240766801c67e0719c01c026071aa81b67006d4a81b4e606d3601b3aa06cd981b34e06cd001b8080699f81a6720699c01a4fe0693b81a4e60693681a4d806ace0199a00659c0194fa065360191a8064098190220660201867c060d8818340062ce0179a005e0201767005d4d8174fe05d388174da05d3601737e05cdf01723605c8c81723005c7f0171d605c6a01702205e02016670059440164fc0593e0164e405938016b3805668015808055ad81567e0559c8156700553f8154e60553601537e054df0153660548d8152320548c0151fe0547f0151ee054798151e40546a8151a8054098150220560201467e0519c8146700513f8144ee051398144da0513601437c050d901434c0526801380804d9c01339e04cd981335604cd381334204cd00139a004a0201267c048d8812340048788121b60486a0129a004602011670045440114fc04539011364044798111ca0446a0118080419f8106700413f8104e6041368104d8040df010364040d30101e4042ce00e9a00360200d82a0320200c6aa0319c00c52a030ea80c22a032ce00b80802dad80b67e02d4d80b4fe02c0400bb3802a6800a814029a580a67a0294580a3b6028e580a37a0288580a0940280f80a01002a0200967c0259e0091e202478009b3802205808808020ed808396020df808356020d38082160207f8081fc0202d8080b20202c00807e0201f00803e0200d8080120200400880801d3f0071ca01ece00681601a020063b6018e580637e018db806366018858061fe0187f0061e60182d8060b20182c00607e0181f00603e0180d806012018040069a0016020054fe0153b805394014df005378014d3005b38012680048080114d8044fe0113b8044e6010850041fe010798041ce0107300409a0102500407e0101f00404e010130040100126800380800d9f80367200d3f8034ee00d398034da00cdf80336600cd380321400c7f0031e400c730031b400e680028080099f802670009478024fe009398024da0093600239e008df802366008d580234e008d0802340008878021fe008798021d6008738021be0086d8021aa0086a0020560080f80202600a6800167e0059c00109e0041f8010660041580104e0040f8010360040980101e004048010100043f800 i
def s77Tags := dagTraceTags s77Mask 64 (dagTagBases s77StockWords 0x7db79f294019a6d4bd1b9bfa75a3e9a1e3dfff9eb34a678ac0aceed1657c90e7ff9f258dac954a732df760661a68b15e5e609c32da961e1c 0x4d371f2b6019a6ddb31bdbfb75afeba3abdffffebb4aef8ef5afead967fd91f7fffabd0dfcb75af3edef66f69b78b57edef6bd36ded67e5c 64) 24 s77Data
def s77States := dagTrace s77Mask s77StockWords 24 s77Data
def s77Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 3, 2, 4, 5, 6] 0 i.val)
def s77Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 3, 2, 4, 5, 6] 0 i.val)
def s77Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 3, 0, 1, 5, 4, 6] 0 i.val)
def s77Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 3, 0, 1, 5, 4, 6] 0 i.val)
def s77Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [3, 2, 1, 0, 5, 4, 6] 0 i.val)
def s77Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [3, 2, 1, 0, 5, 4, 6] 0 i.val)
def s77MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0, 9]), s77Move0Map, s77Move0Inverse), ((moveSchedule moveStages [1, 6, 14]), s77Move1Map, s77Move1Inverse), ((moveSchedule moveStages [2, 5, 14]), s77Move2Map, s77Move2Inverse)]
def s77Moves := dagMoves s77MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Autos : DagMovesOK s77Mask s77Goal 128 s77Moves := dagMovesOfCheck (by decide +kernel)
def s77Check := dagCheckNode s77Mask s77Goal s77Chart (dagKnownCloses s77Goal s77Cuts) 1078 s77States s77Moves s77Links s77Sample s77Tags
def s77RootAt (token : Nat) : Bool :=
  let s := rootState s77StockWords 24 token
  !dagAllowedRoot s77Witnesses s.2.1 || dagLocal s77Mask s77Goal s77Chart (dagKnownCloses s77Goal s77Cuts) s ||
  dagRef 1078 s77States s77Moves s77Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootBlock0 : treeBlock 0 16 s77RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootBlock16 : treeBlock 16 16 s77RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootBlock32 : treeBlock 32 16 s77RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootBlock48 : treeBlock 48 16 s77RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootBlock64 : treeBlock 64 16 s77RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootBlock80 : treeBlock 80 16 s77RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootBlock96 : treeBlock 96 16 s77RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootBlock112 : treeBlock 112 16 s77RootAt = true := by decide +kernel
theorem s77Roots : dagCheckRoots s77Mask s77Goal s77Chart (dagKnownCloses s77Goal s77Cuts) s77Witnesses (dagRef 1078 s77States s77Moves s77Links 0) s77StockWords 24 = true := (@treeBlock_merge 0 64 64 s77RootAt (@treeBlock_merge 0 32 32 s77RootAt (@treeBlock_merge 0 16 16 s77RootAt s77RootBlock0 s77RootBlock16) (@treeBlock_merge 32 16 16 s77RootAt s77RootBlock32 s77RootBlock48)) (@treeBlock_merge 64 32 32 s77RootAt (@treeBlock_merge 64 16 16 s77RootAt s77RootBlock64 s77RootBlock80) (@treeBlock_merge 96 16 16 s77RootAt s77RootBlock96 s77RootBlock112)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block0 : treeBlock 0 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block8 : treeBlock 8 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block16 : treeBlock 16 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block24 : treeBlock 24 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block32 : treeBlock 32 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block40 : treeBlock 40 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block48 : treeBlock 48 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block56 : treeBlock 56 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block64 : treeBlock 64 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block72 : treeBlock 72 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block80 : treeBlock 80 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block88 : treeBlock 88 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block96 : treeBlock 96 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block104 : treeBlock 104 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block112 : treeBlock 112 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block120 : treeBlock 120 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block128 : treeBlock 128 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block136 : treeBlock 136 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block144 : treeBlock 144 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block152 : treeBlock 152 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block160 : treeBlock 160 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block168 : treeBlock 168 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block176 : treeBlock 176 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block184 : treeBlock 184 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block192 : treeBlock 192 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block200 : treeBlock 200 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block208 : treeBlock 208 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block216 : treeBlock 216 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block224 : treeBlock 224 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block232 : treeBlock 232 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block240 : treeBlock 240 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block248 : treeBlock 248 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block256 : treeBlock 256 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block264 : treeBlock 264 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block272 : treeBlock 272 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block280 : treeBlock 280 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block288 : treeBlock 288 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block296 : treeBlock 296 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block304 : treeBlock 304 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block312 : treeBlock 312 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block320 : treeBlock 320 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block328 : treeBlock 328 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block336 : treeBlock 336 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block344 : treeBlock 344 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block352 : treeBlock 352 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block360 : treeBlock 360 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block368 : treeBlock 368 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block376 : treeBlock 376 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block384 : treeBlock 384 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block392 : treeBlock 392 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block400 : treeBlock 400 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block408 : treeBlock 408 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block416 : treeBlock 416 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block424 : treeBlock 424 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block432 : treeBlock 432 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block440 : treeBlock 440 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block448 : treeBlock 448 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block456 : treeBlock 456 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block464 : treeBlock 464 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block472 : treeBlock 472 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block480 : treeBlock 480 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block488 : treeBlock 488 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block496 : treeBlock 496 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block504 : treeBlock 504 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block512 : treeBlock 512 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block520 : treeBlock 520 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block528 : treeBlock 528 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block536 : treeBlock 536 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block544 : treeBlock 544 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block552 : treeBlock 552 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block560 : treeBlock 560 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block568 : treeBlock 568 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block576 : treeBlock 576 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block584 : treeBlock 584 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block592 : treeBlock 592 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block600 : treeBlock 600 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block608 : treeBlock 608 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block616 : treeBlock 616 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block624 : treeBlock 624 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block632 : treeBlock 632 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block640 : treeBlock 640 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block648 : treeBlock 648 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block656 : treeBlock 656 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block664 : treeBlock 664 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block672 : treeBlock 672 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block680 : treeBlock 680 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block688 : treeBlock 688 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block696 : treeBlock 696 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block704 : treeBlock 704 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block712 : treeBlock 712 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block720 : treeBlock 720 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block728 : treeBlock 728 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block736 : treeBlock 736 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block744 : treeBlock 744 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block752 : treeBlock 752 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block760 : treeBlock 760 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block768 : treeBlock 768 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block776 : treeBlock 776 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block784 : treeBlock 784 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block792 : treeBlock 792 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block800 : treeBlock 800 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block808 : treeBlock 808 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block816 : treeBlock 816 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block824 : treeBlock 824 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block832 : treeBlock 832 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block840 : treeBlock 840 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block848 : treeBlock 848 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block856 : treeBlock 856 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block864 : treeBlock 864 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block872 : treeBlock 872 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block880 : treeBlock 880 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block888 : treeBlock 888 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block896 : treeBlock 896 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block904 : treeBlock 904 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block912 : treeBlock 912 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block920 : treeBlock 920 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block928 : treeBlock 928 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block936 : treeBlock 936 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block944 : treeBlock 944 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block952 : treeBlock 952 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block960 : treeBlock 960 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block968 : treeBlock 968 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block976 : treeBlock 976 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block984 : treeBlock 984 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block992 : treeBlock 992 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block1000 : treeBlock 1000 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block1008 : treeBlock 1008 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block1016 : treeBlock 1016 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block1024 : treeBlock 1024 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block1032 : treeBlock 1032 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block1040 : treeBlock 1040 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block1048 : treeBlock 1048 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block1056 : treeBlock 1056 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block1064 : treeBlock 1064 8 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Block1072 : treeBlock 1072 6 s77Check = true := by decide +kernel
theorem s77Blocks : treeBlock 0 1078 s77Check = true := (@treeBlock_merge 0 536 542 s77Check (@treeBlock_merge 0 264 272 s77Check (@treeBlock_merge 0 128 136 s77Check (@treeBlock_merge 0 64 64 s77Check (@treeBlock_merge 0 32 32 s77Check (@treeBlock_merge 0 16 16 s77Check (@treeBlock_merge 0 8 8 s77Check s77Block0 s77Block8) (@treeBlock_merge 16 8 8 s77Check s77Block16 s77Block24)) (@treeBlock_merge 32 16 16 s77Check (@treeBlock_merge 32 8 8 s77Check s77Block32 s77Block40) (@treeBlock_merge 48 8 8 s77Check s77Block48 s77Block56))) (@treeBlock_merge 64 32 32 s77Check (@treeBlock_merge 64 16 16 s77Check (@treeBlock_merge 64 8 8 s77Check s77Block64 s77Block72) (@treeBlock_merge 80 8 8 s77Check s77Block80 s77Block88)) (@treeBlock_merge 96 16 16 s77Check (@treeBlock_merge 96 8 8 s77Check s77Block96 s77Block104) (@treeBlock_merge 112 8 8 s77Check s77Block112 s77Block120)))) (@treeBlock_merge 128 64 72 s77Check (@treeBlock_merge 128 32 32 s77Check (@treeBlock_merge 128 16 16 s77Check (@treeBlock_merge 128 8 8 s77Check s77Block128 s77Block136) (@treeBlock_merge 144 8 8 s77Check s77Block144 s77Block152)) (@treeBlock_merge 160 16 16 s77Check (@treeBlock_merge 160 8 8 s77Check s77Block160 s77Block168) (@treeBlock_merge 176 8 8 s77Check s77Block176 s77Block184))) (@treeBlock_merge 192 32 40 s77Check (@treeBlock_merge 192 16 16 s77Check (@treeBlock_merge 192 8 8 s77Check s77Block192 s77Block200) (@treeBlock_merge 208 8 8 s77Check s77Block208 s77Block216)) (@treeBlock_merge 224 16 24 s77Check (@treeBlock_merge 224 8 8 s77Check s77Block224 s77Block232) (@treeBlock_merge 240 8 16 s77Check s77Block240 (@treeBlock_merge 248 8 8 s77Check s77Block248 s77Block256)))))) (@treeBlock_merge 264 136 136 s77Check (@treeBlock_merge 264 64 72 s77Check (@treeBlock_merge 264 32 32 s77Check (@treeBlock_merge 264 16 16 s77Check (@treeBlock_merge 264 8 8 s77Check s77Block264 s77Block272) (@treeBlock_merge 280 8 8 s77Check s77Block280 s77Block288)) (@treeBlock_merge 296 16 16 s77Check (@treeBlock_merge 296 8 8 s77Check s77Block296 s77Block304) (@treeBlock_merge 312 8 8 s77Check s77Block312 s77Block320))) (@treeBlock_merge 328 32 40 s77Check (@treeBlock_merge 328 16 16 s77Check (@treeBlock_merge 328 8 8 s77Check s77Block328 s77Block336) (@treeBlock_merge 344 8 8 s77Check s77Block344 s77Block352)) (@treeBlock_merge 360 16 24 s77Check (@treeBlock_merge 360 8 8 s77Check s77Block360 s77Block368) (@treeBlock_merge 376 8 16 s77Check s77Block376 (@treeBlock_merge 384 8 8 s77Check s77Block384 s77Block392))))) (@treeBlock_merge 400 64 72 s77Check (@treeBlock_merge 400 32 32 s77Check (@treeBlock_merge 400 16 16 s77Check (@treeBlock_merge 400 8 8 s77Check s77Block400 s77Block408) (@treeBlock_merge 416 8 8 s77Check s77Block416 s77Block424)) (@treeBlock_merge 432 16 16 s77Check (@treeBlock_merge 432 8 8 s77Check s77Block432 s77Block440) (@treeBlock_merge 448 8 8 s77Check s77Block448 s77Block456))) (@treeBlock_merge 464 32 40 s77Check (@treeBlock_merge 464 16 16 s77Check (@treeBlock_merge 464 8 8 s77Check s77Block464 s77Block472) (@treeBlock_merge 480 8 8 s77Check s77Block480 s77Block488)) (@treeBlock_merge 496 16 24 s77Check (@treeBlock_merge 496 8 8 s77Check s77Block496 s77Block504) (@treeBlock_merge 512 8 16 s77Check s77Block512 (@treeBlock_merge 520 8 8 s77Check s77Block520 s77Block528))))))) (@treeBlock_merge 536 272 270 s77Check (@treeBlock_merge 536 136 136 s77Check (@treeBlock_merge 536 64 72 s77Check (@treeBlock_merge 536 32 32 s77Check (@treeBlock_merge 536 16 16 s77Check (@treeBlock_merge 536 8 8 s77Check s77Block536 s77Block544) (@treeBlock_merge 552 8 8 s77Check s77Block552 s77Block560)) (@treeBlock_merge 568 16 16 s77Check (@treeBlock_merge 568 8 8 s77Check s77Block568 s77Block576) (@treeBlock_merge 584 8 8 s77Check s77Block584 s77Block592))) (@treeBlock_merge 600 32 40 s77Check (@treeBlock_merge 600 16 16 s77Check (@treeBlock_merge 600 8 8 s77Check s77Block600 s77Block608) (@treeBlock_merge 616 8 8 s77Check s77Block616 s77Block624)) (@treeBlock_merge 632 16 24 s77Check (@treeBlock_merge 632 8 8 s77Check s77Block632 s77Block640) (@treeBlock_merge 648 8 16 s77Check s77Block648 (@treeBlock_merge 656 8 8 s77Check s77Block656 s77Block664))))) (@treeBlock_merge 672 64 72 s77Check (@treeBlock_merge 672 32 32 s77Check (@treeBlock_merge 672 16 16 s77Check (@treeBlock_merge 672 8 8 s77Check s77Block672 s77Block680) (@treeBlock_merge 688 8 8 s77Check s77Block688 s77Block696)) (@treeBlock_merge 704 16 16 s77Check (@treeBlock_merge 704 8 8 s77Check s77Block704 s77Block712) (@treeBlock_merge 720 8 8 s77Check s77Block720 s77Block728))) (@treeBlock_merge 736 32 40 s77Check (@treeBlock_merge 736 16 16 s77Check (@treeBlock_merge 736 8 8 s77Check s77Block736 s77Block744) (@treeBlock_merge 752 8 8 s77Check s77Block752 s77Block760)) (@treeBlock_merge 768 16 24 s77Check (@treeBlock_merge 768 8 8 s77Check s77Block768 s77Block776) (@treeBlock_merge 784 8 16 s77Check s77Block784 (@treeBlock_merge 792 8 8 s77Check s77Block792 s77Block800)))))) (@treeBlock_merge 808 136 134 s77Check (@treeBlock_merge 808 64 72 s77Check (@treeBlock_merge 808 32 32 s77Check (@treeBlock_merge 808 16 16 s77Check (@treeBlock_merge 808 8 8 s77Check s77Block808 s77Block816) (@treeBlock_merge 824 8 8 s77Check s77Block824 s77Block832)) (@treeBlock_merge 840 16 16 s77Check (@treeBlock_merge 840 8 8 s77Check s77Block840 s77Block848) (@treeBlock_merge 856 8 8 s77Check s77Block856 s77Block864))) (@treeBlock_merge 872 32 40 s77Check (@treeBlock_merge 872 16 16 s77Check (@treeBlock_merge 872 8 8 s77Check s77Block872 s77Block880) (@treeBlock_merge 888 8 8 s77Check s77Block888 s77Block896)) (@treeBlock_merge 904 16 24 s77Check (@treeBlock_merge 904 8 8 s77Check s77Block904 s77Block912) (@treeBlock_merge 920 8 16 s77Check s77Block920 (@treeBlock_merge 928 8 8 s77Check s77Block928 s77Block936))))) (@treeBlock_merge 944 64 70 s77Check (@treeBlock_merge 944 32 32 s77Check (@treeBlock_merge 944 16 16 s77Check (@treeBlock_merge 944 8 8 s77Check s77Block944 s77Block952) (@treeBlock_merge 960 8 8 s77Check s77Block960 s77Block968)) (@treeBlock_merge 976 16 16 s77Check (@treeBlock_merge 976 8 8 s77Check s77Block976 s77Block984) (@treeBlock_merge 992 8 8 s77Check s77Block992 s77Block1000))) (@treeBlock_merge 1008 32 38 s77Check (@treeBlock_merge 1008 16 16 s77Check (@treeBlock_merge 1008 8 8 s77Check s77Block1008 s77Block1016) (@treeBlock_merge 1024 8 8 s77Check s77Block1024 s77Block1032)) (@treeBlock_merge 1040 16 22 s77Check (@treeBlock_merge 1040 8 8 s77Check s77Block1040 s77Block1048) (@treeBlock_merge 1056 8 14 s77Check s77Block1056 (@treeBlock_merge 1064 8 6 s77Check s77Block1064 s77Block1072))))))))
theorem s77Known : Known s77Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s52Stock) s40Stock) s37Stock) s5Stock) s30Stock) s31Stock) s39Stock) s41Stock) s18Stock) s3Stock) s24Stock) s16Stock) s32Stock) s35Stock) s34Stock) s33Stock) s53Stock) s36Stock) s17Stock) s26Stock) s20Stock) s27Stock) s60Stock) s55Stock) s1Stock) s15Stock) s61Stock) s25Stock) s56Stock) s62Stock) s59Stock) s19Stock) s54Stock) s49Stock) s75Stock) s50Stock) s43Stock) s73Stock) s48Stock) s47Stock) s6Stock) s58Stock) s57Stock) s74Stock) s70Stock) s45Stock) s46Stock) s44Stock) s4Stock) s76Stock) s71Stock) s63Stock) s64Stock) s69Stock) s65Stock) s67Stock) s66Stock) s68Stock) s72Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77StockEven : CapLower s77Mask s77StockWords s77Goal 24 := by
  apply dagCapLower _ _ _ _ s77Autos _ _ _ s77Known _ s77Roots s77Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s77StockWords; decide +kernel
  · decide +kernel
  · simp only [s77Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Stock : CapLower s77Mask s77StockWords s77Goal 25 := antiCapEvenToOdd (fuel := 12) (p := 7) (n := 15) (by decide +kernel) (by decide +kernel) (by decide +kernel) s77StockEven

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [16, 17]⟩, ⟨.not, [18]⟩], 19⟩
def rawVec : List (BitVec 128) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def goalVec : BitVec 128 := 0x3570fff77777fff135f1fff777f7fff
def targetFn (x : Fin 7 → Bool) : Bool := (4439738290345956321989156806466699263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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
    capLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s77Stock
  exact hcsLower (n := 7) rawVec goalVec 13 25 targetFn hRaw hGoal (by decide) (by decide) root t h
end PEqualNP.Outside.V_meta_97483__k13_aux

open PEqualNP.Outside.V_meta_97483__k13_aux in
theorem PEqualNP.Outside.V_meta_97483__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439738290345956321989156806466699263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439738290345956321989156806466699263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  exact ⟨upper, lower⟩
