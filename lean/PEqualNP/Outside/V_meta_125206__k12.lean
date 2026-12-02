import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_125206__k12_aux
def q1cc (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def qko (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := q1cc packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)
def qq2 (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem qg3 {start count i : Nat} {check : Nat → Bool}
    (h : qq2 start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && qq2 (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem q67 {start left right : Nat} {check : Nat → Bool}
    (a : qq2 start left check = true)
    (b : qq2 (start + left) right check = true) :
    qq2 start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && qq2 (start + 1) (left + right) check) = true
    change (check start && qq2 (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
def qp8 (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def qmt (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, qp8 base token, [])
def qkf (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def qkt (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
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
      some (fuel - 1, qkf w rest, (w, x, y) :: history)
def qmq (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep
def qmf (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed
def qg8 (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (qmf mask stock seen word)) words) []
def qcj (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then qmf mask stock (qmf mask stock seen a) b else seen))
    history start
def qed (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  qcj mask stock history (qg8 mask stock words)
def qx5 (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def qop (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if qx5 mask word then count + 1 else count) words
def qkg (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w
def qkh (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  qkg mask bank a &&
    ((w == mask ^^^ a) || (qkg mask bank b && (w == a &&& b || w == a ||| b)))
def q9v (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !qkg mask bank v &&
          qkh mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank
def qiq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - qop mask ws
     if remaining < lower then
       let start := qg8 mask stock ws
       if start.length + remaining < lower then
         let needed := qcj mask stock history start
         if needed.length + remaining < lower then
           let replay := q9v mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => qkg mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)
def qgk (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => qiq target state bound || later) bounds
def qbw (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def quq (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, qbw mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, qbw mask bank a ∧ qbw mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))
def qkv (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => quq mask roots w ∧ qkv mask (w :: roots) ws
def q1d9 (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, qkv mask roots values →
    qbw mask (values ++ roots) target → minimum ≤ values.length
def q1d8 (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, q1d9 bound.1 bound.2.1 bound.2.2.2 bound.2.2.1
theorem qfv (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem qim {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : quq mask roots out) :
    quq cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : qbw mask roots word) :
      qbw cut (roots.map (· &&& cut)) (word &&& cut) := by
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
theorem q5w {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, qbw mask big x)
    (av : qbw mask small w) : qbw mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
theorem qjw {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, qbw mask big x)
    (gate : quq mask small out) : quq mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, q5w sub ha, rfl⟩
  · exact Or.inr ⟨a, b, q5w sub ha, q5w sub hb, eq⟩
theorem qgo {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : q1d8 bounds)
    (new : q1d9 bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    q1d8 (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def qto (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j
theorem qot {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, qbw n bank (f v))
    {values : List Nat} (h : qkv m roots values) :
    qkv n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, qbw n bank (f v))
      (h : qbw m roots v) : qbw n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact q5w (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
theorem qz8 {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, qbw n bank (f v))
    (bound : q1d9 n bank (f goal) minimum) :
    q1d9 m roots goal minimum := by
  intro values build hit
  suffices qbw n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (qot f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact q5w (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)
theorem qeu {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, qbw mask big w) (build : qkv mask small values) :
    qkv mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨qjw supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact q5w (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
def qis (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask
def q13e (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b
theorem qey (d : Bool) (a b : Nat) : q13e d a b = q13e d b a := by
  cases d <;> simp [q13e, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Nat}
def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ qis mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ qis mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ qis mask a ∧ qis mask b ∧ a ≠ b ∧
      q13e d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (q13e d a b) U))
theorem LiveWord.stop {target : Nat} (hp : qis mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qis mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : qis mask a) (hb : qis mask b) (hab : a ≠ b)
    (hfresh : q13e d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q13e d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : qis mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qis mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : qis mask a) (hb : qis mask b) (hab : a ≠ b)
      (hfresh : q13e d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q13e d a b) U)),
      motive k t (insert (q13e d a b) U) tail →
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
theorem q8r {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, qis mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem qdy {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : q13e d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def q1bh (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬qis mask w
def qi3 (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, qis mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ qis mask a ∧ qis mask b ∧
    a ≠ b ∧ w = q13e d a b
theorem qru {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q1bh mask w z ∨ qi3 mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := q8r h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (q13e d a b)
        have ht : LiveWord mask target k t (insert (q13e d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : q13e d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
def q1cg (mask word : Nat) : Prop := word &&& mask = word
theorem q7a {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, q1cg mask w) (aw : qbw mask bank word) :
    q1cg mask word := by
  rcases aw with rfl | rfl | hw
  · simp [q1cg]
  · simp [q1cg]
  · exact all _ hw
theorem qiu {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q1cg mask w) (g : quq mask bank out) :
    q1cg mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := qim (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := q7a all ha
    unfold q1cg at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := q7a all ha
    have mb := q7a all hb
    simp only [q1cg] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := q7a all ha
    have mb := q7a all hb
    unfold q1cg at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
def q9z (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ qis mask a ∧ qis mask b ∧
    a ≠ b ∧ out = q13e d a b
theorem q8k {bank : List Nat}
    (all : ∀ w ∈ bank, q1cg mask w) (d : Bool) {a b : Nat}
    (ha : qbw mask bank a) (hb : qbw mask bank b) :
    q1bh mask bank (q13e d a b) ∨ q9z mask bank (q13e d a b) := by
  have c0 : q1bh mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q1bh mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : qbw mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ qis mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := q7a all ha
  have mb : b &&& mask = b := q7a all hb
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
  · rw [qey]
    cases d
    · exact Or.inl (by simpa [q13e] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q13e, hz] using c0)
      · exact Or.inl (by simpa [q13e, hm] using cm)
      · exact Or.inl (by simpa [q13e, q1bh] using
          (Or.inl hv : q1bh mask bank b))
  · rw [hma, qey]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q13e, hz] using c0)
      · exact Or.inl (by simpa [q13e, hm] using cm)
      · exact Or.inl (by simpa [q13e, mb, q1bh] using
          (Or.inl hv : q1bh mask bank b))
    · exact Or.inl (by simpa [q13e, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [q13e] using c0)
    · exact Or.inl (by simpa [q13e, q1bh] using
        (Or.inl ha' : q1bh mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [q13e, ma, q1bh] using
        (Or.inl ha' : q1bh mask bank a))
    · exact Or.inl (by simpa [q13e, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [q13e, q1bh] using
      (Or.inl ha' : q1bh mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem qfd {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q1cg mask w) (gate : quq mask bank out) :
    q1bh mask bank out ∨ qi3 mask bank out := by
  have c0 : q1bh mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q1bh mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : qbw mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ qis mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (q8k all false ha hb).imp id Or.inr
  · subst out; exact (q8k all true ha hb).imp id Or.inr
theorem q5x {roots values : List Nat}
    (all : ∀ w ∈ roots, q1cg mask w) (builds : qkv mask roots values)
    (hit : qbw mask (values ++ roots) target) (p : qis mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, q1cg mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact qiu all builds.1
      · exact all _ hv
    have ht : qbw mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := qru live (qfd all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩
theorem qab {x w : Nat} {ws : List Nat} :
    x ∈ qkf w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [qkf]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: qkf w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem q7z {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (qkf w ws).Nodup := by
  induction ws with
  | nil => simp [qkf]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: qkf w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [qab, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem qaq (w : Nat) (ws : List Nat) :
    (qkf w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [qab]
theorem qem {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
theorem q5t {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    qmq a b op keep % 4 = keep ∧
    qmq a b op keep / 4 % 3 = op ∧
    qmq a b op keep / (4 * 3 * 64) = a ∧
    qmq a b op keep / (4 * 3) % 64 = b := by
  unfold qmq
  omega
def qy9 (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w
theorem qlp {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (qy9 save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem qjy (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ qy9 save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem q12n {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (qy9 (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [qy9, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [qy9, hw, qem nd, eq]
theorem qht {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (qy9 (decide (b ∈ U)) b (qy9 (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := q12n nd eq
  rw [x] at h
  exact q12n (qlp nd _ _) h
theorem q14g {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem qkp {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : qis mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    qkt mask (qmq a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, qkf (mask ^^^ x) (qy9 (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := q5t (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [qkt, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, qy9]
theorem qif {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : qis mask (q13e d x y)) (fresh : q13e d x y ∉ ws) :
    qkt mask (qmq a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, qkf (q13e d x y)
        (qy9 (keep.testBit 1) y (qy9 (keep.testBit 0) x ws)),
        (q13e d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := q5t (a := a) hb64 oh hk
  simp only [qkt, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, qy9, q13e, qis]
def ql0 (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset
def qzi (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    qkt mask (qmq a b op keep) state = some child
theorem qaa {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, qzi mask (fuel, ws, history) child ∧ ql0 mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := q14g xm
  have p := q8r tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := qy9 save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, qkf (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := qkp (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨q7z (qlp nd save x) (fun h => fn (qjy save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (qkf (mask ^^^ x) rest).toFinset
    rw [qaq, q12n nd he]
    exact tail
theorem q92 {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : q13e d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (q13e d x y) U)) :
    ∃ child, qzi mask (fuel, ws, history) child ∧ ql0 mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := q14g xm
  have hy : ws.getD b 0 = y := q14g ym
  let v := q13e d x y
  have p := q8r tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := qy9 saveY y (qy9 saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, qkf v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := qif (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨q7z (qlp (qlp nd saveX x) saveY y)
      (fun h => fn (qjy saveX x ws _ (qjy saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (qkf v rest).toFinset
    rw [qaq, qht nd xy he]
    exact tail
theorem qft {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : ql0 mask target state) :
    target ∈ state.2.1 ∨ ∃ child, qzi mask state child ∧ ql0 mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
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
    · exact qaa nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← q14g xm, same, q14g ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact q92 nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : q13e d y x ∉ insert y (insert x U) := by
        rw [qey d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (q13e d y x) U) := by
        rw [qey d y x]; exact tail
      exact q92 nd width cap eq' xy.symm (by omega) fresh' tail'
theorem q65 (base : List Nat) (token : Nat) : (qp8 base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then qp8 ws (token >>> 1)
      else w :: qp8 ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem qmy (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (qp8 base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [qp8]⟩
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
    · change (if code &&& 1 == 0 then qp8 ws (code >>> 1)
        else w :: qp8 ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem qj7 {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : qto i j mask)
    (all : ∀ w ∈ S, qto i j w) : qto i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [qto, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [qto, q13e, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem q86 {i : Nat} (mt : q1cg mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def qtp (rows : Nat) : Nat := 2 ^ rows - 1
theorem q1cy (v : BitVec rows) : (~~~v).toNat = qtp rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem q5e {bank : List Nat} {w : Nat}
    (av : qbw mask bank w) : quq mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩
theorem q88 (bank : List (BitVec rows)) (i : Nat) :
    qbw (qtp rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def qne (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => qne m g n s ∨
    (∃ a ∈ s, qne m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, qne m g n (insert (q13e d a b) s))
theorem qj4 {m g : Nat} {n s q} (sub : s ⊆ q) (h : qne m g n s) : qne m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)
abbrev qjb (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m
def q19s (m : Nat) (s : Finset (Nat)) := s.filter (qjb m)
def qdz (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m
theorem q1d7 {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (q19s m (insert a s)).card = (q19s m s).card + (if qjb m a then 1 else 0) := by
  by_cases f : qjb m a <;> simp [q19s,Finset.filter_insert,f,ha]
theorem q1dg (m a : Nat) (s : Finset (Nat)) :
    (q19s m (insert a s)).card ≤ (q19s m s).card + (if qjb m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [q1d7 old]
theorem q1df (m a : Nat) (s : Finset (Nat)) :
    qdz m (insert a s) = insert (a &&& m) (qdz m s) := Finset.image_insert ..
theorem q1by {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem qpx (m a b : Nat) (d : Bool) :
    q13e d a b &&& m = q13e d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [q13e, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem q1db {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    qjb m (mask ^^^ a) ↔ qjb m a := by
  unfold qjb
  rw [q1by sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
theorem q1ci {m a b : Nat} {d : Bool} (ha : qjb m a) (hb : qjb m b) :
    qjb m (q13e d a b) := by
  unfold qjb at *
  rw [qpx]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [q13e, ha, hb]
theorem qny {m a b : Nat} {d : Bool} (h : qjb m a ∨ qjb m b) :
    q13e d a b &&& m = 0 ∨ q13e d a b &&& m = m ∨
      q13e d a b &&& m = a &&& m ∨ q13e d a b &&& m = b &&& m := by
  rw [qpx]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := qfv m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [q13e, *, top1, top2, right1, right2]
def q99 (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (qdz m s))
theorem qij {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ qjb m goal) :
    ∃ n, n+(q19s m s).card ≤ k ∧ qne m (goal &&& m) n (q99 m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [q19s, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ q99 m {goal}
      simp [q99,qdz]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [q1d7 nn] at cap
    have card := q1dg m a u
    have old : a &&& m ∈ q99 m (insert a u) := by simp [q99,q1df]
    have sub : q99 m u ⊆ q99 m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : qjb m a
    · have ff := (q1db submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,qj4 ?_ built⟩
      intro w hw
      simp only [q99,q1df,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (q1db submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,qj4 ?_ built⟩)⟩
      intro w hw
      simp only [q99,q1df,Finset.mem_insert] at hw ⊢
      rw [q1by submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := q13e d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(q19s m (insert v u)).card ≤ k at cap
    rw [q1d7 nn] at cap
    have ca := q1dg m a (insert b u)
    have cb := q1dg m b u
    by_cases simple : qjb m a ∨ qjb m b
    · have budget : n + (q19s m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : qjb m a <;> by_cases fb : qjb m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : qjb m v := q1ci fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,qj4 ?_ built⟩
      intro w hw
      simp only [q99,q1df,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := qny (d := d) simple
        tauto
      · tauto
    · have fa : ¬qjb m a := fun h => simple (Or.inl h)
      have fb : ¬qjb m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,qj4 ?_ built⟩)⟩
      · simp [q99,q1df]
      · simp [q99,q1df]
      · intro w hw
        simp only [q99,q1df,Finset.mem_insert] at hw ⊢
        rw [qpx] at hw
        tauto
theorem q6x {mask : Nat} {bank : List Nat} {v : Nat} :
    qkg mask bank v = true ↔ qbw mask bank v := by
  simp [qkg, qbw, or_assoc]
theorem q60 {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : qkh mask bank v a b = true) : quq mask bank v := by
  simp only [qkh, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, q6x] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩
theorem q0 (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : qkv mask bank (q9v mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change qkv mask bank
      (if needed.contains (w &&& mask) && !qkg mask bank (w &&& mask) &&
          qkh mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: q9v mask needed recipes ((w &&& mask) :: bank)
      else q9v mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨q60 (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _
theorem qc6 (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    qop mask words = (q19s mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : qx5 mask w = true ↔ qjb mask w := by
      simp [qx5, qjb]
    change (if qx5 mask w then qop mask ws + 1 else qop mask ws) = _
    rw [List.toFinset_cons, q1d7 fresh, ih nd.2]
    by_cases h : qjb mask w
    · simp [h, bool.mpr h]
    · have no : qx5 mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
theorem qer {mask : Nat} {roots first second : List Nat}
    (left : qkv mask roots first)
    (right : qkv mask (first ++ roots) second) :
    qkv mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : qkv mask bank vals) : qkv mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨qjw (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right
theorem q9f {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : qne mask goal n pool) (supply : ∀ w ∈ pool, qbw mask bank w) :
    ∃ values, values.length ≤ n ∧ qkv mask bank values ∧
      qbw mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : quq mask bank w)
        (tail : qne mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ qkv mask bank values ∧
          qbw mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, qbw mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact q5w (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := q13e d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [q13e]⟩
theorem q37 {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : q1d9 bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : ql0 mask target state) :
    qiq target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := q9v cut (qed cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - qop cut ws < minimum then
      if (qg8 cut stock ws).length + (fuel - qop cut ws) < minimum then
        if (qed cut stock ws history).length + (fuel - qop cut ws) < minimum then
          (replay.length + (fuel - qop cut ws) < minimum) &&
            ws.all (fun w => qkg cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬qjb cut target := by simpa [qjb, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := qij live cut submask pn
  rw [← qc6 cut nd] at hn
  change n + qop cut ws ≤ k at hn
  have supply : ∀ w ∈ q99 cut ws.toFinset, qbw cut (replay ++ stock) w := by
    intro w hw
    simp only [q99, qdz, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact q6x.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := q9f build supply
  have both := qer (q0 cut _ history.reverse stock) built
  have hit : qbw cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact q5w (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem q4u {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (known : q1d8 bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : ql0 mask target state) :
    qgk target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (qiq target state bound || qgk target bounds state) = false
    rw [q37 (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
def qgi (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem qp7 (f : (Fin rows → Bool)) (i : Fin rows) :
    (qgi f).getLsbD i.val = f i := by
  simp only [qgi, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem qpv (a b : (Fin rows → Bool)) :
    qgi (fun i => a i && b i) = qgi a &&& qgi b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, qp7 a ⟨i, hi⟩, qp7 b ⟨i, hi⟩, qp7 _ ⟨i, hi⟩]
theorem qww (a b : (Fin rows → Bool)) :
    qgi (fun i => a i || b i) = qgi a ||| qgi b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, qp7 a ⟨i, hi⟩, qp7 b ⟨i, hi⟩, qp7 _ ⟨i, hi⟩]
def qpy (f : (Fin rows → Bool)) : Nat := (qgi f).toNat
def q16c (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  qpy fun i => word.testBit (sourceIndex i).val
theorem qq7 : qpy (fun _ : Fin rows => false) = 0 := by
  have eq : qgi (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [qp7 _ ⟨i, hi⟩]
    simp
  simp [qpy, eq]
theorem qhp (sourceIndex : Fin rows → Fin rows) : q16c sourceIndex 0 = 0 := by
  simpa [q16c] using (qq7 (rows := rows))
theorem qjt (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q16c sourceIndex (a &&& b) = q16c sourceIndex a &&& q16c sourceIndex b := by
  simp only [q16c, Nat.testBit_and, qpy, qpv, BitVec.toNat_and]
theorem qog (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q16c sourceIndex (a ||| b) = q16c sourceIndex a ||| q16c sourceIndex b := by
  simp only [q16c, Nat.testBit_or, qpy, qww, BitVec.toNat_or]
theorem qk3 (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q16c sourceIndex (a ^^^ b) = q16c sourceIndex a ^^^ q16c sourceIndex b := by
  have eq : qgi (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      qgi (fun i => a.testBit (sourceIndex i).val) ^^^
      qgi (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, qp7 _ ⟨i, hi⟩, qp7 _ ⟨i, hi⟩, qp7 _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [q16c, qpy, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem q4 (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : q1d9 oldMask bank src minimum)
    (masks : q16c sourceIndex newMask = oldMask)
    (goal : q16c sourceIndex dst = src)
    (supply : ∀ w ∈ roots, qbw oldMask bank (q16c sourceIndex w)) :
    q1d9 newMask roots dst minimum := by
  apply qz8 (q16c sourceIndex) (qhp sourceIndex) masks
    (fun w => by rw [qk3, masks]) (qjt sourceIndex) (qog sourceIndex) supply
  rwa [goal]
theorem qkm (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (q16c sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  qp7 _ i
theorem q8t (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (q16c sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (qgi _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem qk8 (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : q1cg (qtp rows) a) (bb : q1cg (qtp rows) b)
    (eq : q16c sourceIndex a = q16c sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [qkm, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, qtp, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
theorem q14o (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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
theorem q1cm (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1cs (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1dc (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1dd (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
def qh3 (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem qk4 {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : qh3 goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := q13e op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (qdy tail).2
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
    · exact q14o goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q1cm a b e i h1 h2 h3) (fun e i h1 h2 h3 => q1cs a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact q14o goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q1dc a b e i h1 h2 h3) (fun e i h1 h2 h3 => q1dd a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)
theorem qf2 {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
        · exact ⟨a, Finset.mem_insert_self .., q1cm a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q1cs a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., q1dc a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q1dd a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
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
def full : ℕ := 22300745198530623141535718272648361505980415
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
def rowM : ℕ := 5445847423328601499764522166702896582657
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
def qh0 (w : (Nat × Nat × Nat)) : Nat := w.1
def qka (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
theorem qo {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : qka mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    qh0 entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [qka, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, qto p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [qh0, e] using hx)
    simpa [hw, qto] using h
  have agree := qj7 live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [qto, tp, falseBit] at agree
theorem q4j {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (qka mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map qh0).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact qo (List.all_eq_true.mp ok entry mem) sub live
theorem qbe {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : qis mask target)
    (masked : ∀ w ∈ stock, q1cg mask w)
    (ok : witnesses.all (qka mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : qis cut (target &&& cut))
    (supplies : ∀ w ∈ stock, qbw cut cutStock (w &&& cut))
    (known : q1d9 cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (q19s cut (witnesses.map qh0).toFinset).card) :
    q1d9 mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := q5x masked build hit proper
  have subW := q4j ok sub live
  have subFlat : q19s cut (witnesses.map qh0).toFinset ⊆ q19s cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬qjb cut target := by simpa [qjb, qis] using cutProper
  obtain ⟨n, budget, built⟩ := qij live cut submask pf
  have starts : ∀ w ∈ q99 cut S, qbw cut cutStock w := by
    intro w hw
    simp only [q99, qdz, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys,len,built',out⟩ := q9f built starts
  have lower := known ys built' out
  omega
def q59 (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
def q10h (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ q16c select mask = mask ∧ q16c select goal = goal
def q1b1 (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def qoe (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem qd9 : qoe (fun _ => 0) := by
  simp [qoe]
theorem qi2 {f g : Nat → Nat} (hf : qoe f) (hg : qoe g) :
    qoe (fun w => f w ||| g w) := by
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
theorem qa8 (mask n : Nat) : qoe (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem q9h (mask n : Nat) : qoe (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem qc3 (move : (List (Nat × Nat) × List (Nat × Nat))) : qoe (q1b1 move) := by
  obtain ⟨left, right⟩ := move
  unfold q1b1
  apply qi2
  · induction left with
    | nil => exact qd9
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qi2 (qa8 part count) ih
  · induction right with
    | nil => exact qd9
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qi2 (q9h part count) ih
def q197 (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (q1b1 step w)) move) w
theorem qgx : qoe id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem qcg {f g : Nat → Nat} (hf : qoe f) (hg : qoe g) :
    qoe (fun w => f (g w)) := by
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
theorem qaf (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : qoe (q197 move) := by
  induction move with
  | nil => exact qgx
  | cons op ops ih =>
    change qoe (fun w => q197 ops (q1b1 op w))
    exact qcg ih (qc3 op)
theorem qdc (select : Fin rows → Fin rows) : qoe (q16c select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (q16c select w).testBit ii.val = true ↔ _
    rw [qkm]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (q16c select (2 ^ (select ii).val)).testBit ii.val = true
      rw [qkm, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (q16c select (2^j)).testBit ii.val = true at bit
      rw [qkm, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [q8t _ _ _ (Nat.le_of_not_gt inside)]
    simp [q8t _ _ _ (Nat.le_of_not_gt inside)]
theorem qh {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : q1cg (qtp rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q197 move (2 ^ i.val) = q16c select (2 ^ i.val))
    {w : Nat} (masked : q1cg mask w) : q197 move w = q16c select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [qaf, qdc]
  have source {j : Nat} (bit : w.testBit j = true) :
      q197 move (2^j) = q16c select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, qtp, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem qdw {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      q16c select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (q16c select (2 ^ j.val)).testBit pos.val = _
    rw [qkm, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [q8t _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem q5r {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : q1cg (qtp rows) mask)
    (gm : q1cg mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q197 move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : q197 move mask = mask) (sameGoal : q197 move goal = goal) :
    q10h mask goal select ∧ ∀ w, q1cg mask w → q197 move w = q16c select w := by
  have agree {w : Nat} (hw : q1cg mask w) : q197 move w = q16c select w :=
    qh bm (fun i h => (basis i h).trans (qdw left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [q1cg])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem qhv {mask w : Nat} (bm : q1cg (qtp rows) mask)
    (bw : q1cg mask w) : q1cg (qtp rows) w := by
  unfold q1cg at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem q6k {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : q10h mask goal select) (maskBounds : q1cg (qtp rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, q1cg mask w) :
    LiveWord mask goal k t (S.image (q16c select)) := by
  let f := q16c select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : q1cg mask a) (mb : q1cg mask b) :
      f a = f b → a = b :=
    qk8 select auto.1 (qhv maskBounds ma) (qhv maskBounds mb)
  have proper {a : Nat} (ma : q1cg mask a) (ha : qis mask a) :
      qis mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [q1cg]) (eq.trans (qhp select).symm)),
      fun eq => ha.2 (inj ma (by simp [q1cg]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : q1cg mask v)
      (ms : ∀ w ∈ S, q1cg mask w) : f v ∉ S.image f := by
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
    have mv : q1cg mask v := by
      apply qiu (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, q1cg mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change q16c select (mask ^^^ a) = _
      rw [qk3, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := q13e op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : q1cg mask v := by
      apply qiu (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, q13e]⟩
    have hnew : ∀ w ∈ insert v U, q1cg mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = q13e op (f a) (f b) := by
      cases op
      · exact qjt ..
      · exact qog ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht
def qec (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => qkf (q197 m w) next) ws
theorem qjf {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, q197 m w = q16c select w) :
    (qec m ws).toFinset = ws.toFinset.image (q16c select) := by
  induction ws with
  | nil => simp [qec]
  | cons w ws ih =>
    change (qkf (q197 m w) (qec m ws)).toFinset = _
    rw [qaq, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def qrs (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0
def qoo (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows
theorem qdn (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (qoo w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (qoo w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]
def qmx (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := qoo w chart.val
def q18j (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (qrs chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (qrs chart (12+i.val)) = false)
def ql2 (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (q18j goal c) (by unfold q18j; infer_instance)
theorem qe5 {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : ql2 goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    q18j goal c := by
  subst chart
  unfold q18j
  exact of_decide_eq_true ok
theorem qfn (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (qmx chart w).testBit i = w.testBit (qrs chart i) := by
  exact qdn w chart.val i (by rw [chart.property]; exact hi)
theorem qvz {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : q18j goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (qrs chart i) = true := ok.1 ⟨i,hi⟩
theorem qvu {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : q18j goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (qrs chart (12+i)) = false := ok.2 ⟨i,hi⟩
theorem q6r {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : q18j goal chart) (nd : ws.Nodup) (kw : qh3 goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (qmx chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (qrs chart p) (qrs chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (qmx chart w))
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
      exact (rectangle _ _ _ _ (qvz ok hp) (qvz ok hp') (qvu ok hn)
        (qvu ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (qvz ok (show q/12 < 12 by omega))
        (qvu ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (qvz ok hp) (qvu ok hn)).2
      change (label (q/12) (q % 12)).testBit (qrs chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (qrs chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (qmx chart w) (q/12) (q % 12) hp hn
        ((qfn chart w (by omega)).trans h.1)
        ((qfn chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw
theorem qj5 {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : q18j goal chart) (tight : ws.length = fuel + 1)
    (viable : ql0 mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (qmx chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (qdy live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact q6r ok nd (qk4 live hk)
def qep {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem q8z {α : Type} (word : Nat) (cont : Nat → α) :
    qep word cont = cont word := by cases word <;> rfl
def qc9 (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => qep w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem q5u (words : List Nat) (cont : List Nat → Bool) :
    qc9 words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change qep w (fun v => qc9 ws (fun rest => cont (v :: rest))) = _
    rw [q8z, ih]
def q9i (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    qep (fuel - qop mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        qc9 (qg8 mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            qc9 (qcj mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                qc9 (q9v mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => qkg mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)
theorem q3f (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    q9i target state bound = qiq target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [q9i, qiq, q5u, q8z, Nat.blt_eq]
def q8e (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => q9i target state bound || later) bounds
theorem q4h (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    q8e target bounds state = qgk target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (q9i target state bound || q8e target bounds state) =
      (qiq target state bound || qgk target bounds state)
    rw [q3f, ih]
def q9k (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (qh0 entry))
def qxc (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (qmt stock fuel token) else none
      else (previous (parent - 1)).bind (qkt mask token)) (fuel + 1)) i
def q1c7 (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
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
               | some m => saved.2.1 == qec m state.2.1
def qf5 (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      qep (p &&& w) (fun up =>
        qep (n &&& w) (fun down =>
          rest up down &&
            qep (p ^^^ up) (fun offP =>
              qep (if directed then n else n ^^^ down) (rest offP))))) ws
theorem qk2 {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem q5 {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : qf5 directed ws positive negative = false) :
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
      qep (positive &&& w) (fun up =>
        qep (negative &&& w) (fun down =>
          qf5 directed ws up down &&
            qep (positive ^^^ up) (fun offP =>
              qep (if directed then negative else negative ^^^ down)
                (qf5 directed ws offP))))) = false at fail
    simp only [q8z, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := qk2 hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply qk2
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
theorem q3x {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : q1cg mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    qf5 directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : qf5 directed ws goal (mask ^^^ goal) = false := by
    cases h : qf5 directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := q5 openPair
  have pm := q86 goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => q86 goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := qj7 live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,qto] using agree w (List.mem_toFinset.mp hw))
    simp [qto, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := qf2 live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same
def qbg (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      qep tag.1 (fun up => qep tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use
theorem q5m (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    qbg tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change qep a (fun up => qep b (fun down =>
      qbg rest (fun tail => use ((up,down)::tail)))) = _
    simp only [q8z, ih]
def qx (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2
def qe4 (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))
def qdb (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      qep (qx directed full tag) (fun column =>
        more (fun acc =>
          qep (acc.1 ||| column) (fun once =>
            qep (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              qep (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use
theorem q7f (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : qdb directed full tags use =
    use (tags.foldr (fun tag acc => qe4 acc (qx directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change qep (qx directed full tag) (fun column =>
      qdb directed full tags (fun acc =>
        qep (acc.1 ||| column) (fun once =>
          qep (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            qep (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [q8z, ih]
    rfl
def qk9 (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      qep (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0
def qbb (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else qx directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else qx directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  qep ((rest ||| qx directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [q1cc sample.1 18 (qk9 missing)])
def qcm (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)
theorem qf8 {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : q1cg mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : qcm mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := qj7 live ((q86 masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, qto] using pair)
    simp [qto, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := qf2 live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair
def qr9 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (qmx c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !qf5 true ws goal (mask ^^^ goal)
         else !qf5 false ws goal (mask ^^^ goal))))
def qfo (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1
def qjm (n fuel token : Nat) : Bool :=
  qfo n (token / 4 % 3) (token % 4) > (fuel-1) + 1
def q13t (ws : List Nat) (op keep x y : Nat) : List Nat :=
  qy9 (op == 2 || keep.testBit 1) y (qy9 (keep.testBit 0) x ws)
def qhh (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x
def q9g (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, qkf out (q13t ws op keep x y), (out,x,y) :: history)
theorem q3g {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    q9g mask state a b op keep x y (qhh mask op x y) =
      qkt mask (qmq a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := q5t (a := a) hb hop hk
  simp only [qkt, keepEq, opEq, aEq, bEq]
  rfl
def qik (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, q1cc positive width i, q1cc negative width i) :: next (i+1)) stock) 0
def qk5 (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token
def qj6 (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank
def qea (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank
def qjz (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (qhh mask op x.1 y.1, qhh full op x.2.1 y.2.1, qhh full op x.2.2 y.2.2)
  qea tag (qj6 (op == 2 || keep.testBit 1) y.1 (qj6 (keep.testBit 0) x.1 bank))
def qfm (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then qk5 root token
      else qjz mask (qtp width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags
def qdp (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& qtp 512) ||| (tail <<< 512)) ws
def qdu (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n
def qkb (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))
def qb4 (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    qep code (fun code =>
      qep (code &&& 511) (fun p =>
        qep (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))
theorem qge {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (qdp ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& qtp 512) ||| (qdp ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [qtp, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, qtp, Nat.testBit_two_pow_sub_one, past, ih hi]
theorem qhd {length i : Nat} (inside : i < length) :
    (qdu length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (qdu length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]
def q4a (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  qep (qdp state.2.1) (fun packed =>
    qep (qdu n) (fun marks =>
      qbg tags (fun tags =>
    qep (qtp sample.2) (fun full =>
      qdb false full tags (fun normal =>
        qdb true full tags (fun tight =>
          let visit := fun a b op retains =>
            qep (state.2.1.getD a 0) (fun x =>
              qep (state.2.1.getD b 0) (fun y =>
                qep (qhh mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  qep (qhh full op xs.1 ys.1) (fun up =>
                    qep (qhh full op xs.2 ys.2) (fun down =>
                      qq2 0 retains (fun keep =>
                        let token := qmq a b op keep
                        if qjm n state.1 token then true else
                          let directed := qfo n op keep == (state.1-1)+1
                          let pairs := qbb sample full normal tight xs ys (up,down) directed op keep
                          let erased := qkb a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if qb4 mask goal packed marks erased out directed pairs then true
                          else match q9g mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => qc9 ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || qr9 mask goal chart cut child)))))))
          qq2 0 n (fun a =>
            visit a a 2 2 && qq2 (a+1) (n-(a+1)) (fun b =>
              qq2 0 2 (fun op => visit a b op 4)))))))))
def qjx (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem q95 {mask : Nat} {ws : List Nat} (ok : qjx mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, q1cg mask w := by
  simp only [qjx, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
def qfs (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => qc9 ws (fun forced =>
      qjx mask forced && q4a mask goal chart cut
        (q1c7 count states moves links (i+1)) (fuel, forced, history) sample (tags i))
def qcn (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  qq2 0 (2^stock.length) fun token =>
    let state := qmt stock fuel token
    !q9k witnesses state.2.1 || qr9 mask goal chart cut state || reference token state
theorem qfa {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q1cg mask goal) (chartOK : ∀ c, chart = some c → q18j goal c)
    (viable : ql0 mask goal state) (noCut : cut state = false) :
    qr9 mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (qdy live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [qr9, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := q3x (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (qmx c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : ql0 mask goal (fuel,ws,[]) := viable
        have ok := qj5 (chartOK c opt) tight vt
        simp [ok]
    simp [qr9, fit, hz, tight, dir, noCut, noChart]
  · have sep := q3x (directed := false) masked live (by simp)
    simp [qr9, fit, hz, tight, sep, noCut]
theorem q6a (w : Nat) (ws : List Nat) :
    (qkf w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: qkf w ws).length = _
    split <;> simp [ih]
theorem qa6 (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (qy9 keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [qy9]
theorem qf6 {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qkt mask token state = some child)
    (wide : qjm state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := qy9 b y (qy9 a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, qkf z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, qkf z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (qkf z rest).length > fuel - 1 + 1
  rw [q6a]
  have h1 := qa6 a x ws
  have h2 := qa6 b y (qy9 a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
theorem qki {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ qy9 keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [qy9, nd.mem_erase_iff, and_comm] using h
  · simpa [qy9] using h
theorem qfg {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (qy9 keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd
theorem q3 {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : qb4 mask goal (qdp ws) (qdu ws.length)
      (qkb a b left right) out directed pairs = true) :
    qcm mask goal directed
      (out :: qy9 right (ws.getD b 0) (qy9 left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [q8z, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := qki (qfg nd left (ws.getD a 0)) later
  have leftMem := qki nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (qkb a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [qkb, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := qdu ws.length
  let signal := qdp ws
  have mark : marks.testBit (512*i) = true := qhd inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, qge inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ qkb a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢
theorem qfb {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q1cg mask goal) (viable : ql0 mask goal child)
    (parent : state.2.1.Nodup) (eval : q9g mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    qb4 mask goal (qdp state.2.1) (qdu state.2.1.length)
      (qkb a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (qfo state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := q3 parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := q13t ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, qkf out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,qkf out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (qdy live).2
  change (qkf out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, q6a] at size
  have same : (out::bank).toFinset = (qkf out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, qab]
  have openBank := qf8 (pairs := pairs)
    (directed := qfo ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (qfo ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := qa6 (keep.testBit 0) x ws
    have second := qa6 (op == 2 || keep.testBit 1) y (qy9 (keep.testBit 0) x ws)
    change qfo ws.length op keep = (fuel-1)+1 at exactBudget
    unfold qfo at exactBudget
    dsimp only [bank, q13t] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)
theorem qku {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : q4a mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : qkt mask (qmq a b op keep) state = some child)
    (masked : q1cg mask goal) (viable : ql0 mask goal child) (nd : state.2.1.Nodup)
    (openChild : qr9 mask goal chart cut child = false) :
    ref (qmq a b op keep) child = true := by
  have narrow : qjm state.2.1.length state.1 (qmq a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := qf6 eval h
    obtain ⟨f,w,path⟩ := child
    simp [qr9, tooMany] at openChild
  simp only [q4a, q5m, q8z, q7f,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := qg3 checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := qg3 unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := q3g (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := qfb masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,q5u,early,openChild,Bool.or_false] using atKeep
  · have atB := qg3 binary (i := b) (by omega) (by omega)
    have atOp := qg3 atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := qg3 atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := q3g (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := qfb masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,q5u,early,openChild,Bool.or_false] using atKeep
theorem q8p {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qkt mask token state = some child)
    (masked : ∀ w ∈ state.2.1, q1cg mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, q1cg mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := qy9 (op == 2 || keep.testBit 1) y (qy9 (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, qkf z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, qkf z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : qbw mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : q1cg mask z := by
    apply qiu masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases qab.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply qjy (keep.testBit 0) x ws w
    exact qjy (op == 2 || keep.testBit 1) y _ w other
def qj9 (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, q10h mask goal select ∧
      ∀ w, q1cg mask w → q197 m w = q16c select w
def qsr (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray
def q2 {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& qtp width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q197 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q197 move mask = mask ∧ q197 move goal = goal
def q66 {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& qtp width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q197 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q197 move mask = mask ∧ q197 move goal = goal)
theorem qf {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : q66 mask goal entry = true) : q2 mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold q2
  exact of_decide_eq_true ok
theorem q6z {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (q66 mask goal) = true) :
    qj9 mask goal width (qsr cert) := by
  intro i m get
  simp only [qsr, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      qf (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, q5r left right bm gm basis mm mg⟩
theorem qn1 {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : q1cg (qtp width) mask)
    (valid : qj9 mask goal width moves)
    (masked : ∀ w ∈ state.2.1, q1cg mask w)
    (ok : q1c7 count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold q1c7 at ok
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
          have same : saved.2.1 = qec m state.2.1 := beq_iff_eq.mp last
          rw [same, qjf (fun w hw => agree w (masked w hw))]
          exact q6k auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
theorem qi0 {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : q1cg (qtp width) mask)
    (goalMask : q1cg mask goal)
    (chartOK : ∀ c, chart = some c → q18j goal c)
    (cutSound : ∀ s, ql0 mask goal s → cut s = false)
    (autos : qj9 mask goal width moves)
    (verified : qq2 0 count (qfs mask goal chart cut count
      (qxc mask stock fuel forest) moves links sample tags) = true):
    ∀ cap i saved, i < count → qxc mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := qxc mask stock fuel forest
    change states i = some s at stateEq
    have checked := qg3 verified (Nat.zero_le i) (by simpa using iBound)
    change qfs mask goal chart cut count states moves links sample tags i = true at checked
    simp only [qfs, stateEq, q5u, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := q95 checked.1
    have ok := checked.2
    have viable : ql0 mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [q4a, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases qft wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := qku ok ha legal eval goalMask cv nd (qfa goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := q8p eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      qn1 maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail
theorem qt0 {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1cg (qtp width) mask)
    (goalMask : q1cg mask goal) (proper : qis mask goal)
    (chartOK : ∀ c, chart = some c → q18j goal c)
    (autos : qj9 mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1cg mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (qka mask goal stock) = true)
    (known : q1d8 bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : qcn mask goal chart (q8e goal bounds) witnesses
      (q1c7 count (qxc mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : qq2 0 count (qfs mask goal chart (q8e goal bounds)
      count (qxc mask stock fuel forest) moves links sample tags) = true) :
    q1d9 mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := q5x stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := qmy stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := qmt stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : ql0 mask goal state := by
    refine ⟨(q65 stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : ql0 mask goal s) : q8e goal bounds s = false := by
    rw [q4h]
    exact q4u known submasks h
  have openRoot := qfa goalMask chartOK v (cutOpen _ v)
  have allowed : q9k witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact qo (List.all_eq_true.mp essential entry mem) sub live
  have checked := qg3 rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!q9k witnesses state.2.1 || qr9 mask goal chart (q8e goal bounds) state ||
    q1c7 count (qxc mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := qi0 maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, q1cg mask w := by
    intro w hw
    exact stockMasked _ ((q65 stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := qn1 maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan
def q8u (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := q1cc index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := q1cc data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)
def q7g (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem q1 {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, q1cg mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
theorem q77 {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => qkg oldMask old (rename w)) = true) :
    ∀ w ∈ new, qbw oldMask old (rename w) := by
  intro w hw
  exact q6x.mp (List.all_eq_true.mp h w hw)
def qjg {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def q1ap {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [qjg bank g]
theorem qje {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem qoa {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem qs8 {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem qkr {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (qjg bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [qjg, PEqualNP.CircuitLowerBounds.GateOp.eval, qoa, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qje bank i.val k
  · simp only [qjg, PEqualNP.CircuitLowerBounds.GateOp.eval, qs8, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qje bank i.val k
  · simp only [qjg, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, qje]
theorem qhm {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl q1ap bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (q1ap bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [q1ap, List.map_append, List.map_cons, List.map_nil,
        qkr bank i g (hfan g List.mem_cons_self).1]
    rw [ih (q1ap bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
theorem qid {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    quq (qtp rows) (bank.map BitVec.toNat) (qjg bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : qbw (qtp rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : qbw (qtp rows) (bank.map BitVec.toNat) (qtp rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact q5e (by simpa [qjg, qtp] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact q5e (by simpa [qjg] using q88 bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, q88 bank a, q88 bank b,
            Or.inl (by simp [qjg, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact q5e (by simpa [qjg] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact q5e (by simpa [qjg] using q88 bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, q88 bank a, q88 bank b,
            Or.inr (by simp [qjg, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [qjg] using q1cy (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, q88 bank a, by simpa [qjg] using q1cy (bank.getD a 0)⟩
theorem qol {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ qkv (qtp rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl q1ap bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := qjg bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (q1ap bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (q1ap bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [q1ap, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨qid bank g hg.1 hg.2, qeu ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem qjh {m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : q1d9 m1 b1 g1 min) : q1d9 m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h
theorem qha {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl q1ap raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hj
    · exact hp
  let u : Fin n := ⟨j / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let v : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
  have hjEq : m * u.val + v.val = j := Nat.div_add_mod j m
  have hbank := hRaw u v
  have hfg := hGoal u v
  have hbits := qhm raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← qje]
theorem qf4 {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : q1d9 (qtp (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := qol raw C.gates hfan
  let eb := C.gates.foldl q1ap raw
  have same : eb.getD C.output 0 = goal := qha raw goal A hRaw hGoal C hfan hrep
  have av : qbw (qtp (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega
theorem q18 {mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : q1d9 mask stock goal min) : q1d9 mask raw goal min := by
  have hs : ∀ w ∈ raw, qbw mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  intro values built available
  exact bound values (qeu hs built) (q5w (by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact Or.inr (Or.inr (List.mem_append_left _ h))
    · exact q5w (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (hs w h)
  ) available)
def q1de : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
def q1da : Nat := 0x2f22350c3
def q1c4 : Nat := 0x6006
abbrev q1c8 : Nat := q1da &&& q1c4
abbrev qfu : List Nat := q7g q1c4 q1de [0, 7, 8, 2]
def q1bu : (Nat × List Nat × Nat × Nat) := (q1c4, qfu, 3, q1c8)
def q1c1 : List (Nat × List Nat × Nat × Nat) := []
def q19q : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 14, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def quw : (Nat × Nat) := (0x68380401, 2)
def qg7 := q59 qfu []
def q183 : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x4 0x78a8a83 6 3 4 2 1 3
def q1bz : (Nat → Nat × Nat) := fun i => qko 3 7 0xc141418 i
def q1ct := qfm q1c4 2 (qik qfu 0xa5 0x99 2) 2 q1bz
def qvp := qxc q1c4 qfu 2 q1bz
def qkw : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q16r := qsr qkw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q140 : qj9 q1c4 q1c8 36 q16r := q6z (by decide +kernel)
def q15q := qfs q1c4 q1c8 q19q (q8e q1c8 q1c1) 4 qvp q16r q183 quw q1ct
def qwy (token : Nat) : Bool :=
  let s := qmt qfu 2 token
  !q9k qg7 s.2.1 || qr9 q1c4 q1c8 q19q (q8e q1c8 q1c1) s ||
  q1c7 4 qvp q16r q183 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qff : qq2 0 16 qwy = true := by decide +kernel
theorem q16e : qcn q1c4 q1c8 q19q (q8e q1c8 q1c1) qg7 (q1c7 4 qvp q16r q183 0) qfu 2 = true := qff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxh : qq2 0 4 q15q = true := by decide +kernel
theorem qx7 : qq2 0 4 q15q = true := qxh
theorem q10o : q1d8 q1c1 := show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17k : q1d9 q1c4 qfu q1c8 3 := by
  apply qt0 _ _ _ _ q140 _ _ _ q10o _ q16e qx7
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qfu; decide +kernel
  · decide +kernel
  · simp only [q1c1, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def q1bw : Nat := 0x249000
abbrev q1ch : Nat := q1da &&& q1bw
abbrev qe9 : List Nat := q7g q1bw q1de [2, 6, 9, 3]
def q1cp : (Nat × List Nat × Nat × Nat) := (q1bw, qe9, 3, q1ch)
def q1bt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d651345038d2d548a2481c61440c204f300 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13s : q1d9 q1bw qe9 q1ch 3 := by
  apply q4 q1bt q17k
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q1cz : Nat := 0x28000a
abbrev q1c3 : Nat := q1da &&& q1cz
abbrev qfp : List Nat := q7g q1cz q1de [0, 7, 9, 3]
def q1d4 : (Nat × List Nat × Nat × Nat) := (q1cz, qfp, 3, q1c3)
def q1bx (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65124503ce3554cc2ca2481c6144083040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q169 : q1d9 q1cz qfp q1c3 3 := by
  apply q4 q1bx q17k
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q1c5 : Nat := 0x3003000
abbrev q1bq : Nat := q1da &&& q1c5
abbrev qfi : List Nat := q7g q1c5 q1de [2, 6, 7, 4]
def q1ce : (Nat × List Nat × Nat × Nat) := (q1c5, qfi, 3, q1bq)
def q1d2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da5d65544d24503ce2d960a2481c61440c204d300 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10r : q1d9 q1c5 qfi q1bq 3 := by
  apply q4 q1d2 q17k
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q1c0 : Nat := 0xa280000
abbrev q1c9 : Nat := q1da &&& q1c0
abbrev qe8 : List Nat := q7g q1c0 q1de [3, 7, 9, 4]
def q1cb : (Nat × List Nat × Nat × Nat) := (q1c0, qe8, 3, q1c9)
def q1co (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6985d65124503ce34c2d96ca2481c61440c2053540 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12i : q1d9 q1c0 qe8 q1c9 3 := by
  apply q4 q1co q17k
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q1cd : Nat := 0x6186
abbrev q1cq : Nat := q1da &&& q1cd
abbrev qeb : List Nat := q7g q1cd q1de [0, 1, 7, 8, 2]
def q1d1 : (Nat × List Nat × Nat × Nat) := (q1cd, qeb, 4, q1cq)
def q1cn : List (Nat × List Nat × Nat × Nat) := [q1bu]
def q133 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 14, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 8, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def qsf : (Nat × Nat) := (0x1a0e04038040e0681c10070101c1001, 7)
def qgl := q59 qeb []
def q165 : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x5 0x9c3c9606a14 6 3 5 3 1 3
def q1cw : (Nat → Nat × Nat) := fun i => qko 3 8 0xe0c8c0a8a0 i
def q1c6 := qfm q1cd 7 (qik qeb 0x70e03c701 0x486f21292 7) 3 q1cw
def qtc := qxc q1cd qeb 3 q1cw
def qiw : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q171 := qsr qiw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11g : qj9 q1cd q1cq 36 q171 := q6z (by decide +kernel)
def q13n := qfs q1cd q1cq q133 (q8e q1cq q1cn) 5 qtc q171 q165 qsf q1c6
def qzy (token : Nat) : Bool :=
  let s := qmt qeb 3 token
  !q9k qgl s.2.1 || qr9 q1cd q1cq q133 (q8e q1cq q1cn) s ||
  q1c7 5 qtc q171 q165 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qg4 : qq2 0 32 qzy = true := by decide +kernel
theorem q112 : qcn q1cd q1cq q133 (q8e q1cq q1cn) qgl (q1c7 5 qtc q171 q165 0) qeb 3 = true := qg4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwx : qq2 0 5 q13n = true := by decide +kernel
theorem quc : qq2 0 5 q13n = true := qwx
theorem q1a5 : q1d8 q1cn := qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) q17k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15d : q1d9 q1cd qeb q1cq 4 := by
  apply qt0 _ _ _ _ q11g _ _ _ q1a5 _ q112 quc
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qeb; decide +kernel
  · decide +kernel
  · simp only [q1cn, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1bv : Nat := 0x7007
abbrev q1cv : Nat := q1da &&& q1bv
abbrev qdo : List Nat := q7g q1bv q1de [0, 6, 7, 8, 2]
def q1cu : (Nat × List Nat × Nat × Nat) := (q1bv, qdo, 4, q1cv)
def q1d3 : List (Nat × List Nat × Nat × Nat) := [q1bu]
def q12a : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 12, 14, 0, 0, 0, 0, 0, 0, 0, 0, 2, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def qr0 : (Nat × Nat) := (0x6838040e068040400, 4)
def qhy := q59 qdo []
def q17b : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x2 0x2e0d 4 2 5 1 1 2
def q1cr : (Nat → Nat × Nat) := fun i => qko 1 5 0x1a i
def q1cl := qfm q1bv 4 (qik qdo 0xcc213 0xa5a05 4) 3 q1cr
def qu7 := qxc q1bv qdo 3 q1cr
def qjd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65544d24503c10802ca2481c61440cd38c 6 i.val)
def q8h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65544d24503c10802ca2481c61440cd38c 6 i.val)
def qjl : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffff8ff8, 0), (0x4, 11), (0x1, 12), (0x2, 13)], [(0x2000, 11), (0x1000, 12), (0x4000, 13)])], qjd, q8h)]
def q1b7 := qsr qjl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16u : qj9 q1bv q1cv 36 q1b7 := q6z (by decide +kernel)
def q1b3 := qfs q1bv q1cv q12a (q8e q1cv q1d3) 1 qu7 q1b7 q17b qr0 q1cl
def qv1 (token : Nat) : Bool :=
  let s := qmt qdo 3 token
  !q9k qhy s.2.1 || qr9 q1bv q1cv q12a (q8e q1cv q1d3) s ||
  q1c7 1 qu7 q1b7 q17b 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qg2 : qq2 0 32 qv1 = true := by decide +kernel
theorem q1a4 : qcn q1bv q1cv q12a (q8e q1cv q1d3) qhy (q1c7 1 qu7 q1b7 q17b 0) qdo 3 = true := qg2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrv : qq2 0 1 q1b3 = true := by decide +kernel
theorem qts : qq2 0 1 q1b3 = true := qrv
theorem q16d : q1d8 q1d3 := qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) q17k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13y : q1d9 q1bv qdo q1cv 4 := by
  apply qt0 _ _ _ _ q16u _ _ _ q16d _ q1a4 qts
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qdo; decide +kernel
  · decide +kernel
  · simp only [q1d3, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1d6 : Nat := 0x16580
abbrev q1br : Nat := q1da &&& q1d6
abbrev qfl : List Nat := q7g q1d6 q1de [1, 7, 8, 10, 2]
def q1d5 : (Nat × List Nat × Nat × Nat) := (q1d6, qfl, 4, q1br)
def q1cj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65544d244f30734b24614a4040c2048380 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q172 : q1d9 q1d6 qfl q1br 4 := by
  apply q4 q1cj q15d
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q1d0 : Nat := 0x32032
abbrev q1c2 : Nat := q1da &&& q1d0
abbrev qe3 : List Nat := q7g q1d0 q1de [0, 7, 10, 11, 2]
def q1ca (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65544d23ce30134b289205447183084400 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17a : q1d9 q1d0 qe3 q1c2 4 := by
  apply q4 q1ca q15d
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q1cx : Nat := 0x240249
abbrev q1bs : Nat := q1da &&& q1cx
abbrev qf9 : List Nat := q7g q1cx q1de [0, 1, 6, 9, 3]
def q1cf : (Nat × List Nat × Nat × Nat) := (q1cx, qf9, 4, q1bs)
def q1ck (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65134503ce35548c2ca209187144083001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b9 : q1d9 q1cx qf9 q1bs 4 := by
  apply q4 q1ck q15d
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q185 : Nat := 0x28028a
abbrev q1a1 : Nat := q1da &&& q185
abbrev qbx : List Nat := q7g q185 q1de [0, 1, 7, 9, 3]
def q15b : (Nat × List Nat × Nat × Nat) := (q185, qbx, 4, q1a1)
def q15u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65124503ce3554cc2ca2091c6144083040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqr : q1d9 q185 qbx q1a1 4 := by
  apply q4 q15u q15d
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q142 : Nat := 0x2c000b
abbrev q10c : Nat := q1da &&& q142
abbrev qcr : List Nat := q7g q142 q1de [0, 6, 7, 9, 3]
def q15a : (Nat × List Nat × Nat × Nat) := (q142, qcr, 4, q10c)
def q12v (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d651140f38d3150cb289213047185112002 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qya : q1d9 q142 qcr q10c 4 := by
  apply q4 q12v q15d
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q18f : Nat := 0x3003003
abbrev q19d : Nat := q1da &&& q18f
abbrev q9y : List Nat := q7g q18f q1de [0, 2, 6, 7, 4]
def q12w : (Nat × List Nat × Nat × Nat) := (q18f, q9y, 4, q19d)
def q10a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da5d65544d24503ce2d9341289207185103098300 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxq : q1d9 q18f q9y q19d 4 := by
  apply q4 q10a q13y
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q145 : Nat := 0x30030c0
abbrev q166 : Nat := q1da &&& q145
abbrev q9r : List Nat := q7g q145 q1de [1, 2, 6, 7, 4]
def q18y : (Nat × List Nat × Nat × Nat) := (q145, q9r, 4, q166)
def q16f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da5d65544d24503ce2d9347289205103081018306 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwp : q1d9 q145 q9r q166 4 := by
  apply q4 q16f q13y
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q1au : Nat := 0x6006006
abbrev q13u : Nat := q1da &&& q1au
abbrev qd6 : List Nat := q7g q1au q1de [0, 2, 7, 8, 4]
def q15h : (Nat × List Nat × Nat × Nat) := (q1au, qd6, 4, q13u)
def q174 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6d85d65544d24503cc2ce34a2481da6461440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwu : q1d9 q1au qd6 q13u 4 := by
  apply q4 q174 q15d
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q10f : Nat := 0x7007000
abbrev q17z : Nat := q1da &&& q10f
abbrev qa7 : List Nat := q7g q10f q1de [2, 6, 7, 8, 4]
def q15t : (Nat × List Nat × Nat × Nat) := (q10f, qa7, 4, q17z)
def q18z (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6d759551349140f2ca2593481c615a3840c2058300 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs9 : q1d9 q10f qa7 q17z 4 := by
  apply q4 q18z q15d
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q11e : Nat := 0x240249000
abbrev q1bi : Nat := q1da &&& q11e
abbrev qcs : List Nat := q7g q11e q1de [2, 3, 6, 9, 5]
def q14f : (Nat × List Nat × Nat × Nat) := (q11e, qcs, 4, q1bi)
def q14b (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e281f75c6da6585d651345038d2ca2553e120718510308101231e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quj : q1d9 q11e qcs q1bi 4 := by
  apply q4 q14b q13y
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q15y : Nat := 0x28028000a
abbrev q12g : Nat := q1da &&& q15y
abbrev qbp : List Nat := q7g q15y q1de [0, 3, 7, 9, 5]
def q15j : (Nat × List Nat × Nat × Nat) := (q15y, qbp, 4, q12g)
def q1ar (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e281e75c6da6585d65124503ce34c2d50e128920718510201305f 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt7 : q1d9 q15y qbp q12g 4 := by
  apply q4 q1ar q13y
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q181 : Nat := 0x36036
abbrev q16p : Nat := q1da &&& q181
abbrev qb5 : List Nat := q7g q181 q1de [0, 7, 8, 10, 11, 2]
def q16s : (Nat × List Nat × Nat × Nat) := (q181, qb5, 4, q16p)
def qfj := q59 qb5 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu8 : q1d9 q181 qb5 q16p 4 := by
  apply qbe (witnesses := qfj) (cut := q1d0)
  · unfold qis; decide +kernel
  · exact q1 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qis; decide +kernel
  · exact q77 (old := qe3) (by decide +kernel)
  · exact q17a
  · decide +kernel
def q19z : Nat := 0x71c7
abbrev q1be : Nat := q1da &&& q19z
abbrev qbr : List Nat := q7g q19z q1de [0, 1, 6, 7, 8, 2]
def q136 : (Nat × List Nat × Nat × Nat) := (q19z, qbr, 5, q1be)
def q11m : List (Nat × List Nat × Nat × Nat) := [q1d1, q1cu]
def qy7 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 1, 7, 12, 14, 0, 0, 0, 0, 0, 0, 2, 8, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def qmw : (Nat × Nat) := (0x1a0e04038040e068301a07040181000, 7)
def qfx := q59 qbr []
def qr7 : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x1100142 0x10102c7841a30e4038 5 2 10 3 1 2
def q13a : (Nat → Nat × Nat) := fun i => qko 3 13 0x840e463c41a21c0 i
def q13g := qfm q19z 7 (qik qbr 0x3c70082c301 0x26339801190 7) 4 q13a
def qo0 := qxc q19z qbr 4 q13a
def qhc : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def quo := qsr qhc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxo : qj9 q19z q1be 36 quo := q6z (by decide +kernel)
def qy5 := qfs q19z q1be qy7 (q8e q1be q11m) 5 qo0 quo qr7 qmw q13g
def qos (token : Nat) : Bool :=
  let s := qmt qbr 4 token
  !q9k qfx s.2.1 || qr9 q19z q1be qy7 (q8e q1be q11m) s ||
  q1c7 5 qo0 quo qr7 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa4 : qq2 0 64 qos = true := by decide +kernel
theorem qun : qcn q19z q1be qy7 (q8e q1be q11m) qfx (q1c7 5 qo0 quo qr7 0) qbr 4 = true := qa4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpr : qq2 0 5 qy5 = true := by decide +kernel
theorem qqb : qq2 0 5 qy5 = true := qpr
theorem qyw : q1d8 q11m := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) q13y) q15d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qql : q1d9 q19z qbr q1be 5 := by
  apply qt0 _ _ _ _ qxo _ _ _ qyw _ qun qqb
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qbr; decide +kernel
  · decide +kernel
  · simp only [q11m, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1a7 : Nat := 0xe38e
abbrev q130 : Nat := q1da &&& q1a7
abbrev qc7 : List Nat := q7g q1a7 q1de [0, 1, 7, 8, 9, 2]
def qeo := q59 qc7 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw5 : q1d9 q1a7 qc7 q130 4 := by
  apply qbe (witnesses := qeo) (cut := q1cd)
  · unfold qis; decide +kernel
  · exact q1 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qis; decide +kernel
  · exact q77 (old := qeb) (by decide +kernel)
  · exact q15d
  · decide +kernel
def q1bc : Nat := 0x1c7007
abbrev q13p : Nat := q1da &&& q1bc
abbrev qbc : List Nat := q7g q1bc q1de [0, 2, 6, 7, 8, 3]
def q1ac : (Nat × List Nat × Nat × Nat) := (q1bc, qbc, 5, q13p)
def q10z : List (Nat × List Nat × Nat × Nat) := [q1cu]
def qyx : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 14, 0, 0, 0, 0, 0, 0, 0, 0, 13, 2, 18, 19, 20, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def qm1 : (Nat × Nat) := (0xa038240e06838040e068302601010040400, 8)
def qf0 := q59 qbc []
def qtq : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x3 0xeeb8f 4 2 5 1 1 2
def q187 : (Nat → Nat × Nat) := fun i => qko 2 7 0x363c i
def q1b5 := qfm q1bc 8 (qik qbc 0xf00609f807 0xc4932c402813 8) 4 q187
def qn2 := qxc q1bc qbc 4 q187
def qh2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65535124503c10802ca2481c61440cd38c 6 i.val)
def q7c (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65535124503c10802ca2481c61440cd38c 6 i.val)
def qgw : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffe78ff8, 0), (0x80000, 1), (0x4, 11), (0x1, 12), (0x2, 13)], [(0x100000, 1), (0x2000, 11), (0x1000, 12), (0x4000, 13)])], qh2, q7c)]
def qt1 := qsr qgw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr2 : qj9 q1bc q13p 36 qt1 := q6z (by decide +kernel)
def qwt := qfs q1bc q13p qyx (q8e q13p q10z) 2 qn2 qt1 qtq qm1 q1b5
def qm0 (token : Nat) : Bool :=
  let s := qmt qbc 4 token
  !q9k qf0 s.2.1 || qr9 q1bc q13p qyx (q8e q13p q10z) s ||
  q1c7 2 qn2 qt1 qtq 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qch : qq2 0 64 qm0 = true := by decide +kernel
theorem qsa : qcn q1bc q13p qyx (q8e q13p q10z) qf0 (q1c7 2 qn2 qt1 qtq 0) qbc 4 = true := qch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpl : qq2 0 2 qwt = true := by decide +kernel
theorem qlk : qq2 0 2 qwt = true := qpl
theorem qzf : q1d8 q10z := qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) q13y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt5 : q1d9 q1bc qbc q13p 5 := by
  apply qt0 _ _ _ _ qr2 _ _ _ qzf _ qsa qlk
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qbc; decide +kernel
  · decide +kernel
  · simp only [q10z, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1at : Nat := 0x2cb00b
abbrev q17q : Nat := q1da &&& q1at
abbrev qbo : List Nat := q7g q1at q1de [0, 2, 6, 7, 9, 3]
def q12o : (Nat × List Nat × Nat × Nat) := (q1at, qbo, 6, q17q)
def q164 : List (Nat × List Nat × Nat × Nat) := [q15a, q1cp, q1d4]
def qyi : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 21, 0, 0, 0, 0, 0, 0, 0, 0, 13, 3, 15, 18, 19, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def qmd : (Nat × Nat) := (0x2615090541e1501854240c078301a0c018302601068040601090000600, 13)
def qee := q59 qbo []
def qz1 : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x31200000b52c1002b1002839c400000009861500000001e300159001410013100121408003c40f 0x1f63478071c620ecca933146c079831c60ca196345cca1601c44041101e50ca9331e280a9201e40070462090c50c0080e4b23620b8caaa3143807ad01234044b01028020832810040401c14074301104ca3d03ed40f5d03b680eaf039540dcf036240d6702f980ba202d1c07c601b0805c000f 10 4 12 5 1 4
def q18n : (Nat → Nat × Nat) := fun i => qko 6 17 0xc68f01c781d81881b03cd83a031a2cca18650b01c581b80ca9063c801e400f22071006c001e280894020c0205008281a80ca0803e001b000e860704022181701940203c0 i
def q1ab := qfm q1at 13 (qik qbo 0x3c01e0000e078c3c001f 0x32246a582c2408990225 13) 5 q18n
def qoq := qxc q1at qbo 5 q18n
def qi8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65543c34504ce3412ca2481c6144482300 6 i.val)
def q69 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65543c34504ce3412ca2481c6144482300 6 i.val)
def qh4 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffff36ff5, 0), (0x8000, 4), (0x2, 11), (0x8, 15)], [(0x80000, 4), (0x1000, 11), (0x40000, 15)])], qi8, q69)]
def qxn := qsr qh4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw8 : qj9 q1at q17q 36 qxn := q6z (by decide +kernel)
def qx1 := qfs q1at q17q qyi (q8e q17q q164) 32 qoq qxn qz1 qmd q1ab
def qmi (token : Nat) : Bool :=
  let s := qmt qbo 5 token
  !q9k qee s.2.1 || qr9 q1at q17q qyi (q8e q17q q164) s ||
  q1c7 32 qoq qxn qz1 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qad : qq2 0 64 qmi = true := by decide +kernel
theorem qtn : qcn q1at q17q qyi (q8e q17q q164) qee (q1c7 32 qoq qxn qz1 0) qbo 5 = true := qad
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpc : qq2 0 16 qx1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qk7 : qq2 16 16 qx1 = true := by decide +kernel
theorem qgg : qq2 0 32 qx1 = true := (@q67 0 16 16 qx1 qpc qk7)
theorem qo8 : qq2 0 32 qx1 = true := qgg
theorem qus : q1d8 q164 := qgo (qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) q169) q13s) qya
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwo : q1d9 q1at qbo q17q 6 := by
  apply qt0 _ _ _ _ qw8 _ _ _ qus _ qtn qo8
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qbo; decide +kernel
  · decide +kernel
  · simp only [q164, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q163 : Nat := 0x2cb2c0
abbrev q17l : Nat := q1da &&& q163
abbrev q9p : List Nat := q7g q163 q1de [1, 2, 6, 7, 9, 3]
def q1b8 : (Nat × List Nat × Nat × Nat) := (q163, q9p, 6, q17l)
def q1av (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65544d24503ce34c2ca2051030812401c6 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzu : q1d9 q163 q9p q17l 6 := by
  apply q4 q1av qwo
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q1aq : Nat := 0x34d00d
abbrev q107 : Nat := q1da &&& q1aq
abbrev qay : List Nat := q7g q1aq q1de [0, 2, 6, 8, 9, 3]
def q18e : (Nat × List Nat × Nat × Nat) := (q1aq, qay, 6, q107)
def q124 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65535124500cd0802ca2481c61443c138c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv7 : q1d9 q1aq qay q107 6 := by
  apply q4 q124 qwo
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q14d : Nat := 0x34d340
abbrev q15v : Nat := q1da &&& q14d
abbrev qa3 : List Nat := q7g q14d q1de [1, 2, 6, 8, 9, 3]
def q16i (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d655351245024d2062ca1c51030813c038c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxf : q1d9 q14d qa3 q15v 6 := by
  apply q4 q16i qwo
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q15e : Nat := 0x38038e
abbrev q12p : Nat := q1da &&& q15e
abbrev qbk : List Nat := q7g q15e q1de [0, 1, 7, 8, 9, 3]
def q15p : (Nat × List Nat × Nat × Nat) := (q15e, qbk, 4, q12p)
def q19g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d649140f38d5154cc2ca2091c6144083040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qul : q1d9 q15e qbk q12p 4 := by
  apply q4 q19g qw5
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q13r : Nat := 0x38e00e
abbrev q153 : Nat := q1da &&& q13r
abbrev q9x : List Nat := q7g q13r q1de [0, 2, 7, 8, 9, 3]
def q12y : (Nat × List Nat × Nat × Nat) := (q13r, q9x, 5, q153)
def q184 : List (Nat × List Nat × Nat × Nat) := [q1bu, q1d4]
def qxp : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 14, 21, 1, 1, 1, 1, 1, 1, 1, 1, 1, 13, 2, 3, 15, 19, 20, 13, 13, 13, 13, 13, 13], rfl⟩
def qm3 : (Nat × Nat) := (0x2815098541e1501854260e010382601, 7)
def qez := q59 q9x []
def quz : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x2 0xad17 4 2 6 1 1 2
def q170 : (Nat → Nat × Nat) := fun i => qko 1 6 0x2e i
def q17h := qfm q13r 7 (qik q9x 0x3c780c04301 0x3298849480a 7) 4 q170
def qmz := qxc q13r q9x 4 q170
def qi4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d638f3524505154cc2ca2481c6144083040 6 i.val)
def q58 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d638f3524505154cc2ca2481c6144083040 6 i.val)
def qhj : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffc71ff3, 0), (0x4, 1), (0x8000, 5), (0x2000, 6), (0x4000, 7)], [(0x8, 1), (0x100000, 5), (0x80000, 6), (0x200000, 7)])], qi4, q58)]
def qtz := qsr qhj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyg : qj9 q13r q153 36 qtz := q6z (by decide +kernel)
def qqh := qfs q13r q153 qxp (q8e q153 q184) 1 qmz qtz quz qm3 q17h
def qq1 (token : Nat) : Bool :=
  let s := qmt q9x 4 token
  !q9k qez s.2.1 || qr9 q13r q153 qxp (q8e q153 q184) s ||
  q1c7 1 qmz qtz quz 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb8 : qq2 0 64 qq1 = true := by decide +kernel
theorem qz0 : qcn q13r q153 qxp (q8e q153 q184) qez (q1c7 1 qmz qtz quz 0) q9x 4 = true := qb8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnk : qq2 0 1 qqh = true := by decide +kernel
theorem qmb : qq2 0 1 qqh = true := qnk
theorem qsz : q1d8 q184 := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) q169) q17k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtw : q1d9 q13r q9x q153 5 := by
  apply qt0 _ _ _ _ qyg _ _ _ qsz _ qz0 qmb
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold q9x; decide +kernel
  · decide +kernel
  · simp only [q184, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q18k : Nat := 0x7007007
abbrev q17d : Nat := q1da &&& q18k
abbrev qd8 : List Nat := q7g q18k q1de [0, 2, 6, 7, 8, 4]
def q12d : (Nat × List Nat × Nat × Nat) := (q18k, qd8, 6, q17d)
def q141 : List (Nat × List Nat × Nat × Nat) := [q1cu, q12w, q15h, q15t, q1ce]
def qxr : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 14, 25, 0, 0, 0, 0, 0, 0, 0, 13, 2, 24, 26, 13, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def qoy : (Nat × Nat) := (0x34190c0641a1901064340e06838040e0c0301a0c0680404010c0000400, 13)
def qe1 := q59 qd8 []
def qyb : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x2210021178c007440068c00644000018100000589510000050513000003c80f 0x160105807189345cca1501c4d8812628c4ca5101d3c070c010280d0902814070501d1cca4601e10072131d040ab403eb80f5403b400ead039380dcd0362c0d6802f8c0ba202d2007c301b0805c000f 10 4 12 5 1 4
def q143 : (Nat → Nat × Nat) := fun i => qko 5 17 0x12695328a80e58072a07606209b14440762074001c781b800d80020c035001a240a1203e0329200f10074a038401b000b800a8201e0 i
def q13j := qfm q18k 13 (qik qd8 0x3c001c0f0600cc3e000f 0x324534524c2088930245 13) 5 q143
def ql6 := qxc q18k qd8 5 q143
def qhn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da3825d65544d24503d93412ca2481c61440d8300 6 i.val)
def q5y (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da3825d65544d24503d93412ca2481c61440d8300 6 i.val)
def qhx : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffcffaff9, 0), (0x4002, 11), (0x4, 22)], [(0x2001000, 11), (0x1000000, 22)])], qhn, q5y)]
def qze := qsr qhx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs6 : qj9 q18k q17d 36 qze := q6z (by decide +kernel)
def qx2 := qfs q18k q17d qxr (q8e q17d q141) 25 ql6 qze qyb qoy q13j
def qpt (token : Nat) : Bool :=
  let s := qmt qd8 5 token
  !q9k qe1 s.2.1 || qr9 q18k q17d qxr (q8e q17d q141) s ||
  q1c7 25 ql6 qze qyb 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbn : qq2 0 64 qpt = true := by decide +kernel
theorem qyc : qcn q18k q17d qxr (q8e q17d q141) qe1 (q1c7 25 ql6 qze qyb 0) qd8 5 = true := qbn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp1 : qq2 0 16 qx2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qky : qq2 16 9 qx2 = true := by decide +kernel
theorem qg9 : qq2 0 25 qx2 = true := (@q67 0 16 9 qx2 qp1 qky)
theorem qp0 : qq2 0 25 qx2 = true := qg9
theorem qrp : q1d8 q141 := qgo (qgo (qgo (qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) q10r) qs9) qwu) qxq) q13y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qta : q1d9 q18k qd8 q17d 6 := by
  apply qt0 _ _ _ _ qs6 _ _ _ qrp _ qyc qp0
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qd8; decide +kernel
  · decide +kernel
  · simp only [q141, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q196 : Nat := 0xb2c000b
abbrev q10y : Nat := q1da &&& q196
abbrev qcq : List Nat := q7g q196 q1de [0, 3, 6, 7, 9, 4]
def q17n : (Nat × List Nat × Nat × Nat) := (q196, qcq, 6, q10y)
def q1bd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c69759445054f49338d6cc6192ca2481c61440c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv5 : q1d9 q196 qcq q10y 6 := by
  apply q4 q1bd qwo
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q114 : Nat := 0xb2cb000
abbrev q14r : Nat := q1da &&& q114
abbrev qc0 : List Nat := q7g q114 q1de [2, 3, 6, 7, 9, 4]
def q14t : (Nat × List Nat × Nat × Nat) := (q114, qc0, 5, q14r)
def q15g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c69759445065b60e2ca4d548920718510308134f300 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxl : q1d9 q114 qc0 q14r 5 := by
  apply q4 q15g qtw
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q11f : Nat := 0x13013013
abbrev q167 : Nat := q1da &&& q11f
abbrev qb6 : List Nat := q7g q11f q1de [0, 2, 6, 7, 10, 4]
def q11p : (Nat × List Nat × Nat × Nat) := (q11f, qb6, 6, q167)
def q135 : List (Nat × List Nat × Nat × Nat) := [q12w]
def qr8 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 16, 25, 28, 0, 0, 0, 0, 0, 0, 13, 4, 24, 13, 13, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def qp9 : (Nat × Nat) := (0xc070081c0c0641a190684008100c0301a0c0680408010c0000800, 12)
def qex := q59 qb6 []
def qqj : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0xb06a2a46810000098a246280000171000003e00f 0xf0282e3340e0282a3280901029314090080b3140a01d0801c34008416292c32927328333146c01e0c01d0701ca101231011a30080401c5292c416204531d123140502a0301202011010089d03e1d03d6d03b8003a300395d03770036160354d02f4602e1002d0d01f0601b200170000f 10 4 12 4 4 4
def q18i : (Nat → Nat × Nat) := fun i => qko 5 15 0xa1e14381f003a7c5100ea00848388070e0d802a083840482088408081e0 i
def q15z := qfm q11f 12 (qik qb6 0xf00cc030c0330f000f 0xa22445198a22198445 12) 5 q18i
def qng := qxc q11f qb6 5 q18i
def qhr (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7506da30d5d65544d245c3ce6192ca2481c61440c2001 6 i.val)
def q63 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7506da30d5d65544d245c3ce6192ca2481c61440c2001 6 i.val)
def qgf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7596da7185d65544d24413ce1002ca2481c614d0c240c 6 i.val)
def q6f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7596da7185d65544d24413ce1002ca2481c614d0c240c 6 i.val)
def qgz (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de74c6da40d5d65544d24403ce1012ca2481c61580c2719 6 i.val)
def q7x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7416da0045d65544d24593ce61c2ca2481c614d0c2310 6 i.val)
def qh6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da4045d65544d24593ce3412ca2481c61580c2300 6 i.val)
def q7d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da4045d65544d24593ce3412ca2481c61580c2300 6 i.val)
def qhz (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7596da04d5d65544d245c3ce1102ca2481c61580c200c 6 i.val)
def q5j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7506da7045d65544d244c3ce6002ca2481c614d0c2641 6 i.val)
def qhu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de74c6da0185d65544d24503ce11c2ca2481c614d0c2059 6 i.val)
def q5p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de74c6da0185d65544d24503ce11c2ca2481c614d0c2059 6 i.val)
def qhi (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7416da64d5d65544d24403ce60c2ca2481c61440c2710 6 i.val)
def q6g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7416da64d5d65544d24403ce60c2ca2481c61440c2710 6 i.val)
def qh7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7406da3185d65544d24413ce3592ca2481c61440c241c 6 i.val)
def q7h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7406da3185d65544d24413ce3592ca2481c61440c241c 6 i.val)
def qic (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7416da0045d65544d24593ce61c2ca2481c614d0c2310 6 i.val)
def q7m (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de74c6da40d5d65544d24403ce1012ca2481c61580c2719 6 i.val)
def qgd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7406da0445d65544d244c3ce3502ca2481c61580c265c 6 i.val)
def q6b (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7406da0445d65544d244c3ce3502ca2481c61580c265c 6 i.val)
def qi7 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfecfecffc, 0), (0x1, 1), (0x2000, 11), (0x10000, 12), (0x1000, 13)], [(0x2, 1), (0x1000000, 11), (0x10000000, 12), (0x2000000, 13)])], qhr, q63), ([([(0xfedfecfec, 0), (0x2000000, 3), (0x10, 9), (0x1, 12), (0x2, 15)], [(0x10000000, 3), (0x2000, 9), (0x1000, 12), (0x10000, 15)])], qgf, q6f), ([([(0xfecfecfec, 0), (0x10010, 9), (0x2002, 11), (0x1001, 16)], [(0x1000000, 20), (0x2000000, 25), (0x10000000, 27)])], qgz, q7x), ([([(0xffcfeefed, 0), (0x10000, 9), (0x2, 11), (0x10, 20)], [(0x2000000, 9), (0x1000, 11), (0x1000000, 20)])], qh6, q7d), ([([(0xfecfecfec, 0), (0x1, 1), (0x2000000, 3), (0x10, 9), (0x2000, 11), (0x2, 24)], [(0x10000, 4), (0x10001000, 12), (0x1000000, 20)])], qhz, q5j), ([([(0xfedffcfee, 0), (0x10, 9), (0x1000, 16), (0x1, 25)], [(0x2000, 9), (0x10000000, 16), (0x2000000, 25)])], qhu, q5p), ([([(0xfeefedffc, 0), (0x2000, 11), (0x1, 16), (0x2, 27)], [(0x1000000, 11), (0x10000, 16), (0x10000000, 27)])], qhi, q6g), ([([(0xfedfeeffc, 0), (0x1000, 13), (0x2, 15), (0x1, 28)], [(0x2000000, 13), (0x10000, 15), (0x10000000, 28)])], qh7, q7h), ([([(0xfecfecfec, 0), (0x10, 20), (0x1, 25), (0x2, 27)], [(0x2002000, 9), (0x1001000, 11), (0x10010000, 16)])], qic, q7m), ([([(0xfecfeefec, 0), (0x1000, 4), (0x10, 20), (0x2, 24), (0x1, 28)], [(0x10000, 4), (0x1000000, 20), (0x2000000, 24), (0x10000000, 28)])], qgd, q6b)]
def qyn := qsr qi7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsj : qj9 q11f q167 36 qyn := q6z (by decide +kernel)
def qxk := qfs q11f q167 qr8 (q8e q167 q135) 16 qng qyn qqj qp9 q15z
def qm5 (token : Nat) : Bool :=
  let s := qmt qb6 5 token
  !q9k qex s.2.1 || qr9 q11f q167 qr8 (q8e q167 q135) s ||
  q1c7 16 qng qyn qqj 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbq : qq2 0 64 qm5 = true := by decide +kernel
theorem qsp : qcn q11f q167 qr8 (q8e q167 q135) qex (q1c7 16 qng qyn qqj 0) qb6 5 = true := qbq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnd : qq2 0 16 qxk = true := by decide +kernel
theorem qpm : qq2 0 16 qxk = true := qnd
theorem qvh : q1d8 q135 := qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qxq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwl : q1d9 q11f qb6 q167 6 := by
  apply qt0 _ _ _ _ qsj _ _ _ qvh _ qsp qpm
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qb6; decide +kernel
  · decide +kernel
  · simp only [q135, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q16m : Nat := 0x130134c0
abbrev q18x : Nat := q1da &&& q16m
abbrev qdi : List Nat := q7g q16m q1de [1, 2, 6, 7, 10, 4]
def q19r (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65544d24503ce34c2c920510308a0401c6 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qye : q1d9 q16m qdi q18x 6 := by
  apply q4 q19r qwl
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q14a : Nat := 0x134d3000
abbrev q191 : Nat := q1da &&& q14a
abbrev qbt : List Nat := q7g q14a q1de [2, 3, 6, 7, 10, 4]
def q19l : (Nat × List Nat × Nat × Nat) := (q14a, qbt, 5, q191)
def q1az (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75b69755444f3934962ca25961c20718510308100d310 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvj : q1d9 q14a qbt q191 5 := by
  apply q4 q1az qt5
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q17f : Nat := 0x19659000
abbrev q14u : Nat := q1da &&& q17f
abbrev qae : List Nat := q7g q17f q1de [2, 3, 6, 9, 10, 4]
def q11y : (Nat × List Nat × Nat × Nat) := (q17f, qae, 6, q14u)
def q12z (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75a65751344e54d4962ca6c961c2071851030813c0310 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx0 : q1d9 q17f qae q14u 6 := by
  apply q4 q12z qwo
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q1al : Nat := 0x1a69a000
abbrev q16l : Nat := q1da &&& q1al
abbrev qc5 : List Nat := q7g q1al q1de [2, 3, 7, 9, 10, 4]
def q17t : (Nat × List Nat × Nat × Nat) := (q1al, qc5, 6, q16l)
def q144 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75a61751244e54c4d62ca3c93502071851030816c065c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz7 : q1d9 q1al qc5 q16l 6 := by
  apply q4 q144 qwo
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q178 : Nat := 0x34034d000
abbrev q12r : Nat := q1da &&& q178
abbrev qb0 : List Nat := q7g q178 q1de [2, 3, 6, 8, 9, 5]
def q11s : (Nat × List Nat × Nat × Nat) := (q178, qb0, 6, q12r)
def q13l (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e27dd71b6996145525d64d140d2ca24e3cc20718510308102085e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzl : q1d9 q178 qb0 q12r 6 := by
  apply q4 q13l qta
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q1ba : Nat := 0x4d3013000
abbrev q14h : Nat := q1da &&& q1ba
abbrev qdg : List Nat := q7g q1ba q1de [2, 4, 6, 7, 10, 5]
def q1aa : (Nat × List Nat × Nat × Nat) := (q1ba, qdg, 6, q14h)
def q15m (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e181d6da5df5957a25134913ce2d928961c20718510308d040310 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyp : q1d9 q1ba qdg q14h 6 := by
  apply q4 q15m qwl
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q16q : Nat := 0x659019000
abbrev q16t : Nat := q1da &&& q16q
abbrev qcz : List Nat := q7g q16q q1de [2, 4, 6, 9, 10, 5]
def q115 : (Nat × List Nat × Nat × Nat) := (q16q, qcz, 6, q16t)
def q11a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e07dd6995d655b71851349138d2ca26189e20718510308100f40c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvt : q1d9 q16q qcz q16t 6 := by
  apply q4 q11a qta
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q12s : Nat := 0x659640000
abbrev q10u : Nat := q1da &&& q12s
abbrev qan : List Nat := q7g q12s q1de [3, 4, 6, 9, 10, 5]
def q158 : (Nat × List Nat × Nat × Nat) := (q12s, qan, 6, q10u)
def q17j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e07dd6995d44d140f38d70c61b2ca5894952071851030818807a1 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwb : q1d9 q12s qan q10u 6 := by
  apply q4 q17j qwo
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q15i : Nat := 0x3e03e
abbrev q14x : Nat := q1da &&& q15i
abbrev qax : List Nat := q7g q15i q1de [0, 7, 8, 9, 10, 11, 2]
def q15r : List (Nat × List Nat × Nat × Nat) := [q16s]
def qtg : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 14, 16, 17, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 4, 5, 13, 15, 2, 2, 2, 2, 2, 2], rfl⟩
def qnw : (Nat × Nat) := (0x0, 0)
def qe0 := q59 qax []
def qxa : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def q12x : (Nat → Nat × Nat) := fun _ => (0,0)
def q1aj := qfm q15i 0 (qik qax 0x0 0x0 0) 4 q12x
def qo4 := qxc q15i qax 4 q12x
def qhs : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qvf := qsr qhs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsh : qj9 q15i q14x 36 qvf := q6z (by decide +kernel)
def qtr := qfs q15i q14x qtg (q8e q14x q15r) 0 qo4 qvf qxa qnw q1aj
def qpf (token : Nat) : Bool :=
  let s := qmt qax 4 token
  !q9k qe0 s.2.1 || qr9 q15i q14x qtg (q8e q14x q15r) s ||
  q1c7 0 qo4 qvf qxa 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qck : qq2 0 64 qpf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8s : qq2 64 64 qpf = true := by decide +kernel
theorem q73 : qq2 0 128 qpf = true := (@q67 0 64 64 qpf qck q8s)
theorem qqy : qcn q15i q14x qtg (q8e q14x q15r) qe0 (q1c7 0 qo4 qvf qxa 0) qax 4 = true := q73
theorem qoj : qq2 0 0 qtr = true := rfl
theorem qsb : q1d8 q15r := qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qu8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzd : q1d9 q15i qax q14x 5 := by
  apply qt0 _ _ _ _ qsh _ _ _ qsb _ qqy qoj
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qax; decide +kernel
  · decide +kernel
  · simp only [q15r, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q11o : Nat := 0xefb000
abbrev q17c : Nat := q1da &&& q11o
abbrev qcw : List Nat := q7g q11o q1de [2, 6, 7, 9, 10, 11, 3]
def q18p : (Nat × List Nat × Nat × Nat) := (q11o, qcw, 5, q17c)
def q12e (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da65850e2ca24845034c3c71851030815d64d2540 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt9 : q1d9 q11o qcw q17c 5 := by
  apply q4 q12e qzd
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q11j : Nat := 0x3bec0000
abbrev q17v : Nat := q1da &&& q11j
abbrev qaw : List Nat := q7g q11j q1de [3, 6, 7, 9, 10, 11, 4]
def q121 : (Nat × List Nat × Nat × Nat) := (q11j, qaw, 5, q17v)
def q14i (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de6944503ce34c2ca24875c6196c71851030815d6493540 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxv : q1d9 q11j qaw q17v 5 := by
  apply q4 q14i qzd
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q18a : Nat := 0x1c71c7
abbrev q17i : Nat := q1da &&& q18a
abbrev qbj : List Nat := q7g q18a q1de [0, 1, 2, 6, 7, 8, 3]
def q11i : (Nat × List Nat × Nat × Nat) := (q18a, qbj, 6, q17i)
def q10b : List (Nat × List Nat × Nat × Nat) := [q136, q1ac]
def qro : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 1, 7, 14, 0, 0, 0, 0, 0, 0, 13, 2, 8, 18, 19, 20, 13, 13, 13, 13, 13, 13], rfl⟩
def qlm : (Nat × Nat) := (0x0, 0)
def qeh := q59 qbj []
def qub : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def q12m : (Nat → Nat × Nat) := fun _ => (0,0)
def q19w := qfm q18a 0 (qik qbj 0x0 0x0 0) 5 q12m
def qo2 := qxc q18a qbj 5 q12m
def qh8 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qr3 := qsr qh8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quf : qj9 q18a q17i 36 qr3 := q6z (by decide +kernel)
def qri := qfs q18a q17i qro (q8e q17i q10b) 0 qo2 qr3 qub qlm q19w
def qnt (token : Nat) : Bool :=
  let s := qmt qbj 5 token
  !q9k qeh s.2.1 || qr9 q18a q17i qro (q8e q17i q10b) s ||
  q1c7 0 qo2 qr3 qub 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcf : qq2 0 64 qnt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91 : qq2 64 64 qnt = true := by decide +kernel
theorem q80 : qq2 0 128 qnt = true := (@q67 0 64 64 qnt qcf q91)
theorem qrc : qcn q18a q17i qro (q8e q17i q10b) qeh (q1c7 0 qo2 qr3 qub 0) qbj 5 = true := q80
theorem qpd : qq2 0 0 qri = true := rfl
theorem qqe : q1d8 q10b := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qt5) qql
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quy : q1d9 q18a qbj q17i 6 := by
  apply qt0 _ _ _ _ quf _ _ _ qqe _ qrc qpd
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qbj; decide +kernel
  · decide +kernel
  · simp only [q10b, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q156 : Nat := 0x34d34d
abbrev q13f : Nat := q1da &&& q156
abbrev qd4 : List Nat := q7g q156 q1de [0, 1, 2, 6, 8, 9, 3]
def q14l : (Nat × List Nat × Nat × Nat) := (q156, qd4, 6, q13f)
def qeg := q59 qd4 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qso : q1d9 q156 qd4 q13f 6 := by
  apply qbe (witnesses := qeg) (cut := q14d)
  · unfold qis; decide +kernel
  · exact q1 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qis; decide +kernel
  · exact q77 (old := qa3) (by decide +kernel)
  · exact qxf
  · decide +kernel
def q19c : Nat := 0x38e38e
abbrev q19m : Nat := q1da &&& q19c
abbrev qb2 : List Nat := q7g q19c q1de [0, 1, 2, 7, 8, 9, 3]
def q1a8 : (Nat × List Nat × Nat × Nat) := (q19c, qb2, 6, q19m)
def q19o : List (Nat × List Nat × Nat × Nat) := [q12y, q1d1, q15b]
def qr1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 14, 21, 1, 1, 1, 1, 1, 1, 1, 1, 13, 2, 8, 3, 9, 15, 19, 20, 13, 13, 13, 13], rfl⟩
def qnn : (Nat × Nat) := (0x0, 0)
def qf1 := q59 qb2 []
def qy2 : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def q19j : (Nat → Nat × Nat) := fun _ => (0,0)
def q1ae := qfm q19c 0 (qik qb2 0x0 0x0 0) 5 q19j
def qp2 := qxc q19c qb2 5 q19j
def qig : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qxi := qsr qig
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem que : qj9 q19c q19m 36 qxi := q6z (by decide +kernel)
def qu2 := qfs q19c q19m qr1 (q8e q19m q19o) 0 qp2 qxi qy2 qnn q1ae
def qpn (token : Nat) : Bool :=
  let s := qmt qb2 5 token
  !q9k qf1 s.2.1 || qr9 q19c q19m qr1 (q8e q19m q19o) s ||
  q1c7 0 qp2 qxi qy2 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qd3 : qq2 0 64 qpn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9e : qq2 64 64 qpn = true := by decide +kernel
theorem q6t : qq2 0 128 qpn = true := (@q67 0 64 64 qpn qd3 q9e)
theorem qwm : qcn q19c q19m qr1 (q8e q19m q19o) qf1 (q1c7 0 qp2 qxi qy2 0) qb2 5 = true := q6t
theorem qpg : qq2 0 0 qu2 = true := rfl
theorem qqz : q1d8 q19o := qgo (qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qqr) q15d) qtw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwr : q1d9 q19c qb2 q19m 6 := by
  apply qt0 _ _ _ _ que _ _ _ qqz _ qwm qpg
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qb2; decide +kernel
  · decide +kernel
  · simp only [q19o, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q1bb : Nat := 0x3cf00f
abbrev q18u : Nat := q1da &&& q1bb
abbrev qbz : List Nat := q7g q1bb q1de [0, 2, 6, 7, 8, 9, 3]
def q1b0 : List (Nat × List Nat × Nat × Nat) := [q12o, q18e]
def qrj : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 14, 21, 0, 0, 0, 0, 0, 0, 0, 13, 2, 3, 15, 18, 19, 20, 13, 13, 13, 13, 13], rfl⟩
def qnq : (Nat × Nat) := (0x0, 0)
def qdv := q59 qbz []
def qxs : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def q18q : (Nat → Nat × Nat) := fun _ => (0,0)
def q1bp := qfm q1bb 0 (qik qbz 0x0 0x0 0) 6 q18q
def qo1 := qxc q1bb qbz 6 q18q
def qgu : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qut := qsr qgu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qui : qj9 q1bb q18u 36 qut := q6z (by decide +kernel)
def qry := qfs q1bb q18u qrj (q8e q18u q1b0) 0 qo1 qut qxs qnq q1bp
def qpa (token : Nat) : Bool :=
  let s := qmt qbz 6 token
  !q9k qdv s.2.1 || qr9 q1bb q18u qrj (q8e q18u q1b0) s ||
  q1c7 0 qo1 qut qxs 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcv : qq2 0 64 qpa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q87 : qq2 64 64 qpa = true := by decide +kernel
theorem q5s : qq2 0 128 qpa = true := (@q67 0 64 64 qpa qcv q87)
theorem qy8 : qcn q1bb q18u qrj (q8e q18u q1b0) qdv (q1c7 0 qo1 qut qxs 0) qbz 6 = true := q5s
theorem qle : qq2 0 0 qry = true := rfl
theorem qqg : q1d8 q1b0 := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qv7) qwo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqf : q1d9 q1bb qbz q18u 7 := by
  apply qt0 _ _ _ _ qui _ _ _ qqg _ qy8 qle
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qbz; decide +kernel
  · decide +kernel
  · simp only [q1b0, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1ak : Nat := 0x3cf3c0
abbrev q182 : Nat := q1da &&& q1ak
abbrev qcb : List Nat := q7g q1ak q1de [1, 2, 6, 7, 8, 9, 3]
def q12c (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65544d24503ce34c2ca1440c20402481c6 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz6 : q1d9 q1ak qcb q182 7 := by
  apply q4 q12c qqf
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q104 : Nat := 0x4d34d3
abbrev q1a2 : Nat := q1da &&& q104
abbrev qaz : List Nat := q7g q104 q1de [0, 1, 2, 6, 7, 10, 3]
def q147 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d55164d244f39034c2c920a1c6143084040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzs : q1d9 q104 qaz q1a2 6 := by
  apply q4 q147 quy
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q15n : Nat := 0x6db01b
abbrev q15o : Nat := q1da &&& q15n
abbrev qdf : List Nat := q7g q15n q1de [0, 2, 6, 7, 9, 10, 3]
def q100 : (Nat × List Nat × Nat × Nat) := (q15n, qdf, 7, q15o)
def q10n (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d45564d244e3d034c2ca2481c61420c4040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qss : q1d9 q15n qdf q15o 7 := by
  apply q4 q10n qqf
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q10l : Nat := 0x75d740
abbrev q105 : Nat := q1da &&& q10l
abbrev qas : List Nat := q7g q10l q1de [1, 2, 6, 8, 9, 10, 3]
def q1af (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d354944f34b4861cc14458a0d008150800e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvg : q1d9 q10l qas q105 6 := by
  apply q4 q1af qso
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q19i : Nat := 0x79e01e
abbrev q17g : Nat := q1da &&& q19i
abbrev qd1 : List Nat := q7g q19i q1de [0, 2, 7, 8, 9, 10, 3]
def q110 : (Nat × List Nat × Nat × Nat) := (q19i, qd1, 6, q17g)
def q137 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d25433d130b4c134a248584407185502380 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx9 : q1d9 q19i qd1 q17g 6 := by
  apply q4 q137 qwr
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q113 : Nat := 0x71c7007
abbrev q18s : Nat := q1da &&& q113
abbrev qat : List Nat := q7g q113 q1de [0, 2, 3, 6, 7, 8, 4]
def q17u : (Nat × List Nat × Nat × Nat) := (q113, qat, 7, q18s)
def q10k : List (Nat × List Nat × Nat × Nat) := [q12d, q1ac, q1cu, q15t]
def qz9 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 14, 25, 0, 0, 0, 0, 0, 0, 0, 18, 13, 19, 2, 20, 24, 26, 18, 18, 18, 18, 18], rfl⟩
def qlh : (Nat × Nat) := (0x34190c064261906864340e0c038280e06838040e09830240c0683026010680404010d0003000090000400, 19)
def qeq := q59 qat []
def qtl : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x9a33040000092600240c44862000003c7000001d8800742e4400381000001b10006a2a3531251000904000000000011880000062cb88000000009280000000000111000000808000003c425804 0x1a1943331c69268cccd188143101c6d880d590191943003448050b64b0d3102931e4e628b00a9100e9f008532689d8a1080e2463445268840d0fb142e935572682e4b0c3150962932c40a8ca5418f263144a06a8c0a9000e9e00834c50540a06b141a6342ac68724d454961b63532c54418a4c310173142c06a500a8980e920081ac683a4b06b100831e0a62808020419a0532804650424b07b1a8c63416c54298a44b100732a0c63a10c50181a810085e0f6741cc88358005b 11 4 12 6 1 4
def q10t : (Nat → Nat × Nat) := fun i => qko 6 18 0x31030640c24d33334ccca3001cc40d3007b024d5e92cb00aac93478ca5e934a4c79e6289cc51e035798d2402a7a4d2103484075e6287c021e073024d52635498d1a62a498812314480d52634540a9201d48021206b024b01635064b0d620358d0162a058a4162004cd0832a04c74132814c50103504ca020080416c0 i
def q16z := qfm q113 19 (qik qat 0x1e00003e00780700071e000003fc00007f 0x1980322a0c98ae04420c44d08445000411 19) 6 q10t
def qm8 := qxc q113 qat 6 q10t
def qgp : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qwk := qsr qgp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrw : qj9 q113 q18s 36 qwk := q6z (by decide +kernel)
def qxd := qfs q113 q18s qz9 (q8e q18s q10k) 55 qm8 qwk qtl qlh q16z
def qm7 (token : Nat) : Bool :=
  let s := qmt qat 6 token
  !q9k qeq s.2.1 || qr9 q113 q18s qz9 (q8e q18s q10k) s ||
  q1c7 55 qm8 qwk qtl 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbf : qq2 0 64 qm7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9d : qq2 64 64 qm7 = true := by decide +kernel
theorem q6q : qq2 0 128 qm7 = true := (@q67 0 64 64 qm7 qbf q9d)
theorem qw0 : qcn q113 q18s qz9 (q8e q18s q10k) qeq (q1c7 55 qm8 qwk qtl 0) qat 6 = true := q6q
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qlt : qq2 0 16 qxd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qix : qq2 16 16 qxd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qk6 : qq2 32 16 qxd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qj1 : qq2 48 7 qxd = true := by decide +kernel
theorem qi1 : qq2 0 55 qxd = true := (@q67 0 32 23 qxd (@q67 0 16 16 qxd qlt qix) (@q67 32 16 7 qxd qk6 qj1))
theorem qlv : qq2 0 55 qxd = true := qi1
theorem qqw : q1d8 q10k := qgo (qgo (qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qs9) q13y) qt5) qta
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrd : q1d9 q113 qat q18s 7 := by
  apply qt0 _ _ _ _ qrw _ _ _ qqw _ qw0 qlv
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qat; decide +kernel
  · decide +kernel
  · simp only [q10k, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def q12f : Nat := 0xb2cb00b
abbrev q106 : Nat := q1da &&& q12f
abbrev qcx : List Nat := q7g q12f q1de [0, 2, 3, 6, 7, 9, 4]
def q13q : (Nat × List Nat × Nat × Nat) := (q12f, qcx, 7, q106)
def q18t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c69759445055b3c338b4d9341289207185102498300 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzo : q1d9 q12f qcx q106 7 := by
  apply q4 q18t qqf
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q17x : Nat := 0xd34d00d
abbrev q18c : Nat := q1da &&& q17x
abbrev qba : List Nat := q7g q17x q1de [0, 2, 3, 6, 8, 9, 4]
def q1b6 : (Nat × List Nat × Nat × Nat) := (q17x, qba, 6, q18c)
def qfr := q59 qba []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzr : q1d9 q17x qba q18c 6 := by
  apply qbe (witnesses := qfr) (cut := q1aq)
  · unfold qis; decide +kernel
  · exact q1 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qis; decide +kernel
  · exact q77 (old := qay) (by decide +kernel)
  · exact qv7
  · decide +kernel
def q12t : Nat := 0xf00f3c0
abbrev q14z : Nat := q1da &&& q12t
abbrev qaj : List Nat := q7g q12t q1de [1, 2, 6, 7, 8, 9, 4]
def q155 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c5da38859551b3c94d245934740b285103081018306 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzh : q1d9 q12t qaj q14z 7 := by
  apply q4 q155 qrd
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q11w : Nat := 0x130134d3
abbrev q13k : Nat := q1da &&& q11w
abbrev qar : List Nat := q7g q11w q1de [0, 1, 2, 6, 7, 10, 4]
def qfy := q59 qar []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqt : q1d9 q11w qar q13k 6 := by
  apply qbe (witnesses := qfy) (cut := q16m)
  · unfold qis; decide +kernel
  · exact q1 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qis; decide +kernel
  · exact q77 (old := qdi) (by decide +kernel)
  · exact qye
  · decide +kernel
def q1a9 : Nat := 0x134d3013
abbrev q103 : Nat := q1da &&& q1a9
abbrev qby : List Nat := q7g q1a9 q1de [0, 2, 3, 6, 7, 10, 4]
def q17y : (Nat × List Nat × Nat × Nat) := (q1a9, qby, 7, q103)
def q101 : List (Nat × List Nat × Nat × Nat) := [q11p, q19l]
def qst : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 16, 25, 28, 0, 0, 0, 0, 0, 0, 18, 13, 19, 4, 22, 24, 18, 18, 18, 18, 18, 18], rfl⟩
def qq8 : (Nat × Nat) := (0xc0702c1c020703019098641a190c0402c100684008100c030260c090301a0c098041a01020043000090000800, 20)
def qg1 := q59 qby []
def qva : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x1b1c958c0151005040000004889c04 0x180506ccd0580e3a64054650280d01808020100606808070a61c1593631258598d6c3154862910c405ccd8399a8632a0a63a10c50881b01012120f6c01cd00358005b 9 4 12 4 3 4
def q18d : (Nat → Nat × Nat) := fun i => qko 4 15 0x28c03960d283d8620166a2ca858e8b1410684070809085b0 i
def q10w := qfm q1a9 20 (qik qby 0xfc000e3c001c038003c70000003fc00003f 0x92204614090c97092286491a20485020409 20) 6 q18d
def qni := qxc q1a9 qby 6 q18d
def qhq (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7506da30d5d655449345c3ce6192ca2481c61440c2001 6 i.val)
def q5l (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7506da30d5d655449345c3ce6192ca2481c61440c2001 6 i.val)
def qgm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7596da7185d35545924413ce1002ca2481c614d0c240c 6 i.val)
def q6h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7596da7185d35545924413ce1002ca2481c614d0c240c 6 i.val)
def qgt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de74c6da40d5d25545934403ce1012ca2481c61580c2719 6 i.val)
def q6l (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7416da0045d35544964593ce61c2ca2481c614d0c2310 6 i.val)
def qir (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7416da0045d35544964593ce61c2ca2481c614d0c2310 6 i.val)
def q6o (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de74c6da40d5d25545934403ce1012ca2481c61580c2719 6 i.val)
def qin (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7406da0445d25544d644c3ce3502ca2481c61580c265c 6 i.val)
def q72 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7406da0445d25544d644c3ce3502ca2481c61580c265c 6 i.val)
def qgs : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfecf2cffc, 0), (0x40001, 1), (0x2000, 11), (0x10000, 12), (0x1000, 13)], [(0x80002, 1), (0x1000000, 11), (0x10000000, 12), (0x2000000, 13)])], qhq, q5l), ([([(0xfedb6cfec, 0), (0x2080000, 3), (0x10, 9), (0x1, 12), (0x2, 15)], [(0x10400000, 3), (0x2000, 9), (0x1000, 12), (0x10000, 15)])], qgm, q6h), ([([(0xfecb2cfec, 0), (0x40000, 4), (0x10010, 9), (0x2002, 11), (0x1001, 16)], [(0x80000, 1), (0x400000, 3), (0x1000000, 20), (0x2000000, 25), (0x10000000, 27)])], qgt, q6l), ([([(0xfecb2cfec, 0), (0x40000, 1), (0x80000, 3), (0x10, 20), (0x1, 25), (0x2, 27)], [(0x400000, 4), (0x2002000, 9), (0x1001000, 11), (0x10010000, 16)])], qir, q6o), ([([(0xfecbaefec, 0), (0x41000, 4), (0x10, 20), (0x2, 24), (0x1, 28)], [(0x410000, 4), (0x1000000, 20), (0x2000000, 24), (0x10000000, 28)])], qin, q72)]
def qvy := qsr qgs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvd : qj9 q1a9 q103 36 qvy := q6z (by decide +kernel)
def qyv := qfs q1a9 q103 qst (q8e q103 q101) 13 qni qvy qva qq8 q10w
def qod (token : Nat) : Bool :=
  let s := qmt qby 6 token
  !q9k qg1 s.2.1 || qr9 q1a9 q103 qst (q8e q103 q101) s ||
  q1c7 13 qni qvy qva 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qdj : qq2 0 64 qod = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8n : qq2 64 64 qod = true := by decide +kernel
theorem q7s : qq2 0 128 qod = true := (@q67 0 64 64 qod qdj q8n)
theorem qvw : qcn q1a9 q103 qst (q8e q103 q101) qg1 (q1c7 13 qni qvy qva 0) qby 6 = true := q7s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qln : qq2 0 13 qyv = true := by decide +kernel
theorem qli : qq2 0 13 qyv = true := qln
theorem qyl : q1d8 q101 := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qvj) qwl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy1 : q1d9 q1a9 qby q103 7 := by
  apply qt0 _ _ _ _ qvd _ _ _ qyl _ qvw qli
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qby; decide +kernel
  · decide +kernel
  · simp only [q101, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q16n : Nat := 0x1b01b01b
abbrev q15w : Nat := q1da &&& q16n
abbrev qci : List Nat := q7g q16n q1de [0, 2, 6, 7, 9, 10, 4]
def q132 : (Nat × List Nat × Nat × Nat) := (q16n, qci, 7, q15w)
def q154 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c69740459b5543c34d949134138b289207198142300 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrm : q1d9 q16n qci q15w 7 := by
  apply q4 q154 qy1
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q17p : Nat := 0x1b6c001b
abbrev q10m : Nat := q1da &&& q17p
abbrev qah : List Nat := q7g q17p q1de [0, 3, 6, 7, 9, 10, 4]
def q13x : (Nat × List Nat × Nat × Nat) := (q17p, qah, 7, q10m)
def q16k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75a5d44503ce55649334c6dc6192ca2481c61420c4001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr6 : q1d9 q17p qah q10m 7 := by
  apply q4 q16k qqf
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q173 : Nat := 0x33033cc0
abbrev q134 : Nat := q1da &&& q173
abbrev qce : List Nat := q7g q173 q1de [1, 2, 6, 7, 10, 11, 4]
def q19x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de6c769764d59551348f38624860c14b10375108a040710 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw6 : q1d9 q173 qce q134 6 := by
  apply q4 q19x qqt
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q177 : Nat := 0x2c02cb00b
abbrev q1ao : Nat := q1da &&& q177
abbrev qbs : List Nat := q7g q177 q1de [0, 2, 3, 6, 7, 9, 5]
def q123 : (Nat × List Nat × Nat × Nat) := (q177, qbs, 7, q1ao)
def q176 : List (Nat × List Nat × Nat × Nat) := [q12o, q15a, q14f, q15j, q1cp]
def qwe : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 21, 30, 31, 33, 0, 0, 0, 0, 0, 18, 13, 19, 3, 15, 18, 18, 18, 18, 18, 18, 18], rfl⟩
def qpz : (Nat × Nat) := (0x788406210987c1a1f090782615090541e1501854260c078301a0c090041a01018042600068000600, 18)
def qe2 := q59 qbs []
def qyr : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x2d3002c1002b1002a199251002418c4000000080c0069991001815c400001525040000000000003d400384001640010404 0x48c71102840071233444cd103344b9011b28420d0f82832070c01c2e070cb2a30c50b8083b8d8e62937880d3142c0a0a81214070481c0e0a078281c040281017880532a12c50401e0e0482828278d8962923880831e1a0c860290c0a02011060200e203c0fca037040bc001f 10 4 11 6 1 4
def q11r : (Nat → Nat × Nat) := fun i => qko 6 17 0x3203ecd24650fb34881a3ecd20050f83f031b2b8a55c40ab1455952ec517010b82854092a0dc0c6c1e290f1006c78305070103819060a43c403b2a1d8a0e078702438280c140a0443010182f03100207c0 i
def q16w := qfm q177 18 (qik qbs 0x3e000c7800c0380871c1e0000700003f 0xc1a24d1560a080b924913490209 18) 6 q11r
def qq5 := qxc q177 qbs 6 q11r
def qhg : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qt8 := qsr qhg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu0 : qj9 q177 q1ao 36 qt8 := q6z (by decide +kernel)
def qw4 := qfs q177 q1ao qwe (q8e q1ao q176) 38 qq5 qt8 qyr qpz q16w
def qoz (token : Nat) : Bool :=
  let s := qmt qbs 6 token
  !q9k qe2 s.2.1 || qr9 q177 q1ao qwe (q8e q1ao q176) s ||
  q1c7 38 qq5 qt8 qyr 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qau : qq2 0 64 qoz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8d : qq2 64 64 qoz = true := by decide +kernel
theorem q7r : qq2 0 128 qoz = true := (@q67 0 64 64 qoz qau q8d)
theorem qzn : qcn q177 q1ao qwe (q8e q1ao q176) qe2 (q1c7 38 qq5 qt8 qyr 0) qbs 6 = true := q7r
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qno : qq2 0 16 qw4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qiy : qq2 16 16 qw4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qjp : qq2 32 6 qw4 = true := by decide +kernel
theorem qhw : qq2 0 38 qw4 = true := (@q67 0 16 22 qw4 qno (@q67 16 16 6 qw4 qiy qjp))
theorem qp4 : qq2 0 38 qw4 = true := qhw
theorem qs3 : q1d8 q176 := qgo (qgo (qgo (qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) q13s) qt7) quj) qya) qwo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzt : q1d9 q177 qbs q1ao 7 := by
  apply qt0 _ _ _ _ qu0 _ _ _ qs3 _ qzn qp4
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qbs; decide +kernel
  · decide +kernel
  · simp only [q176, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q139 : Nat := 0x2cb2c000b
abbrev q119 : Nat := q1da &&& q139
abbrev qc1 : List Nat := q7g q139 q1de [0, 3, 4, 6, 7, 9, 5]
def q102 : (Nat × List Nat × Nat × Nat) := (q139, qc1, 7, q119)
def q11v (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e286079f75c69759445054f49338d6cc6192ca2481c61440c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqx : q1d9 q139 qc1 q119 7 := by
  apply q4 q11v qzt
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q11u : Nat := 0x34034d00d
abbrev q152 : Nat := q1da &&& q11u
abbrev qcy : List Nat := q7g q11u q1de [0, 2, 3, 6, 8, 9, 5]
def q125 : List (Nat × List Nat × Nat × Nat) := [q18e, q11s]
def quh : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 14, 21, 30, 33, 0, 0, 0, 0, 0, 0, 18, 2, 20, 3, 15, 32, 18, 18, 18, 18, 18, 18], rfl⟩
def qm4 : (Nat × Nat) := (0x0, 0)
def qfq := q59 qcy []
def qqv : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def q10e : (Nat → Nat × Nat) := fun _ => (0,0)
def q14j := qfm q11u 0 (qik qcy 0x0 0x0 0) 6 q10e
def qme := qxc q11u qcy 6 q10e
def qgn : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qqk := qsr qgn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyy : qj9 q11u q152 36 qqk := q6z (by decide +kernel)
def qwn := qfs q11u q152 quh (q8e q152 q125) 0 qme qqk qqv qm4 q14j
def qld (token : Nat) : Bool :=
  let s := qmt qcy 6 token
  !q9k qfq s.2.1 || qr9 q11u q152 quh (q8e q152 q125) s ||
  q1c7 0 qme qqk qqv 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qc4 : qq2 0 64 qld = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9j : qq2 64 64 qld = true := by decide +kernel
theorem q76 : qq2 0 128 qld = true := (@q67 0 64 64 qld qc4 q9j)
theorem qra : qcn q11u q152 quh (q8e q152 q125) qfq (q1c7 0 qme qqk qqv 0) qcy 6 = true := q76
theorem qnv : qq2 0 0 qwn = true := rfl
theorem qsl : q1d8 q125 := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qzl) qv7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw7 : q1d9 q11u qcy q152 7 := by
  apply qt0 _ _ _ _ qyy _ _ _ qsl _ qra qnv
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qcy; decide +kernel
  · decide +kernel
  · simp only [q125, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1bm : Nat := 0x3c000f00f
abbrev q14n : Nat := q1da &&& q1bm
abbrev qai : List Nat := q7g q1bm q1de [0, 2, 6, 7, 8, 9, 5]
def q188 : (Nat × List Nat × Nat × Nat) := (q1bm, qai, 7, q14n)
def q120 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e231d01e71b6996175953940a04d23d10e140b28920718534405f 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz4 : q1d9 q1bm qai q14n 7 := by
  apply q4 q120 qzt
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q111 : Nat := 0x3c03cf000
abbrev q190 : Nat := q1da &&& q111
abbrev qc8 : List Nat := q7g q111 q1de [2, 3, 6, 7, 8, 9, 5]
def q10p : (Nat × List Nat × Nat × Nat) := (q111, qc8, 7, q190)
def q11z (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e231275e71b6996175913944202ca3d526120718510308135301f 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr4 : q1d9 q111 qc8 q190 7 := by
  apply q4 q11z qw7
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q19u : Nat := 0x640659019
abbrev q19f : Nat := q1da &&& q19u
abbrev qd0 : List Nat := q7g q19u q1de [0, 2, 3, 6, 9, 10, 5]
def q118 : (Nat × List Nat × Nat × Nat) := (q19u, qd0, 7, q19f)
def q194 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e08627de75c6da6585d45564d244e3d034c2ca2481c61420c4040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzg : q1d9 q19u qd0 q19f 7 := by
  apply q4 q194 qw7
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q168 : Nat := 0x659019019
abbrev q12b : Nat := q1da &&& q168
abbrev qbd : List Nat := q7g q168 q1de [0, 2, 4, 6, 9, 10, 5]
def q116 : (Nat × List Nat × Nat × Nat) := (q168, qbd, 7, q12b)
def q16g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e040f7cc75a65759551371b49844e8a135e2ca2481c6142103040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvl : q1d9 q168 qbd q12b 7 := by
  apply q4 q16g qw7
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q18g : Nat := 0x659659000
abbrev q1a3 : Nat := q1da &&& q18g
abbrev qak : List Nat := q7g q18g q1de [2, 3, 4, 6, 9, 10, 5]
def q18w : List (Nat × List Nat × Nat × Nat) := [q115, q158]
def qxm : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[12, 21, 16, 28, 30, 33, 12, 12, 12, 12, 12, 12, 18, 24, 15, 27, 22, 34, 18, 18, 18, 18, 18, 18], rfl⟩
def qmp : (Nat × Nat) := (0x0, 0)
def qev := q59 qak []
def qt6 : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def q17m : (Nat → Nat × Nat) := fun _ => (0,0)
def q1bo := qfm q18g 0 (qik qak 0x0 0x0 0) 6 q17m
def qms := qxc q18g qak 6 q17m
def qh1 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qzq := qsr qh1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwv : qj9 q18g q1a3 36 qzq := q6z (by decide +kernel)
def qv8 := qfs q18g q1a3 qxm (q8e q1a3 q18w) 0 qms qzq qt6 qmp q1bo
def qlb (token : Nat) : Bool :=
  let s := qmt qak 6 token
  !q9k qev s.2.1 || qr9 q18g q1a3 qxm (q8e q1a3 q18w) s ||
  q1c7 0 qms qzq qt6 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbu : qq2 0 64 qlb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93 : qq2 64 64 qlb = true := by decide +kernel
theorem q7n : qq2 0 128 qlb = true := (@q67 0 64 64 qlb qbu q93)
theorem qwj : qcn q18g q1a3 qxm (q8e q1a3 q18w) qev (q1c7 0 qms qzq qt6 0) qak 6 = true := q7n
theorem ql8 : qq2 0 0 qv8 = true := rfl
theorem qrz : q1d8 q18w := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qwb) qvt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqn : q1d9 q18g qak q1a3 7 := by
  apply qt0 _ _ _ _ qwv _ _ _ qrz _ qwj ql8
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qak; decide +kernel
  · decide +kernel
  · simp only [q18w, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q15f : Nat := 0x69a68001a
abbrev q1bl : Nat := q1da &&& q15f
abbrev qb3 : List Nat := q7g q15f q1de [0, 3, 4, 7, 9, 10, 5]
def q19v : (Nat × List Nat × Nat × Nat) := (q15f, qb3, 7, q1bl)
def q11x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e086279f75a6175124505563d338d6dc3192ca2481c61420c4001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxz : q1d9 q15f qb3 q1bl 7 := by
  apply q4 q11x qw7
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q13b : Nat := 0x69a69a000
abbrev q17w : Nat := q1da &&& q13b
abbrev qac : List Nat := q7g q13b q1de [2, 3, 4, 7, 9, 10, 5]
def q14y : (Nat × List Nat × Nat × Nat) := (q13b, qac, 7, q17w)
def q10x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8db72079975559a6135cf41448d46188e31f2ca2481c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quv : q1d9 q13b qac q17w 7 := by
  apply q4 q10x qqn
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q12q : Nat := 0xb2cb2cb
abbrev q11n : Nat := q1da &&& q12q
abbrev qcp : List Nat := q7g q12q q1de [0, 1, 2, 3, 6, 7, 9, 4]
def q11b : (Nat × List Nat × Nat × Nat) := (q12q, qcp, 8, q11n)
def q15c : List (Nat × List Nat × Nat × Nat) := [q13q, q1b8, q1cf, q15b, q18y, q1cp, q1ce, q1cb]
def qxe : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 1, 7, 21, 25, 0, 0, 0, 0, 0, 18, 13, 19, 3, 9, 15, 24, 27, 18, 18, 18, 18], rfl⟩
def qlf : (Nat × Nat) := (0x36190c06426190686436150985424150785412150c030240c078301a0c0981c1207090181206068043000, 19)
def qdq := q59 qcp []
def qs7 : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x18c800612be5696b2000a8400298800a073c64b0008e5148004410010c400000824e9dc8800000001c0b444fa98519a12000804e99c10006c4001a1322000001720004940011114e0000000000020822004 0x679404e039e0d01c0086f9345e051c31032ca05c3406c650b80d36c9a626345a050880419ca06b6405e021998d2e81a2f01cc8650c64d7531a600356003ab804568042601d48010a00751804286344d268918a119942b93555268a58d2f81aa70294a03a88020e8141d934418807e500f0201c028e5883b31030ca05b3417266adccc7a994b531d68628c80d9601a2101c36024480a0b98e0f0281002034070b009160342e6682c0a0a80f0a01c24c683404060080d0281803c418a478148e01f1602228020401a199353066a50c74998a1102a120501c048181a820348266a14c54218a01012341f9183b0306e000bc 11 4 12 6 1 4
def q1a6 : (Nat → Nat × Nat) := fun i => qko 6 18 0x3356c04383316cca3631d6cc51b940cc0d9b935b4076d01cbc046d008b40d1b9358a4d22634898d280298a4d2601d898a233288c022201c6f101c94070101c934740a1c0126c3f009351ccd47334540d1601e54c7473141d8d1202a1d8a4a0292807ca02830078c01128020a0281c0d080121c370031504c501035080d02012042f00 i
def q175 := qfm q12q 19 (qik qcp 0xf00001f003c019003cd0f80000f00001e00003 0xc840313250d031213092625022308020a00000 19) 7 q1a6
def qoi := qxc q12q qcp 7 q1a6
def qgv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c3da30d5d65544934506ce6192ca2481871440c2001 6 i.val)
def q78 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c3da30d5d65544934506ce6192ca2481871440c2001 6 i.val)
def qga : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xff4f34f3c, 0), (0x40041, 1), (0x2000, 11), (0x8000, 12), (0x1000, 13)], [(0x80082, 1), (0x1000000, 11), (0x8000000, 12), (0x2000000, 13)])], qgv, q78)]
def quu := qsr qga
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyt : qj9 q12q q11n 36 quu := q6z (by decide +kernel)
def qs4 := qfs q12q q11n qxe (q8e q11n q15c) 58 qoi quu qs7 qlf q175
def qnl (token : Nat) : Bool :=
  let s := qmt qcp 7 token
  !q9k qdq s.2.1 || qr9 q12q q11n qxe (q8e q11n q15c) s ||
  q1c7 58 qoi quu qs7 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qc2 : qq2 0 64 qnl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8a : qq2 64 64 qnl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5a : qq2 128 64 qnl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6i : qq2 192 64 qnl = true := by decide +kernel
theorem q7j : qq2 0 256 qnl = true := (@q67 0 128 128 qnl (@q67 0 64 64 qnl qc2 q8a) (@q67 128 64 64 qnl q5a q6i))
theorem qsd : qcn q12q q11n qxe (q8e q11n q15c) qdq (q1c7 58 qoi quu qs7 0) qcp 7 = true := q7j
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qon : qq2 0 16 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql1 : qq2 16 16 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkc : qq2 32 16 qs4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qja : qq2 48 10 qs4 = true := by decide +kernel
theorem qhe : qq2 0 58 qs4 = true := (@q67 0 32 26 qs4 (@q67 0 16 16 qs4 qon ql1) (@q67 32 16 10 qs4 qkc qja))
theorem qmm : qq2 0 58 qs4 = true := qhe
theorem qvq : q1d8 q15c := qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) q12i) q10r) q13s) qwp) qqr) q1b9) qzu) qzo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzj : q1d9 q12q qcp q11n 8 := by
  apply qt0 _ _ _ _ qyt _ _ _ qvq _ qsd qmm
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qcp; decide +kernel
  · decide +kernel
  · simp only [q15c, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q15l : Nat := 0xd34d34d
abbrev q18o : Nat := q1da &&& q15l
abbrev qda : List Nat := q7g q15l q1de [0, 1, 2, 3, 6, 8, 9, 4]
def q11k : (Nat × List Nat × Nat × Nat) := (q15l, qda, 7, q18o)
def q13h : List (Nat × List Nat × Nat × Nat) := [q14l, q1b6]
def qvi : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 14, 21, 0, 0, 0, 0, 0, 0, 0, 18, 2, 8, 20, 3, 9, 15, 24, 26, 27, 18, 18], rfl⟩
def qph : (Nat × Nat) := (0x0, 0)
def qel := q59 qda []
def qvv : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def q16a : (Nat → Nat × Nat) := fun _ => (0,0)
def q11d := qfm q15l 0 (qik qda 0x0 0x0 0) 6 q16a
def qnh := qxc q15l qda 6 q16a
def qi9 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qyo := qsr qi9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyd : qj9 q15l q18o 36 qyo := q6z (by decide +kernel)
def qtx := qfs q15l q18o qvi (q8e q18o q13h) 0 qnh qyo qvv qph q11d
def qn0 (token : Nat) : Bool :=
  let s := qmt qda 6 token
  !q9k qel s.2.1 || qr9 q15l q18o qvi (q8e q18o q13h) s ||
  q1c7 0 qnh qyo qvv 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qav : qq2 0 64 qn0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q85 : qq2 64 64 qn0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61 : qq2 128 64 qn0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5f : qq2 192 64 qn0 = true := by decide +kernel
theorem q6d : qq2 0 256 qn0 = true := (@q67 0 128 128 qn0 (@q67 0 64 64 qn0 qav q85) (@q67 128 64 64 qn0 q61 q5f))
theorem qsg : qcn q15l q18o qvi (q8e q18o q13h) qel (q1c7 0 qnh qyo qvv 0) qda 6 = true := q6d
theorem qmk : qq2 0 0 qtx = true := rfl
theorem qrt : q1d8 q13h := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qzr) qso
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtb : q1d9 q15l qda q18o 7 := by
  apply qt0 _ _ _ _ qyd _ _ _ qrt _ qsg qmk
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qda; decide +kernel
  · decide +kernel
  · simp only [q13h, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q14c : Nat := 0x3befb000
abbrev q18l : Nat := q1da &&& q14c
abbrev qd2 : List Nat := q7g q14c q1de [2, 3, 6, 7, 9, 10, 11, 4]
def q189 : (Nat × List Nat × Nat × Nat) := (q14c, qd2, 8, q18l)
def q1an (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de6944ce64d2ca5496cf20748660c1445c3751081580710 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu5 : q1d9 q14c qd2 q18l 8 := by
  apply q4 q1an qzj
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q19e : Nat := 0x2cb2cb00b
abbrev q1aw : Nat := q1da &&& q19e
abbrev qcl : List Nat := q7g q19e q1de [0, 2, 3, 4, 6, 7, 9, 5]
def q159 : (Nat × List Nat × Nat × Nat) := (q19e, qcl, 8, q1aw)
def q14v : List (Nat × List Nat × Nat × Nat) := [q123, q102]
def qu3 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 25, 21, 30, 31, 33, 0, 0, 0, 0, 18, 24, 13, 19, 3, 15, 27, 18, 18, 18, 18, 18], rfl⟩
def qpk : (Nat × Nat) := (0x0, 0)
def qej := q59 qcl []
def qys : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def q10v : (Nat → Nat × Nat) := fun _ => (0,0)
def q11l := qfm q19e 0 (qik qcl 0x0 0x0 0) 7 q10v
def qma := qxc q19e qcl 7 q10v
def qho : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qqq := qsr qho
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvc : qj9 q19e q1aw 36 qqq := q6z (by decide +kernel)
def qwg := qfs q19e q1aw qu3 (q8e q1aw q14v) 0 qma qqq qys qpk q11l
def qo6 (token : Nat) : Bool :=
  let s := qmt qcl 7 token
  !q9k qej s.2.1 || qr9 q19e q1aw qu3 (q8e q1aw q14v) s ||
  q1c7 0 qma qqq qys 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbi : qq2 0 64 qo6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8o : qq2 64 64 qo6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q75 : qq2 128 64 qo6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7o : qq2 192 64 qo6 = true := by decide +kernel
theorem q5b : qq2 0 256 qo6 = true := (@q67 0 128 128 qo6 (@q67 0 64 64 qo6 qbi q8o) (@q67 128 64 64 qo6 q75 q7o))
theorem qqc : qcn q19e q1aw qu3 (q8e q1aw q14v) qej (q1c7 0 qma qqq qys 0) qcl 7 = true := q5b
theorem qpp : qq2 0 0 qwg = true := rfl
theorem qw2 : q1d8 q14v := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qqx) qzt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrh : q1d9 q19e qcl q1aw 8 := by
  apply qt0 _ _ _ _ qvc _ _ _ qw2 _ qqc qpp
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qcl; decide +kernel
  · decide +kernel
  · simp only [q14v, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1as : Nat := 0x3cf3cf
abbrev q180 : Nat := q1da &&& q1as
abbrev qca : List Nat := q7g q1as q1de [0, 1, 2, 6, 7, 8, 9, 3]
def qfh := q59 qca []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwz : q1d9 q1as qca q180 7 := by
  apply qbe (witnesses := qfh) (cut := q1ak)
  · unfold qis; decide +kernel
  · exact q1 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qis; decide +kernel
  · exact q77 (old := qcb) (by decide +kernel)
  · exact qz6
  · decide +kernel
def q18r : Nat := 0x5d75d7
abbrev q18h : Nat := q1da &&& q18r
abbrev q9s : List Nat := q7g q18r q1de [0, 1, 2, 6, 7, 8, 10, 3]
def qfw := q59 q9s []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv2 : q1d9 q18r q9s q18h 6 := by
  apply qbe (witnesses := qfw) (cut := q104)
  · unfold qis; decide +kernel
  · exact q1 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qis; decide +kernel
  · exact q77 (old := qaz) (by decide +kernel)
  · exact qzs
  · decide +kernel
def q131 : Nat := 0x6db6db
abbrev q161 : Nat := q1da &&& q131
abbrev qb1 : List Nat := q7g q131 q1de [0, 1, 2, 6, 7, 9, 10, 3]
def q10j : (Nat × List Nat × Nat × Nat) := (q131, qb1, 7, q161)
def q11h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d45564d244e3d034c2c824a1c61420c4040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qym : q1d9 q131 qb1 q161 7 := by
  apply q4 q11h qwz
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q108 : Nat := 0x75d75d
abbrev q14q : Nat := q1da &&& q108
abbrev qd5 : List Nat := q7g q108 q1de [0, 1, 2, 6, 8, 9, 10, 3]
def qfk := q59 qd5 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtu : q1d9 q108 qd5 q14q 6 := by
  apply qbe (witnesses := qfk) (cut := q10l)
  · unfold qis; decide +kernel
  · exact q1 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qis; decide +kernel
  · exact q77 (old := qas) (by decide +kernel)
  · exact qvg
  · decide +kernel
def q1ay : Nat := 0x79e79e
abbrev q151 : Nat := q1da &&& q1ay
abbrev qbh : List Nat := q7g q1ay q1de [0, 1, 2, 7, 8, 9, 10, 3]
def q16v : (Nat × List Nat × Nat × Nat) := (q1ay, qbh, 7, q151)
def q13z : List (Nat × List Nat × Nat × Nat) := [q1a8, q110, q1d5, q15b]
def qrn : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 14, 16, 21, 1, 1, 1, 1, 1, 1, 1, 13, 2, 8, 3, 9, 15, 4, 10, 19, 20, 22, 13], rfl⟩
def qnx : (Nat × Nat) := (0xb0542815098541e15048542c10078401a1005040040e0501c2601068040401, 14)
def qdr := q59 qbh []
def qy3 : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x2900840003900c4a02 0x549624ca90c68731d1009080d0a62a431418148404cc17800ac 7 3 12 4 1 3
def q19b : (Nat → Nat × Nat) := fun i => qko 4 16 0x92c932a9634731d70bc0315131410291034201310ac0 i
def q17o := qfm q1ay 14 (qik qbh 0xf8001e0f800010003c1f00020007 0xe4121281a0101121184c208a0011 14) 6 q19b
def qps := qxc q1ay qbh 6 q19b
def qi5 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qvn := qsr qi5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx8 : qj9 q1ay q151 36 qvn := q6z (by decide +kernel)
def qrr := qfs q1ay q151 qrn (q8e q151 q13z) 11 qps qvn qy3 qnx q17o
def qlx (token : Nat) : Bool :=
  let s := qmt qbh 6 token
  !q9k qdr s.2.1 || qr9 q1ay q151 qrn (q8e q151 q13z) s ||
  q1c7 11 qps qvn qy3 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qde : qq2 0 64 qlx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8c : qq2 64 64 qlx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5v : qq2 128 64 qlx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5c : qq2 192 64 qlx = true := by decide +kernel
theorem q5i : qq2 0 256 qlx = true := (@q67 0 128 128 qlx (@q67 0 64 64 qlx qde q8c) (@q67 128 64 64 qlx q5v q5c))
theorem qtj : qcn q1ay q151 qrn (q8e q151 q13z) qdr (q1c7 11 qps qvn qy3 0) qbh 6 = true := q5i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq4 : qq2 0 11 qrr = true := by decide +kernel
theorem qou : qq2 0 11 qrr = true := qq4
theorem qrq : q1d8 q13z := qgo (qgo (qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qqr) q172) qx9) qwr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzb : q1d9 q1ay qbh q151 7 := by
  apply qt0 _ _ _ _ qx8 _ _ _ qrq _ qtj qou
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qbh; decide +kernel
  · decide +kernel
  · simp only [q13z, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def q138 : Nat := 0xcf3cf3
abbrev q15s : Nat := q1da &&& q138
abbrev qa2 : List Nat := q7g q138 q1de [0, 1, 2, 6, 7, 10, 11, 3]
def q14m : (Nat × List Nat × Nat × Nat) := (q138, qa2, 6, q15s)
def q19k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585575164d23d139034c24b20a1c60c5084040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qup : q1d9 q138 qa2 q15s 6 := by
  apply q4 q19k qv2
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q13w : Nat := 0xe79e79
abbrev q12j : Nat := q1da &&& q13w
abbrev qbv : List Nat := q7g q13w q1de [0, 1, 2, 6, 9, 10, 11, 3]
def q179 : (Nat × List Nat × Nat × Nat) := (q13w, qbv, 6, q12j)
def q1ax (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585175564d23913d034c20b24a1c60850c4040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyk : q1d9 q13w qbv q12j 6 := by
  apply q4 q1ax qtu
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q117 : Nat := 0xf00f3cf
abbrev q12l : Nat := q1da &&& q117
abbrev qdh : List Nat := q7g q117 q1de [0, 1, 2, 6, 7, 8, 9, 4]
def q193 : (Nat × List Nat × Nat × Nat) := (q117, qdh, 7, q12l)
def qen := q59 qdh []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrx : q1d9 q117 qdh q12l 7 := by
  apply qbe (witnesses := qen) (cut := q12t)
  · unfold qis; decide +kernel
  · exact q1 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qis; decide +kernel
  · exact q77 (old := qaj) (by decide +kernel)
  · exact qzh
  · decide +kernel
def q1a0 : Nat := 0xf3cf00f
abbrev q13o : Nat := q1da &&& q1a0
abbrev qal : List Nat := q7g q1a0 q1de [0, 2, 3, 6, 7, 8, 9, 4]
def q128 : (Nat × List Nat × Nat × Nat) := (q1a0, qal, 8, q13o)
def q10s : List (Nat × List Nat × Nat × Nat) := [q17u, q13q]
def qwf : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 14, 21, 25, 0, 0, 0, 0, 0, 0, 18, 13, 19, 2, 20, 3, 15, 24, 26, 27, 18, 18], rfl⟩
def qmr : (Nat × Nat) := (0x0, 0)
def qf7 := q59 qal []
def qyz : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def q19y : (Nat → Nat × Nat) := fun _ => (0,0)
def q14w := qfm q1a0 0 (qik qal 0x0 0x0 0) 7 q19y
def qmo := qxc q1a0 qal 7 q19y
def qgj : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qx4 := qsr qgj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw3 : qj9 q1a0 q13o 36 qx4 := q6z (by decide +kernel)
def qrg := qfs q1a0 q13o qwf (q8e q13o q10s) 0 qmo qx4 qyz qmr q14w
def qlj (token : Nat) : Bool :=
  let s := qmt qal 7 token
  !q9k qf7 s.2.1 || qr9 q1a0 q13o qwf (q8e q13o q10s) s ||
  q1c7 0 qmo qx4 qyz 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9m : qq2 0 64 qlj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8v : qq2 64 64 qlj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6s : qq2 128 64 qlj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7w : qq2 192 64 qlj = true := by decide +kernel
theorem q74 : qq2 0 256 qlj = true := (@q67 0 128 128 qlj (@q67 0 64 64 qlj q9m q8v) (@q67 128 64 64 qlj q6s q7w))
theorem qvm : qcn q1a0 q13o qwf (q8e q13o q10s) qf7 (q1c7 0 qmo qx4 qyz 0) qal 7 = true := q74
theorem qq3 : qq2 0 0 qrg = true := rfl
theorem qza : q1d8 q10s := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qzo) qrd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxx : q1d9 q1a0 qal q13o 8 := by
  apply qt0 _ _ _ _ qw3 _ _ _ qza _ qvm qq3
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qal; decide +kernel
  · decide +kernel
  · simp only [q10s, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1ah : Nat := 0xf3cf3c0
abbrev q19t : Nat := q1da &&& q1ah
abbrev q9l : List Nat := q7g q1ah q1de [1, 2, 3, 6, 7, 8, 9, 4]
def q14k : (Nat × List Nat × Nat × Nat) := (q1ah, q9l, 8, q19t)
def q1bn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65544d24503ce34c2ca1440c20402481c6 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qur : q1d9 q1ah q9l q19t 8 := by
  apply q4 q1bn qxx
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q129 : Nat := 0x1b6db01b
abbrev q13d : Nat := q1da &&& q129
abbrev qam : List Nat := q7g q129 q1de [0, 2, 3, 6, 7, 9, 10, 4]
def q122 : (Nat × List Nat × Nat × Nat) := (q129, qam, 9, q13d)
def q1b4 : List (Nat × List Nat × Nat × Nat) := [q100, q13q, q17y, q132, q13x, q17n, q11p, q11y, q17t, q14t, q19l, q15a, q1ce]
def qtf : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 21, 16, 25, 28, 0, 0, 0, 0, 0, 18, 13, 19, 3, 15, 4, 22, 24, 27, 18, 18, 18], rfl⟩
def qlo : (Nat × Nat) := (0xd870301c0b070081c0187036190c0642619078641a190d8542c15098542415078540815018542c10098401e1006840081001840300c0b030260c090301e0c06830080c0183036010c0042c01098042401078041a010200406010d80030000b0002600090001e00020000600, 48)
def qfc := q59 qam []
def qzm : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x57a6ac954100054869c5445a10ce926c40009a0cc865c52c10004a864c51c57e83e09ec20007628001d42e246e1b58da44d01670b3059040000000001884b48552a90d3c60004d125891c88a243100000000000001f1400078237280000000003511988b8a0002d0958800054129080000004e221300000003e21e08d8c644019 0x580f4c38094c39864c48034029832828031c09804018002808001c37a64019234009201c27a01009401c09403409634009202837894c19064c09833409002827801c586c40b84f4c18c32808c31ca8404008233407e02808694007c01c082c4007a01c07c02807c93407ec4007a028088f4c684c4c08434008033407802857725838af58376c5838e958a8a64c09a64078a63468a62847634c28a34028e33427632808e04c08a04017603407602837064027002806e33416e92c26e62006e31416a02a06a01206a03427092c07062006c33406801e072c3816664006602836494c26433406404035833425801c05603405403405202805a31405002845262005200815462115062015631f25031445601f05601305400905000825862005e31f05c31505831404e02806092c14c33404c01c34a64024a32804a03404633403603423432803402804464104262023233403203403a31c22604003831c22803403a93503892c03633503431403002a226c4003001003ec4103cc3803231c22404002e03602892c02662a02a04002403404062822234c22c34002c04002203401e03421c34001c02860e31c00a02801062000801e60e92c01432b60631d01231500e31400602a00a01d008008006010016c3800c31c0040366026280020400740ff4200fe1200fd6620fb9200f75000f63000f59180f38200ef4000ee11a0ed8180eb0620df4180de1180dd0480db6200bf41a0be1000bd6180bb02007f01a07720006f01805f00003f 13 5 13 7 4 5
def q160 : (Nat → Nat × Nat) := fun i => qko 7 19 0x1901d99a4834092069280a248144804c7663918101dfa63c94086680f3102099a3cc407b268f80a1e8143c028761fe030e19b10343146e668d00d1a80f3402866080c837c04962631f4e62a9cc51698a2701350012a00214804280284e038980d1286d8033446c82858810b1411c412f8705e4d4d4961a3353462868c70b808180362e0804410094961362a26068480d0883f800341e050381dc002f80c38046561cc543b10083140e638080742004040100606c08100081f80 i
def q14s := qfm q129 48 (qik qam 0xffc000000000f8007e000000003f8000000007c00001ff00000001fe00ff003f8000000000007ffe000000000001ffff 0xc620010180c03011448442228ca292130985014828482410420401209048211c60e0703800c218180c04180186060303 48) 8 q160
def qp6 := qxc q129 qam 8 q160
def qh9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7503da30d5d655449345c6ce6192ca2481c61440c2001 6 i.val)
def q6u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7503da30d5d655449345c6ce6192ca2481c61440c2001 6 i.val)
def qh5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7596da7185d35545924410ce1002ca2481c614d3c240c 6 i.val)
def q5o (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7596da7185d35545924410ce1002ca2481c614d3c240c 6 i.val)
def qil (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de74c3da40d5d25545934400ce1012ca2481c61586c2719 6 i.val)
def q7i (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7410da0045d35544964596ce61c2ca2481c614d3c2310 6 i.val)
def qgc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7410da0045d35544964596ce61c2ca2481c614d3c2310 6 i.val)
def q6m (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de74c3da40d5d25545934400ce1012ca2481c61586c2719 6 i.val)
def qih (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7400da0445d25544d644c3ce3502ca2481c61586c265c 6 i.val)
def q7l (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7400da0445d25544d644c3ce3502ca2481c61586c265c 6 i.val)
def qgh (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c59a4045db5543c34594ce3412ca2481c6158482300 6 i.val)
def q7b (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c59a4045db5543c34594ce3412ca2481c6158482300 6 i.val)
def qhl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75059a7045cf5546c344c48e6002ca2481c614d4c2641 6 i.val)
def q64 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7594da04d5db5540cf45c58e1102ca2481c615848200c 6 i.val)
def qii (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7594da04d5db5540cf45c58e1102ca2481c615848200c 6 i.val)
def q7e (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75059a7045cf5546c344c48e6002ca2481c614d4c2641 6 i.val)
def qib (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de74c49a0185cf5540db45058e11c2ca2481c614d4c2059 6 i.val)
def q5z (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de74c49a0185cf5540db45058e11c2ca2481c614d4c2059 6 i.val)
def qgq (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7414da64d5c35546cf44048e60c2ca2481c6144582710 6 i.val)
def q7y (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de7414da64d5c35546cf44048e60c2ca2481c6144582710 6 i.val)
def qdt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de74049a3185c35543db4414ce3592ca2481c614458241c 6 i.val)
def q3j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de74049a3185c35543db4414ce3592ca2481c614458241c 6 i.val)
def qia : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfe4f24ffc, 0), (0x40001, 1), (0x2000, 11), (0x18000, 12), (0x1000, 13)], [(0x80002, 1), (0x1000000, 11), (0x18000000, 12), (0x2000000, 13)])], qh9, q6u), ([([(0xfedb64fe4, 0), (0x2080000, 3), (0x10, 9), (0x9, 12), (0x2, 15)], [(0x10400000, 3), (0x2000, 9), (0x9000, 12), (0x10000, 15)])], qh5, q5o), ([([(0xfe4b24fe4, 0), (0x40000, 4), (0x10010, 9), (0x2002, 11), (0x8008, 12), (0x1001, 16)], [(0x80000, 1), (0x400000, 3), (0x1000000, 20), (0x8000000, 24), (0x2000000, 25), (0x10000000, 27)])], qil, q7i), ([([(0xfe4b24fe4, 0), (0x40000, 1), (0x80000, 3), (0x10, 20), (0x8, 24), (0x1, 25), (0x2, 27)], [(0x400000, 4), (0x2002000, 9), (0x1001000, 11), (0x8008000, 12), (0x10010000, 16)])], qgc, q6m), ([([(0xfe4baefe4, 0), (0x41000, 4), (0x10, 20), (0xa, 24), (0x1, 28)], [(0x410000, 4), (0x1000000, 20), (0xa000000, 24), (0x10000000, 28)])], qih, q7l), ([([(0xff4b26fe5, 0), (0x8000, 4), (0x400000, 5), (0x10000, 9), (0x2, 11), (0x8, 15), (0x10, 20)], [(0x80000, 4), (0x8000000, 5), (0x2000000, 9), (0x1000, 11), (0x40000, 15), (0x1000000, 20)])], qgh, q7b), ([([(0xfe4b24fe4, 0), (0x1000, 4), (0x400000, 5), (0x8000, 7), (0x10001, 12), (0x8, 15), (0x10, 20)], [(0x2, 1), (0x10040000, 3), (0x8000000, 8), (0x2000, 9), (0x1000000, 11), (0x80000, 16), (0x2000000, 24)])], qhl, q64), ([([(0xfe4b24fe4, 0), (0x1, 1), (0x2008000, 3), (0x80000, 8), (0x10, 9), (0x2000, 11), (0x8, 16), (0x2, 24)], [(0x10000, 4), (0x8000000, 5), (0x400000, 7), (0x10001000, 12), (0x40000, 15), (0x1000000, 20)])], qii, q7e), ([([(0xfe5b34fe6, 0), (0x8000, 7), (0x40010, 9), (0x1008, 16), (0x1, 25)], [(0x400000, 7), (0x8002000, 9), (0x10080000, 16), (0x2000000, 25)])], qib, q5z), ([([(0xfe6b25ff4, 0), (0x8000, 3), (0x80000, 8), (0x2000, 11), (0x1, 16), (0x8, 19), (0x2, 27)], [(0x40000, 3), (0x8000000, 8), (0x1000000, 11), (0x10000, 16), (0x400000, 19), (0x10000000, 27)])], qgq, q7y), ([([(0xfe5b26ff4, 0), (0x8000, 4), (0x40000, 9), (0x1000, 13), (0x2, 15), (0x8, 19), (0x1, 28)], [(0x80000, 4), (0x8000000, 9), (0x2000000, 13), (0x10000, 15), (0x400000, 19), (0x10000000, 28)])], qdt, q3j)]
def qux := qsr qia
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvo : qj9 q129 q13d 36 qux := q6z (by decide +kernel)
def qz5 := qfs q129 q13d qtf (q8e q13d q1b4) 78 qp6 qux qzm qlo q14s
def qpq (token : Nat) : Bool :=
  let s := qmt qam 8 token
  !q9k qfc s.2.1 || qr9 q129 q13d qtf (q8e q13d q1b4) s ||
  q1c7 78 qp6 qux qzm 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcc : qq2 0 64 qpq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8q : qq2 64 64 qpq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6e : qq2 128 64 qpq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q79 : qq2 192 64 qpq = true := by decide +kernel
theorem q6j : qq2 0 256 qpq = true := (@q67 0 128 128 qpq (@q67 0 64 64 qpq qcc q8q) (@q67 128 64 64 qpq q6e q79))
theorem qqo : qcn q129 q13d qtf (q8e q13d q1b4) qfc (q1c7 78 qp6 qux qzm 0) qam 8 = true := q6j
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnj : qq2 0 16 qz5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qjs : qq2 16 16 qz5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkz : qq2 32 16 qz5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qiv : qq2 48 16 qz5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkq : qq2 64 14 qz5 = true := by decide +kernel
theorem qgb : qq2 0 78 qz5 = true := (@q67 0 32 46 qz5 (@q67 0 16 16 qz5 qnj qjs) (@q67 32 16 30 qz5 qkz (@q67 48 16 14 qz5 qiv qkq)))
theorem qor : qq2 0 78 qz5 = true := qgb
theorem qwa : q1d8 q1b4 := qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) q10r) qya) qvj) qxl) qz7) qx0) qwl) qv5) qr6) qrm) qy1) qzo) qss
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qti : q1d9 q129 qam q13d 9 := by
  apply qt0 _ _ _ _ qvo _ _ _ qwa _ qqo qor
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qam; decide +kernel
  · decide +kernel
  · simp only [q1b4, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q11c : Nat := 0x1b6db6c0
abbrev q15k : Nat := q1da &&& q11c
abbrev qbl : List Nat := q7g q11c q1de [1, 2, 3, 6, 7, 9, 10, 4]
def q149 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585d65544d24503ce34c2c81440c204a2401c6 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxg : q1d9 q11c qbl q15k 9 := by
  apply q4 q149 qti
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q13i : Nat := 0x33033cf3
abbrev q1bg : Nat := q1da &&& q13i
abbrev qap : List Nat := q7g q13i q1de [0, 1, 2, 6, 7, 10, 11, 4]
def q150 : (Nat × List Nat × Nat × Nat) := (q13i, qap, 6, q1bg)
def qek := q59 qap []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy4 : q1d9 q13i qap q1bg 6 := by
  apply qbe (witnesses := qek) (cut := q173)
  · unfold qis; decide +kernel
  · exact q1 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qis; decide +kernel
  · exact q77 (old := qce) (by decide +kernel)
  · exact qw6
  · decide +kernel
def q16b : Nat := 0x33cc0cf3
abbrev q19n : Nat := q1da &&& q16b
abbrev qa5 : List Nat := q7g q16b q1de [0, 1, 3, 6, 7, 10, 11, 4]
def q10g : (Nat × List Nat × Nat × Nat) := (q16b, qa5, 6, q19n)
def q157 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de6da5544503d739649335d31c61924b20a1870c5084001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsq : q1d9 q16b qa5 q19n 6 := by
  apply q4 q157 qv2
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q186 : Nat := 0x39039e79
abbrev q16x : Nat := q1da &&& q186
abbrev q9w : List Nat := q7g q186 q1de [0, 1, 2, 6, 9, 10, 11, 4]
def q17s : (Nat × List Nat × Nat × Nat) := (q186, q9w, 6, q16x)
def q10i (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de6995d65544c94836cf38634060c20b1c575108a044710 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxw : q1d9 q186 q9w q16x 6 := by
  apply q4 q10i qv2
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q16y : Nat := 0x3ae80eba
abbrev q16h : Nat := q1da &&& q16y
abbrev q9o : List Nat := q7g q16y q1de [0, 1, 3, 7, 9, 10, 11, 4]
def q148 : (Nat × List Nat × Nat × Nat) := (q16y, q9o, 6, q16h)
def q12h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de6985124503c954339b3474c131920b5c519d08a58401c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy0 : q1d9 q16y q9o q16h 6 := by
  apply q4 q12h qtu
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q1am : Nat := 0x3c03cf00f
abbrev q10d : Nat := q1da &&& q1am
abbrev q9u : List Nat := q7g q1am q1de [0, 2, 3, 6, 7, 8, 9, 5]
def q19a : List (Nat × List Nat × Nat × Nat) := [q188, q10p]
def qz2 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 14, 21, 30, 31, 33, 0, 0, 0, 0, 18, 13, 19, 2, 20, 3, 15, 32, 18, 18, 18, 18], rfl⟩
def qq9 : (Nat × Nat) := (0x0, 0)
def qfz := q59 q9u []
def qv4 : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def q16o : (Nat → Nat × Nat) := fun _ => (0,0)
def q15x := qfm q1am 0 (qik q9u 0x0 0x0 0) 7 q16o
def qmc := qxc q1am q9u 7 q16o
def qio : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qve := qsr qio
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzx : qj9 q1am q10d 36 qve := q6z (by decide +kernel)
def qqi := qfs q1am q10d qz2 (q8e q10d q19a) 0 qmc qve qv4 qq9 q15x
def qom (token : Nat) : Bool :=
  let s := qmt q9u 7 token
  !q9k qfz s.2.1 || qr9 q1am q10d qz2 (q8e q10d q19a) s ||
  q1c7 0 qmc qve qv4 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qdd : qq2 0 64 qom = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8b : qq2 64 64 qom = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57 : qq2 128 64 qom = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7v : qq2 192 64 qom = true := by decide +kernel
theorem q70 : qq2 0 256 qom = true := (@q67 0 128 128 qom (@q67 0 64 64 qom qdd q8b) (@q67 128 64 64 qom q57 q7v))
theorem qs2 : qcn q1am q10d qz2 (q8e q10d q19a) qfz (q1c7 0 qmc qve qv4 0) q9u 7 = true := q70
theorem qnf : qq2 0 0 qqi = true := rfl
theorem qua : q1d8 q19a := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qr4) qz4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qte : q1d9 q1am q9u q10d 8 := by
  apply qt0 _ _ _ _ qzx _ _ _ qua _ qs2 qnf
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold q9u; decide +kernel
  · decide +kernel
  · simp only [q19a, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q18m : Nat := 0x6c06db01b
abbrev q19h : Nat := q1da &&& q18m
abbrev qct : List Nat := q7g q18m q1de [0, 2, 3, 6, 7, 9, 10, 5]
def q14p : (Nat × List Nat × Nat × Nat) := (q18m, qct, 8, q19h)
def q1b2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e08627de75c6da6585d45564d244e3d034c2ca2481c61420c4040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzw : q1d9 q18m qct q19h 8 := by
  apply q4 q1b2 qte
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q16j : Nat := 0x7df7df
abbrev q1bk : Nat := q1da &&& q16j
abbrev qd7 : List Nat := q7g q16j q1de [0, 1, 2, 6, 7, 8, 9, 10, 3]
def q198 : List (Nat × List Nat × Nat × Nat) := [q10j, q16v]
def qqs : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 1, 7, 14, 16, 21, 0, 0, 0, 0, 13, 2, 8, 3, 9, 15, 4, 10, 18, 19, 20, 22], rfl⟩
def qmg : (Nat × Nat) := (0x0, 0)
def qei := q59 qd7 []
def qsx : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def q18b : (Nat → Nat × Nat) := fun _ => (0,0)
def q192 := qfm q16j 0 (qik qd7 0x0 0x0 0) 7 q18b
def qmv := qxc q16j qd7 7 q18b
def qhf : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qv6 := qsr qhf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsy : qj9 q16j q1bk 36 qv6 := q6z (by decide +kernel)
def qr5 := qfs q16j q1bk qqs (q8e q1bk q198) 0 qmv qv6 qsx qmg q192
def qlz (token : Nat) : Bool :=
  let s := qmt qd7 7 token
  !q9k qei s.2.1 || qr9 q16j q1bk qqs (q8e q1bk q198) s ||
  q1c7 0 qmv qv6 qsx 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcu : qq2 0 64 qlz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81 : qq2 64 64 qlz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7t : qq2 128 64 qlz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q71 : qq2 192 64 qlz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6p : qq2 256 64 qlz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5q : qq2 320 64 qlz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q68 : qq2 384 64 qlz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7q : qq2 448 64 qlz = true := by decide +kernel
theorem q7k : qq2 0 512 qlz = true := (@q67 0 256 256 qlz (@q67 0 128 128 qlz (@q67 0 64 64 qlz qcu q81) (@q67 128 64 64 qlz q7t q71)) (@q67 256 128 128 qlz (@q67 256 64 64 qlz q6p q5q) (@q67 384 64 64 qlz q68 q7q)))
theorem qxt : qcn q16j q1bk qqs (q8e q1bk q198) qei (q1c7 0 qmv qv6 qsx 0) qd7 7 = true := q7k
theorem qla : qq2 0 0 qr5 = true := rfl
theorem qxy : q1d8 q198 := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qzb) qym
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qse : q1d9 q16j qd7 q1bk 8 := by
  apply qt0 _ _ _ _ qsy _ _ _ qxy _ qxt qla
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qd7; decide +kernel
  · decide +kernel
  · simp only [q198, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1ag : Nat := 0xefbefb
abbrev q12k : Nat := q1da &&& q1ag
abbrev q9q : List Nat := q7g q1ag q1de [0, 1, 2, 6, 7, 9, 10, 11, 3]
def q11q : (Nat × List Nat × Nat × Nat) := (q1ag, q9q, 8, q12k)
def q195 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de75c6da6585175564d23913d034c20b24a1c60850c4040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt4 : q1d9 q1ag q9q q12k 8 := by
  apply q4 q195 qse
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q162 : Nat := 0xf3cf3cf
abbrev q146 : Nat := q1da &&& q162
abbrev qdk : List Nat := q7g q162 q1de [0, 1, 2, 3, 6, 7, 8, 9, 4]
def q199 : (Nat × List Nat × Nat × Nat) := (q162, qdk, 9, q146)
def q13m : List (Nat × List Nat × Nat × Nat) := [q11b, q128, q14k, q11k, q193, q11i, q1a8, q15t, q15p]
def qws : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 1, 7, 14, 21, 25, 0, 0, 0, 0, 18, 13, 19, 2, 8, 20, 3, 9, 15, 24, 26, 27], rfl⟩
def qpj : (Nat × Nat) := (0x36190d0643019098641a190a05424150785412150c0381e0e06838100e0c030240c0681c1007098043000090000400, 21)
def qet := q59 qdk []
def qyu : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0xdcd100c9c100b9aa9a9100007b007100694500390e01 0x1201d40070c0110802040104b100f3143d8d1093438c50a31d1cc50931c2b100934014100793414044cc402cd04831d18c5040400a4d14c404c105101d3407030110402001bc 8 3 12 5 1 3
def q17e : (Nat → Nat × Nat) := fun i => qko 5 17 0x188010410e20480743268e634798a3807038804341262024d01263a4934398a10044a08040110c9a0802023780 i
def q13v := qfm q162 21 (qik qdk 0x1f000007800003c03e0070000c707800003f00000600000f 0x1c088481a0022044460450448c6160250498800222000001 21) 8 q17e
def qpi := qxc q162 qdk 8 q17e
def qgr : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qwq := qsr qgr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv3 : qj9 q162 q146 36 qwq := q6z (by decide +kernel)
def qu9 := qfs q162 q146 qws (q8e q146 q13m) 21 qpi qwq qyu qpj q13v
def qmj (token : Nat) : Bool :=
  let s := qmt qdk 8 token
  !q9k qet s.2.1 || qr9 q162 q146 qws (q8e q146 q13m) s ||
  q1c7 21 qpi qwq qyu 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qag : qq2 0 64 qmj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96 : qq2 64 64 qmj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5h : qq2 128 64 qmj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5n : qq2 192 64 qmj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7p : qq2 256 64 qmj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5k : qq2 320 64 qmj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q62 : qq2 384 64 qmj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6v : qq2 448 64 qmj = true := by decide +kernel
theorem q6y : qq2 0 512 qmj = true := (@q67 0 256 256 qmj (@q67 0 128 128 qmj (@q67 0 64 64 qmj qag q96) (@q67 128 64 64 qmj q5h q5n)) (@q67 256 128 128 qmj (@q67 256 64 64 qmj q7p q5k) (@q67 384 64 64 qmj q62 q6v)))
theorem qrl : qcn q162 q146 qws (q8e q146 q13m) qet (q1c7 21 qpi qwq qyu 0) qdk 8 = true := q6y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qoc : qq2 0 16 qu9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qjn : qq2 16 5 qu9 = true := by decide +kernel
theorem qhb : qq2 0 21 qu9 = true := (@q67 0 16 5 qu9 qoc qjn)
theorem qn3 : qq2 0 21 qu9 = true := qhb
theorem qs1 : q1d8 q13m := qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qul) qs9) qwr) quy) qrx) qtb) qur) qxx) qzj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqd : q1d9 q162 qdk q146 9 := by
  apply qt0 _ _ _ _ qv3 _ _ _ qs1 _ qrl qn3
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold qdk; decide +kernel
  · decide +kernel
  · simp only [q13m, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1ai : Nat := 0x1b6db6db
abbrev q14e : Nat := q1da &&& q1ai
abbrev qcd : List Nat := q7g q1ai q1de [0, 1, 2, 3, 6, 7, 9, 10, 4]
def q1ad : (Nat × List Nat × Nat × Nat) := (q1ai, qcd, 9, q14e)
def qew := q59 qcd []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsv : q1d9 q1ai qcd q14e 9 := by
  apply qbe (witnesses := qew) (cut := q11c)
  · unfold qis; decide +kernel
  · exact q1 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qis; decide +kernel
  · exact q77 (old := qbl) (by decide +kernel)
  · exact qxg
  · decide +kernel
def q19p : Nat := 0x2baebaeb
abbrev q1bf : Nat := q1da &&& q19p
abbrev qb7 : List Nat := q7g q19p q1de [0, 1, 2, 3, 6, 7, 9, 11, 4]
def q109 : (Nat × List Nat × Nat × Nat) := (q19p, qb7, 9, q1bf)
def q1bj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de71d6da6585975544d24113ce34c28b2481c61050c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqm : q1d9 q19p qb7 q1bf 9 := by
  apply q4 q1bj qsv
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q18v : Nat := 0x39e79e79
abbrev q13c : Nat := q1da &&& q18v
abbrev qa0 : List Nat := q7g q18v q1de [0, 1, 2, 3, 6, 9, 10, 11, 4]
def q10q : (Nat × List Nat × Nat × Nat) := (q18v, qa0, 8, q13c)
def q12u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de69951338d2095436cf1c648060c08b5c575104a584710 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy6 : q1d9 q18v qa0 q13c 8 := by
  apply q4 q12u qse
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def q11t : Nat := 0x3aebaeba
abbrev q127 : Nat := q1da &&& q11t
abbrev qa9 : List Nat := q7g q11t q1de [0, 1, 2, 3, 7, 9, 10, 11, 4]
def q17r : (Nat × List Nat × Nat × Nat) := (q11t, qa9, 8, q127)
def q126 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de69851238c2095433db1874c135908b5c545d00a58441c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw1 : q1d9 q11t qa9 q127 8 := by
  apply q4 q126 qse
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def qzp : Nat := 0x3bec0efb
abbrev qx6 : Nat := q1da &&& qzp
abbrev q89 : List Nat := q7g qzp q1de [0, 1, 3, 6, 7, 9, 10, 11, 4]
def qu4 : (Nat × List Nat × Nat × Nat) := (qzp, q89, 8, qx6)
def qrb (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de6944503ce35755649331d6dc61920b24a1870850c4001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpo : q1d9 qzp q89 qx6 8 := by
  apply q4 qrb qse
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def qt2 : Nat := 0x3befb03b
abbrev qzz : Nat := q1da &&& qt2
abbrev q84 : List Nat := q7g qt2 q1de [0, 2, 3, 6, 7, 9, 10, 11, 4]
def qum : (Nat × List Nat × Nat × Nat) := (qt2, q84, 9, qzz)
def qyh (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de6814d464d38354b6cf28048960c2055c7751184582710 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qow : q1d9 qt2 q84 qzz 9 := by
  apply q4 qyh qsv
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def qs0 : Nat := 0x3befbec0
abbrev qvb : Nat := q1da &&& qs0
abbrev q8x : List Nat := q7g qs0 q1de [1, 2, 3, 6, 7, 9, 10, 11, 4]
def qwc : (Nat × List Nat × Nat × Nat) := (qs0, q8x, 9, qvb)
def qzk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de6874d464d3895486cf14648460c0cb5c275104a580710 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpb : q1d9 qs0 q8x qvb 9 := by
  apply q4 qzk qsv
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def qwh : Nat := 0x6db6db01b
abbrev qzv : Nat := q1da &&& qwh
abbrev q8j : List Nat := q7g qwh q1de [0, 2, 3, 4, 6, 7, 9, 10, 5]
def qu1 : List (Nat × List Nat × Nat × Nat) := [q122, q159, q14p, q118, q116, q19v, q14y, q17n, q1aa]
def qq6 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 1, 25, 21, 16, 28, 30, 31, 33, 0, 0, 18, 24, 13, 19, 3, 15, 27, 4, 22, 34, 18, 18], rfl⟩
def qiz : (Nat × Nat) := (0xd8841e2101884261f0687c301e09078441c0d870301c0b070261c0207036190c0641a190b0542615090541e15018544410090401e10068400810078301a0c0c0042601020040601090001a00020000600, 36)
def qb9 := q59 q8j []
def qo7 : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x3ea003d3f0b96db75ad4742caf13beee3b4ac2a9292a0a799c6549263a8c6290000086a03775ae00000001930018253d334a521001043e400000dc2d4a9000002848b204721a4000006112c41000390a805 0xc0034400287c9403c04cbe028bc94c3c64c7f250fac4e7a94e7804eba0343a028ee6346e3286004cb8034380287033456040480347032846040726346e3404404cde634643405e028dc6346234c5c02862c4cd23285201cd03285001cce3284e01c64f4462c42c63284601c5a32850034583284e0404c0284a0345ac385893654036480284a6344e9405401c4c01c4a01c4c92c4a62a50c384e9364801c5ef445cc425632852042460346b25068f4ec46346634e603404402840f443e9423c6423a34c38340ec940766587464c6c33442058b6040360342e94c2804c1e0281c0281a0402ec382c04218040240361a64028c3826642186402463632f4530f442a94222042160281a6401a92c1ec391cc3818636163402064c140340c34c0cc3810f450ef440a3420804c046348294002334340ff920ef120df060bf0007f 10 3 13 6 1 3
def qtk : (Nat → Nat × Nat) := fun i => qko 7 20 0x9283c4a03e4a73c0273c32c1b3261b31a37194381a03719a1b928227a7221a7227a231621311a0227a2236212361c2c49b2c1942300e2a0212361c2449b24496253152500e2401a230142202c1b7a21e4a11e3211e1a61c1a01c01a1b07f807a2917a21161c16021164a11161c123211231b12021113260a61c8c61c0c4960d31b0c1a00b01a0a06f807a2857a20561c061a1050260405f8031a0219a0103f80 i
def qsk := qfm qwh 36 (qik q8j 0xfe000000001f807c00e000f80001807000f006000030f01ff000000000f8000000007f000000000ff 0x10004000012884422e0841921118114094406422208884c6000801230e2048480111b04200808433 36) 9 qtk
def qkj := qxc qwh q8j 9 qtk
def qdx (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e286079f7503da30d5d655449345c6ce6192ca2481c61440c2001 6 i.val)
def q48 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e286079f7503da30d5d655449345c6ce6192ca2481c61440c2001 6 i.val)
def qfe : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xf24f24ffc, 0), (0x40040001, 1), (0x2000, 11), (0x18000, 12), (0x1000, 13)], [(0x80080002, 1), (0x1000000, 11), (0x18000000, 12), (0x2000000, 13)])], qdx, q48)]
def qm6 := qsr qfe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qob : qj9 qwh qzv 36 qm6 := q6z (by decide +kernel)
def qnb := qfs qwh qzv qq6 (q8e qzv qu1) 64 qkj qm6 qo7 qiz qsk
def qj0 (token : Nat) : Bool :=
  let s := qmt q8j 9 token
  !q9k qb9 s.2.1 || qr9 qwh qzv qq6 (q8e qzv qu1) s ||
  q1c7 64 qkj qm6 qo7 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9a : qq2 0 64 qj0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7u : qq2 64 64 qj0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4v : qq2 128 64 qj0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2n : qq2 192 64 qj0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4p : qq2 256 64 qj0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4o : qq2 320 64 qj0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2u : qq2 384 64 qj0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2l : qq2 448 64 qj0 = true := by decide +kernel
theorem q3v : qq2 0 512 qj0 = true := (@q67 0 256 256 qj0 (@q67 0 128 128 qj0 (@q67 0 64 64 qj0 q9a q7u) (@q67 128 64 64 qj0 q4v q2n)) (@q67 256 128 128 qj0 (@q67 256 64 64 qj0 q4p q4o) (@q67 384 64 64 qj0 q2u q2l)))
theorem qpe : qcn qwh qzv qq6 (q8e qzv qu1) qb9 (q1c7 64 qkj qm6 qo7 0) q8j 9 = true := q3v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql4 : qq2 0 16 qnb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgy : qq2 16 16 qnb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qie : qq2 32 16 qnb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qi6 : qq2 48 16 qnb = true := by decide +kernel
theorem qg0 : qq2 0 64 qnb = true := (@q67 0 32 32 qnb (@q67 0 16 16 qnb ql4 qgy) (@q67 32 16 16 qnb qie qi6))
theorem qkn : qq2 0 64 qnb = true := qg0
theorem qok : q1d8 qu1 := qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qyp) qv5) quv) qxz) qvl) qzg) qzw) qrh) qti
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn5 : q1d9 qwh q8j qzv 10 := by
  apply qt0 _ _ _ _ qob _ _ _ qok _ qpe qkn
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold q8j; decide +kernel
  · decide +kernel
  · simp only [qu1, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def qth : Nat := 0xaebaeb02b
abbrev qsu : Nat := q1da &&& qth
abbrev q8y : List Nat := q7g qth q1de [0, 2, 3, 4, 6, 7, 9, 11, 5]
def qsn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8a38607de71d6da6585975544d24113ce34c2ca2481c61050c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qls : q1d9 qth q8y qsu 10 := by
  apply q4 qsn qn5
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def qug : Nat := 0x1f7df7df
abbrev qv9 : Nat := q1da &&& qug
abbrev q8m : List Nat := q7g qug q1de [0, 1, 2, 3, 6, 7, 8, 9, 10, 4]
def qqp : (Nat × List Nat × Nat × Nat) := (qug, q8m, 10, qv9)
def qx3 : List (Nat × List Nat × Nat × Nat) := [q199, q1ad]
def ql7 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 1, 7, 14, 21, 16, 25, 28, 0, 0, 18, 13, 19, 2, 8, 20, 3, 9, 15, 4, 10, 22], rfl⟩
def qks : (Nat × Nat) := (0x0, 0)
def qbm := q59 q8m []
def qlu : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def qyf : (Nat → Nat × Nat) := fun _ => (0,0)
def qz3 := qfm qug 0 (qik q8m 0x0 0x0 0) 9 qyf
def qj3 := qxc qug q8m 9 qyf
def qe6 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qnc := qsr qe6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn6 : qj9 qug qv9 36 qnc := q6z (by decide +kernel)
def qmn := qfs qug qv9 ql7 (q8e qv9 qx3) 0 qj3 qnc qlu qks qz3
def qjc (token : Nat) : Bool :=
  let s := qmt q8m 9 token
  !q9k qbm s.2.1 || qr9 qug qv9 ql7 (q8e qv9 qx3) s ||
  q1c7 0 qj3 qnc qlu 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q97 : qq2 0 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5g : qq2 64 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4r : qq2 128 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2t : qq2 192 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4x : qq2 256 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3p : qq2 320 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3i : qq2 384 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q54 : qq2 448 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3q : qq2 512 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4f : qq2 576 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4s : qq2 640 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3y : qq2 704 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3r : qq2 768 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2j : qq2 832 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4i : qq2 896 64 qjc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2r : qq2 960 64 qjc = true := by decide +kernel
theorem q51 : qq2 0 1024 qjc = true := (@q67 0 512 512 qjc (@q67 0 256 256 qjc (@q67 0 128 128 qjc (@q67 0 64 64 qjc q97 q5g) (@q67 128 64 64 qjc q4r q2t)) (@q67 256 128 128 qjc (@q67 256 64 64 qjc q4x q3p) (@q67 384 64 64 qjc q3i q54))) (@q67 512 256 256 qjc (@q67 512 128 128 qjc (@q67 512 64 64 qjc q3q q4f) (@q67 640 64 64 qjc q4s q3y)) (@q67 768 128 128 qjc (@q67 768 64 64 qjc q3r q2j) (@q67 896 64 64 qjc q4i q2r))))
theorem qlg : qcn qug qv9 ql7 (q8e qv9 qx3) qbm (q1c7 0 qj3 qnc qlu 0) q8m 9 = true := q51
theorem qkk : qq2 0 0 qmn = true := rfl
theorem qoh : q1d8 qx3 := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qsv) qqd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp3 : q1d9 qug q8m qv9 10 := by
  apply qt0 _ _ _ _ qn6 _ _ _ qoh _ qlg qkk
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold q8m; decide +kernel
  · decide +kernel
  · simp only [qx3, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qsm : Nat := 0x3befbefb
abbrev qsc : Nat := q1da &&& qsm
abbrev q8l : List Nat := q7g qsm q1de [0, 1, 2, 3, 6, 7, 9, 10, 11, 4]
def qrf : (Nat × List Nat × Nat × Nat) := (qsm, q8l, 10, qsc)
def qu6 : List (Nat × List Nat × Nat × Nat) := [q1ad, q109, qum, qwc, q11b, q189, q11q, q10q, q17r, qu4, q14m, q179, q150, q10g, q17s, q148, q18p, q121]
def qpu : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 1, 7, 21, 16, 17, 25, 28, 29, 0, 18, 13, 19, 3, 9, 15, 4, 10, 22, 5, 11, 23], rfl⟩
def ql3 : (Nat × Nat) := (0xd874301d0b874161d0d86430190b8641a190d8542e15090541e15048541e11068441611090301e0c0681c16070c0181606098042400, 24)
def q9t := q59 q8l []
def qna : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x7a2f05d10006d7c1b78abbd079e32d0004a100124622c31806fc5e9394000d8c00351682c8936251482888f2000000744d19732a4504001312243500e001 0x5163411010c3634833282a940e1640c26288733428c38df629966209f31e5f0291f011160086492cdc62bc8629956202732b9c31f8831e243145c02b480291c013080111500894620143142592ce032bcb329933146002b4b02913008a26359262024334cf31e4f03522011120084b334486342231418012030101e0281e02820c381b6201f3361d036490344a0341b6404e0401901c4a33449634193141c9401a6204d040180285392c1602b130081492c130281532812008a19359192c26634cc62a9732b8732a233144c0352101d1701307011110080b6280a31c0ec38090100fc380831c0d036050340a92c0b92c0902a0402808634450340301c0563445010040100432805634030100c9400731c060400202869c41abc3850940c19368163641341e9329a931d2b314290361001c010120027c 11 4 12 6 2 4
def qyq : (Nat → Nat × Nat) := fun i => qko 6 18 0x31406502a036070e2832b9d8d1192c94cd2431444c52201d470e1d336740a1e0367650186406d8818314640a18013440ad63284a4b140284c0212008440701c38370e0e03636500292c264b0a02a258d0831c0810026340cca040100c0a02012049f00 i
def qrk := qfm qsm 24 (qik q8l 0xff0000f0070000000000f8000f00320000cd00f8000007c000003c000003 0xcc8008324114000000889c40010222442089226083011660100914000000 24) 9 qyq
def qjo := qxc qsm q8l 9 qyq
def qg6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de4503da30d5d655449375c6ce6192ca2481871440c2001 6 i.val)
def q38 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de4503da30d5d655449375c6ce6192ca2481871440c2001 6 i.val)
def qes (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de1c14da64d2435546cf18048e60c2c55c8751284582710 6 i.val)
def q4w (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de1c14da64d2435546cf18048e60c2c55c8751284582710 6 i.val)
def qg5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de18049a3182435543db1c14ce3592c55c845d28458241c 6 i.val)
def q4d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8e28607de18049a3182435543db1c14ce3592c55c845d28458241c 6 i.val)
def qf3 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfc4f04f3c, 0), (0x40041, 1), (0x2000, 11), (0x38000, 12), (0x1000, 13)], [(0x80082, 1), (0x1000000, 11), (0x38000000, 12), (0x2000000, 13)])], qg6, q38), ([([(0xfc6305914, 0), (0x8000, 3), (0x20, 5), (0x80000, 8), (0x2040, 11), (0x200, 14), (0x1, 16), (0x8, 19), (0x80, 22), (0x2, 27)], [(0x40000, 3), (0x400, 5), (0x8000000, 8), (0x1020000, 11), (0x800000, 14), (0x10000, 16), (0x400000, 19), (0x20000000, 22), (0x10000000, 27)])], qes, q4w), ([([(0xfc5306914, 0), (0x8000, 4), (0x20, 5), (0x40000, 9), (0x80, 10), (0x1000, 13), (0x200, 14), (0x2, 15), (0x8, 19), (0x40, 23), (0x1, 28)], [(0x80000, 4), (0x400, 5), (0x8000000, 9), (0x20000, 10), (0x2000000, 13), (0x800000, 14), (0x10000, 15), (0x400000, 19), (0x20000000, 23), (0x10000000, 28)])], qg5, q4d)]
def qp5 := qsr qf3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmh : qj9 qsm qsc 36 qp5 := q6z (by decide +kernel)
def qn9 := qfs qsm qsc qpu (q8e qsc qu6) 44 qjo qp5 qna ql3 qrk
def qj8 (token : Nat) : Bool :=
  let s := qmt q8l 9 token
  !q9k q9t s.2.1 || qr9 qsm qsc qpu (q8e qsc qu6) s ||
  q1c7 44 qjo qp5 qna 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8w : qq2 0 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6n : qq2 64 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q43 : qq2 128 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q55 : qq2 192 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q44 : qq2 256 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3n : qq2 320 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3z : qq2 384 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4t : qq2 448 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3l : qq2 512 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3u : qq2 576 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q32 : qq2 640 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33 : qq2 704 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34 : qq2 768 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2k : qq2 832 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3o : qq2 896 64 qj8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q39 : qq2 960 64 qj8 = true := by decide +kernel
theorem q4g : qq2 0 1024 qj8 = true := (@q67 0 512 512 qj8 (@q67 0 256 256 qj8 (@q67 0 128 128 qj8 (@q67 0 64 64 qj8 q8w q6n) (@q67 128 64 64 qj8 q43 q55)) (@q67 256 128 128 qj8 (@q67 256 64 64 qj8 q44 q3n) (@q67 384 64 64 qj8 q3z q4t))) (@q67 512 256 256 qj8 (@q67 512 128 128 qj8 (@q67 512 64 64 qj8 q3l q3u) (@q67 640 64 64 qj8 q32 q33)) (@q67 768 128 128 qj8 (@q67 768 64 64 qj8 q34 q2k) (@q67 896 64 64 qj8 q3o q39))))
theorem qly : qcn qsm qsc qpu (q8e qsc qu6) q9t (q1c7 44 qjo qp5 qna 0) q8l 9 = true := q4g
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qit : qq2 0 16 qn9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qip : qq2 16 16 qn9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhk : qq2 32 12 qn9 = true := by decide +kernel
theorem qe7 : qq2 0 44 qn9 = true := (@q67 0 16 28 qn9 qit (@q67 16 16 12 qn9 qip qhk))
theorem qkd : qq2 0 44 qn9 = true := qe7
theorem qlr : q1d8 qu6 := qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qxv) qt9) qy0) qxw) qsq) qy4) qyk) qup) qpo) qw1) qy6) qt4) qu5) qzj) qpb) qow) qqm) qsv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql9 : q1d9 qsm q8l qsc 10 := by
  apply qt0 _ _ _ _ qmh _ _ _ qlr _ qly qkd
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold q8l; decide +kernel
  · decide +kernel
  · simp only [qu6, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def qvk : Nat := 0x7df7df01f
abbrev qtv : Nat := q1da &&& qvk
abbrev q8f : List Nat := q7g qvk q1de [0, 2, 3, 4, 6, 7, 8, 9, 10, 5]
def qyj : (Nat × List Nat × Nat × Nat) := (qvk, q8f, 10, qtv)
def qao := q59 q8f []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnp : q1d9 qvk q8f qtv 10 := by
  apply qbe (witnesses := qao) (cut := qwh)
  · unfold qis; decide +kernel
  · exact q1 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qis; decide +kernel
  · exact q77 (old := q8j) (by decide +kernel)
  · exact qn5
  · decide +kernel
def qty : Nat := 0xefbefb03b
abbrev qw9 : Nat := q1da &&& qty
abbrev q90 : List Nat := q7g qty q1de [0, 2, 3, 4, 6, 7, 9, 10, 11, 5]
def qs5 : (Nat × List Nat × Nat × Nat) := (qty, q90, 10, qw9)
def qco := q59 q90 []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnr : q1d9 qty q90 qw9 10 := by
  apply qbe (witnesses := qco) (cut := qth)
  · unfold qis; decide +kernel
  · exact q1 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qis; decide +kernel
  · exact q77 (old := q8y) (by decide +kernel)
  · exact qls
  · decide +kernel
def qqu : Nat := 0x7df7df7df
abbrev qsi : Nat := q1da &&& qqu
abbrev q9c : List Nat := q7g qqu q1de [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5]
def qvr : List (Nat × List Nat × Nat × Nat) := [qqp, qyj]
def qns : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 1, 7, 25, 14, 21, 16, 28, 30, 31, 18, 24, 13, 19, 2, 8, 20, 26, 3, 9, 15, 27], rfl⟩
def qk0 : (Nat × Nat) := (0x0, 0)
def qa1 := q59 q9c []
def qlc : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def qsw : (Nat → Nat × Nat) := fun _ => (0,0)
def qud := qfm qqu 0 (qik q9c 0x0 0x0 0) 10 qsw
def qjk := qxc qqu q9c 10 qsw
def qdm : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qpw := qsr qdm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnu : qj9 qqu qsi 36 qpw := q6z (by decide +kernel)
def qm2 := qfs qqu qsi qns (q8e qsi qvr) 0 qjk qpw qlc qk0 qud
def qjv (token : Nat) : Bool :=
  let s := qmt q9c 10 token
  !q9k qa1 s.2.1 || qr9 qqu qsi qns (q8e qsi qvr) s ||
  q1c7 0 qjk qpw qlc 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q82 : qq2 0 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5d : qq2 64 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q31 : qq2 128 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4y : qq2 192 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q47 : qq2 256 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46 : qq2 320 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4b : qq2 384 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2y : qq2 448 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4c : qq2 512 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45 : qq2 576 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2w : qq2 640 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35 : qq2 704 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4z : qq2 768 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2q : qq2 832 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2s : qq2 896 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4k : qq2 960 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27 : qq2 1024 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq : qq2 1088 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt : qq2 1152 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qi : qq2 1216 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1u : qq2 1280 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19 : qq2 1344 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1d : qq2 1408 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa : qq2 1472 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6 : qq2 1536 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1r : qq2 1600 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy : qq2 1664 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2e : qq2 1728 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20 : qq2 1792 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qg : qq2 1856 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2g : qq2 1920 64 qjv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1e : qq2 1984 64 qjv = true := by decide +kernel
theorem q2v : qq2 0 2048 qjv = true := (@q67 0 1024 1024 qjv (@q67 0 512 512 qjv (@q67 0 256 256 qjv (@q67 0 128 128 qjv (@q67 0 64 64 qjv q82 q5d) (@q67 128 64 64 qjv q31 q4y)) (@q67 256 128 128 qjv (@q67 256 64 64 qjv q47 q46) (@q67 384 64 64 qjv q4b q2y))) (@q67 512 256 256 qjv (@q67 512 128 128 qjv (@q67 512 64 64 qjv q4c q45) (@q67 640 64 64 qjv q2w q35)) (@q67 768 128 128 qjv (@q67 768 64 64 qjv q4z q2q) (@q67 896 64 64 qjv q2s q4k)))) (@q67 1024 512 512 qjv (@q67 1024 256 256 qjv (@q67 1024 128 128 qjv (@q67 1024 64 64 qjv q27 qq) (@q67 1152 64 64 qjv qt qi)) (@q67 1280 128 128 qjv (@q67 1280 64 64 qjv q1u q19) (@q67 1408 64 64 qjv q1d qa))) (@q67 1536 256 256 qjv (@q67 1536 128 128 qjv (@q67 1536 64 64 qjv q6 q1r) (@q67 1664 64 64 qjv qy q2e)) (@q67 1792 128 128 qjv (@q67 1792 64 64 qjv q20 qg) (@q67 1920 64 64 qjv q2g q1e)))))
theorem qnz : qcn qqu qsi qns (q8e qsi qvr) qa1 (q1c7 0 qjk qpw qlc 0) q9c 10 = true := q2v
theorem qju : qq2 0 0 qm2 = true := rfl
theorem qo9 : q1d8 qvr := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qnp) qp3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn7 : q1d9 qqu q9c qsi 11 := by
  apply qt0 _ _ _ _ qnu _ _ _ qo9 _ qnz qju
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold q9c; decide +kernel
  · decide +kernel
  · simp only [qvr, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qxu : Nat := 0xbefbefbef
abbrev qxb : Nat := q1da &&& qxu
abbrev q9b : List Nat := q7g qxu q1de [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 5]
def qtd : (Nat × List Nat × Nat × Nat) := (qxu, q9b, 11, qxb)
def qtt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1cc 0x8a38607de71d6da6585975544d24113ce34c28b2481c61050c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qm9 : q1d9 qxu q9b qxb 11 := by
  apply q4 qtt qn7
  · decide +kernel
  · decide +kernel
  · exact q77 (by decide +kernel)
def qtm : Nat := 0xefbefbefb
abbrev qzc : Nat := q1da &&& qtm
abbrev q8g : List Nat := q7g qtm q1de [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 5]
def qwi : (Nat × List Nat × Nat × Nat) := (qtm, q8g, 11, qzc)
def qv0 : List (Nat × List Nat × Nat × Nat) := [qrf, qs5]
def qov : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 1, 7, 25, 21, 16, 28, 17, 29, 30, 18, 24, 13, 19, 3, 9, 15, 27, 4, 10, 22, 5], rfl⟩
def qke : (Nat × Nat) := (0x0, 0)
def q9n := q59 q8g []
def qlw : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def qre : (Nat → Nat × Nat) := fun _ => (0,0)
def quk := qfm qtm 0 (qik q8g 0x0 0x0 0) 10 qre
def qkx := qxc qtm q8g 10 qre
def qef : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qll := qsr qef
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmu : qj9 qtm qzc 36 qll := q6z (by decide +kernel)
def ql5 := qfs qtm qzc qov (q8e qzc qv0) 0 qkx qll qlw qke quk
def qj2 (token : Nat) : Bool :=
  let s := qmt q8g 10 token
  !q9k q9n s.2.1 || qr9 qtm qzc qov (q8e qzc qv0) s ||
  q1c7 0 qkx qll qlw 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q98 : qq2 0 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6c : qq2 64 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q49 : qq2 128 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3t : qq2 192 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30 : qq2 256 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52 : qq2 320 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40 : qq2 384 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3a : qq2 448 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2o : qq2 512 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50 : qq2 576 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3w : qq2 640 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3k : qq2 704 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3s : qq2 768 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2z : qq2 832 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2m : qq2 896 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36 : qq2 960 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7 : qq2 1024 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qe : qq2 1088 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8 : qq2 1152 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1q : qq2 1216 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs : qq2 1280 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qk : qq2 1344 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22 : qq2 1408 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17 : qq2 1472 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1m : qq2 1536 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1t : qq2 1600 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp : qq2 1664 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb : qq2 1728 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9 : qq2 1792 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2a : qq2 1856 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13 : qq2 1920 64 qj2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b : qq2 1984 64 qj2 = true := by decide +kernel
theorem q41 : qq2 0 2048 qj2 = true := (@q67 0 1024 1024 qj2 (@q67 0 512 512 qj2 (@q67 0 256 256 qj2 (@q67 0 128 128 qj2 (@q67 0 64 64 qj2 q98 q6c) (@q67 128 64 64 qj2 q49 q3t)) (@q67 256 128 128 qj2 (@q67 256 64 64 qj2 q30 q52) (@q67 384 64 64 qj2 q40 q3a))) (@q67 512 256 256 qj2 (@q67 512 128 128 qj2 (@q67 512 64 64 qj2 q2o q50) (@q67 640 64 64 qj2 q3w q3k)) (@q67 768 128 128 qj2 (@q67 768 64 64 qj2 q3s q2z) (@q67 896 64 64 qj2 q2m q36)))) (@q67 1024 512 512 qj2 (@q67 1024 256 256 qj2 (@q67 1024 128 128 qj2 (@q67 1024 64 64 qj2 q7 qe) (@q67 1152 64 64 qj2 q8 q1q)) (@q67 1280 128 128 qj2 (@q67 1280 64 64 qj2 qs qk) (@q67 1408 64 64 qj2 q22 q17))) (@q67 1536 256 256 qj2 (@q67 1536 128 128 qj2 (@q67 1536 64 64 qj2 q1m q1t) (@q67 1664 64 64 qj2 qp qb)) (@q67 1792 128 128 qj2 (@q67 1792 64 64 qj2 q9 q2a) (@q67 1920 64 64 qj2 q13 q1b)))))
theorem qof : qcn qtm qzc qov (q8e qzc qv0) q9n (q1c7 0 qkx qll qlw 0) q8g 10 = true := q41
theorem qk1 : qq2 0 0 ql5 = true := rfl
theorem qqa : q1d8 qv0 := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qnr) ql9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo5 : q1d9 qtm q8g qzc 11 := by
  apply qt0 _ _ _ _ qmu _ _ _ qqa _ qof qk1
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold q8g; decide +kernel
  · decide +kernel
  · simp only [qv0, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qt3 : Nat := 0xfffffffff
abbrev qvs : Nat := q1da &&& qt3
abbrev q8i : List Nat := q7g qt3 q1de [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def qvx : List (Nat × List Nat × Nat × Nat) := [qtd, qwi]
def qml : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 12, 1, 7, 25, 14, 21, 16, 28, 17, 29, 18, 24, 13, 19, 2, 8, 20, 26, 3, 9, 15, 27], rfl⟩
def qji : (Nat × Nat) := (0x0, 0)
def qdl := q59 q8i []
def qo3 : (Nat → Nat → Option (Nat × Nat)) :=
  q8u 0x0 0x0 2 1 1 1 1 1
def qxj : (Nat → Nat × Nat) := fun _ => (0,0)
def qwd := qfm qt3 0 (qik q8i 0x0 0x0 0) 11 qxj
def qjq := qxc qt3 q8i 11 qxj
def qds : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qnm := qsr qds
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn4 : qj9 qt3 qvs 36 qnm := q6z (by decide +kernel)
def qq0 := qfs qt3 qvs qml (q8e qvs qvx) 0 qjq qnm qo3 qji qwd
def qjj (token : Nat) : Bool :=
  let s := qmt q8i 11 token
  !q9k qdl s.2.1 || qr9 qt3 qvs qml (q8e qvs qvx) s ||
  q1c7 0 qjq qnm qo3 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94 : qq2 0 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6w : qq2 64 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4e : qq2 128 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3c : qq2 192 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4m : qq2 256 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3m : qq2 320 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3e : qq2 384 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2p : qq2 448 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2x : qq2 512 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q56 : qq2 576 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q53 : qq2 640 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4q : qq2 704 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4n : qq2 768 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42 : qq2 832 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4l : qq2 896 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3h : qq2 960 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1j : qq2 1024 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2f : qq2 1088 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21 : qq2 1152 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1l : qq2 1216 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15 : qq2 1280 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2c : qq2 1344 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1a : qq2 1408 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1p : qq2 1472 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23 : qq2 1536 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1i : qq2 1600 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29 : qq2 1664 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qm : qq2 1728 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2d : qq2 1792 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1y : qq2 1856 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qj : qq2 1920 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv : qq2 1984 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11 : qq2 2048 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1w : qq2 2112 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14 : qq2 2176 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1c : qq2 2240 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2b : qq2 2304 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1k : qq2 2368 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1f : qq2 2432 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2h : qq2 2496 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26 : qq2 2560 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16 : qq2 2624 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2i : qq2 2688 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz : qq2 2752 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25 : qq2 2816 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1v : qq2 2880 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu : qq2 2944 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12 : qq2 3008 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10 : qq2 3072 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1g : qq2 3136 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24 : qq2 3200 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1n : qq2 3264 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qc : qq2 3328 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1z : qq2 3392 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1x : qq2 3456 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28 : qq2 3520 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw : qq2 3584 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql : qq2 3648 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr : qq2 3712 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn : qq2 3776 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qd : qq2 3840 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1s : qq2 3904 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1o : qq2 3968 64 qjj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1h : qq2 4032 64 qjj = true := by decide +kernel
theorem q3b : qq2 0 4096 qjj = true := (@q67 0 2048 2048 qjj (@q67 0 1024 1024 qjj (@q67 0 512 512 qjj (@q67 0 256 256 qjj (@q67 0 128 128 qjj (@q67 0 64 64 qjj q94 q6w) (@q67 128 64 64 qjj q4e q3c)) (@q67 256 128 128 qjj (@q67 256 64 64 qjj q4m q3m) (@q67 384 64 64 qjj q3e q2p))) (@q67 512 256 256 qjj (@q67 512 128 128 qjj (@q67 512 64 64 qjj q2x q56) (@q67 640 64 64 qjj q53 q4q)) (@q67 768 128 128 qjj (@q67 768 64 64 qjj q4n q42) (@q67 896 64 64 qjj q4l q3h)))) (@q67 1024 512 512 qjj (@q67 1024 256 256 qjj (@q67 1024 128 128 qjj (@q67 1024 64 64 qjj q1j q2f) (@q67 1152 64 64 qjj q21 q1l)) (@q67 1280 128 128 qjj (@q67 1280 64 64 qjj q15 q2c) (@q67 1408 64 64 qjj q1a q1p))) (@q67 1536 256 256 qjj (@q67 1536 128 128 qjj (@q67 1536 64 64 qjj q23 q1i) (@q67 1664 64 64 qjj q29 qm)) (@q67 1792 128 128 qjj (@q67 1792 64 64 qjj q2d q1y) (@q67 1920 64 64 qjj qj qv))))) (@q67 2048 1024 1024 qjj (@q67 2048 512 512 qjj (@q67 2048 256 256 qjj (@q67 2048 128 128 qjj (@q67 2048 64 64 qjj q11 q1w) (@q67 2176 64 64 qjj q14 q1c)) (@q67 2304 128 128 qjj (@q67 2304 64 64 qjj q2b q1k) (@q67 2432 64 64 qjj q1f q2h))) (@q67 2560 256 256 qjj (@q67 2560 128 128 qjj (@q67 2560 64 64 qjj q26 q16) (@q67 2688 64 64 qjj q2i qz)) (@q67 2816 128 128 qjj (@q67 2816 64 64 qjj q25 q1v) (@q67 2944 64 64 qjj qu q12)))) (@q67 3072 512 512 qjj (@q67 3072 256 256 qjj (@q67 3072 128 128 qjj (@q67 3072 64 64 qjj q10 q1g) (@q67 3200 64 64 qjj q24 q1n)) (@q67 3328 128 128 qjj (@q67 3328 64 64 qjj qc q1z) (@q67 3456 64 64 qjj q1x q28))) (@q67 3584 256 256 qjj (@q67 3584 128 128 qjj (@q67 3584 64 64 qjj qw ql) (@q67 3712 64 64 qjj qr qn)) (@q67 3840 128 128 qjj (@q67 3840 64 64 qjj qd q1s) (@q67 3968 64 64 qjj q1o q1h))))))
theorem qox : qcn qt3 qvs qml (q8e qvs qvx) qdl (q1c7 0 qjq qnm qo3 0) q8i 11 = true := q3b
theorem qkl : qq2 0 0 qq0 = true := rfl
theorem qn8 : q1d8 qvx := qgo (qgo (show q1d8 [] from fun _ h => False.elim (List.not_mem_nil h)) qo5) qm9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qlq : q1d9 qt3 q8i qvs 12 := by
  apply qt0 _ _ _ _ qn4 _ _ _ qn8 _ qox qkl
  · unfold q1cg; decide +kernel
  · unfold q1cg; decide +kernel
  · unfold qis; decide +kernel
  · exact qe5 (by decide +kernel)
  · exact q1 (by decide +kernel)
  · unfold q8i; decide +kernel
  · decide +kernel
  · simp only [qvx, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q83 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [16, 18]⟩, ⟨.not, [19]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [17, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qjr : PEqualNP.MetaComplexity.FanInTwo q83 := by
  intro g hg
  simp only [q83, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3d : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 q83 := by
  have h : ∀ j : Fin q83.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt q83 j.val).inputs, i < 12 + j.val := by
    decide
  intro j hj
  exact h ⟨j, hj⟩
end PEqualNP.Outside.V_meta_125206__k12_aux
open PEqualNP.Outside.V_meta_125206__k12_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125206__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12652335299 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12652335299 (6 * i.val + j.val)) C →
  12 ≤ C.size) := by
  constructor
  · refine ⟨q83, qjr, q3d, by decide, ?_⟩
    decide +kernel
  · intro C hfan _ hrep
    by_contra hlt
    have hle : C.size ≤ 11 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
    let raw : List (BitVec (6 * 6)) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
    let target : BitVec (6 * 6) := 0x2f22350c3
    let stock : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820, 0xfc0000000]
    have checked : q1d9 (qtp (6 * 6)) stock target.toNat 12 :=
      qjh (by decide +kernel) (by decide +kernel) (by decide +kernel) qlq
    have root := q18 (raw := raw.map BitVec.toNat) (by decide +kernel) checked
    exact qf4 raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
      ⟨C, hfan, hle, hrep⟩
