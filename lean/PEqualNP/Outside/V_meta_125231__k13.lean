import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_125231__k13_aux
def qvg (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def qag (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := qvg packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)
def qgc (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem q6c {start count i : Nat} {check : Nat → Bool}
    (h : qgc start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && qgc (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem q21 {start left right : Nat} {check : Nat → Bool}
    (a : qgc start left check = true)
    (b : qgc (start + left) right check = true) :
    qgc start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && qgc (start + 1) (left + right) check) = true
    change (check start && qgc (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
def qej (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def qdt (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, qej base token, [])
def qbn (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def qco (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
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
      some (fuel - 1, qbn w rest, (w, x, y) :: history)
def qf9 (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep
def qkm (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def qef (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if qkm mask word then count + 1 else count) words
def qcf (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w
def qcz (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  qcf mask bank a &&
    ((w == mask ^^^ a) || (qcf mask bank b && (w == a &&& b || w == a ||| b)))
def q3n (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !qcf mask bank v &&
          qcz mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank
def q55 (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def qgq (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, q55 mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, q55 mask bank a ∧ q55 mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))
def qb8 (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => qgq mask roots w ∧ qb8 mask (w :: roots) ws
def qvt (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, qb8 mask roots values →
    q55 mask (values ++ roots) target → minimum ≤ values.length
def qvw (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, qvt bound.1 bound.2.1 bound.2.2.2 bound.2.2.1
theorem q6y (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem q8s {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : qgq mask roots out) :
    qgq cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : q55 mask roots word) :
      q55 cut (roots.map (· &&& cut)) (word &&& cut) := by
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
theorem q1k {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, q55 mask big x)
    (av : q55 mask small w) : q55 mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
theorem qbc {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, q55 mask big x)
    (gate : qgq mask small out) : qgq mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, q1k sub ha, rfl⟩
  · exact Or.inr ⟨a, b, q1k sub ha, q1k sub hb, eq⟩
theorem q95 {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : qvw bounds)
    (new : qvt bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    qvw (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def qi7 (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j
theorem qfs {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, q55 n bank (f v))
    {values : List Nat} (h : qb8 m roots values) :
    qb8 n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, q55 n bank (f v))
      (h : q55 m roots v) : q55 n bank (f v) := by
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
      · exact q1k (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
theorem ql5 {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, q55 n bank (f v))
    (bound : qvt n bank (f goal) minimum) :
    qvt m roots goal minimum := by
  intro values build hit
  suffices q55 n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (qfs f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact q1k (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)
theorem q74 {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, q55 mask big w) (build : qb8 mask small values) :
    qb8 mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨qbc supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact q1k (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
def qan (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask
def qo4 (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b
theorem q6s (d : Bool) (a b : Nat) : qo4 d a b = qo4 d b a := by
  cases d <;> simp [qo4, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Nat}
def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ qan mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ qan mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ qan mask a ∧ qan mask b ∧ a ≠ b ∧
      qo4 d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (qo4 d a b) U))
theorem LiveWord.stop {target : Nat} (hp : qan mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qan mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : qan mask a) (hb : qan mask b) (hab : a ≠ b)
    (hfresh : qo4 d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (qo4 d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : qan mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qan mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : qan mask a) (hb : qan mask b) (hab : a ≠ b)
      (hfresh : qo4 d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (qo4 d a b) U)),
      motive k t (insert (qo4 d a b) U) tail →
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
theorem q2m {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, qan mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem q78 {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : qo4 d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def qor (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬qan mask w
def q7x (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, qan mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ qan mask a ∧ qan mask b ∧
    a ≠ b ∧ w = qo4 d a b
theorem qk7 {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : qor mask w z ∨ q7x mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := q2m h z hm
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
        let U := S.erase (qo4 d a b)
        have ht : LiveWord mask target k t (insert (qo4 d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : qo4 d a b ∉ insert a (insert b U) := by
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
def quj (mask word : Nat) : Prop := word &&& mask = word
theorem q27 {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, quj mask w) (aw : q55 mask bank word) :
    quj mask word := by
  rcases aw with rfl | rfl | hw
  · simp [quj]
  · simp [quj]
  · exact all _ hw
theorem qay {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, quj mask w) (g : qgq mask bank out) :
    quj mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := q8s (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := q27 all ha
    unfold quj at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := q27 all ha
    have mb := q27 all hb
    simp only [quj] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := q27 all ha
    have mb := q27 all hb
    unfold quj at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
def q36 (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ qan mask a ∧ qan mask b ∧
    a ≠ b ∧ out = qo4 d a b
theorem q33 {bank : List Nat}
    (all : ∀ w ∈ bank, quj mask w) (d : Bool) {a b : Nat}
    (ha : q55 mask bank a) (hb : q55 mask bank b) :
    qor mask bank (qo4 d a b) ∨ q36 mask bank (qo4 d a b) := by
  have c0 : qor mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : qor mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : q55 mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ qan mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := q27 all ha
  have mb : b &&& mask = b := q27 all hb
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
  · rw [q6s]
    cases d
    · exact Or.inl (by simpa [qo4] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [qo4, hz] using c0)
      · exact Or.inl (by simpa [qo4, hm] using cm)
      · exact Or.inl (by simpa [qo4, qor] using
          (Or.inl hv : qor mask bank b))
  · rw [hma, q6s]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [qo4, hz] using c0)
      · exact Or.inl (by simpa [qo4, hm] using cm)
      · exact Or.inl (by simpa [qo4, mb, qor] using
          (Or.inl hv : qor mask bank b))
    · exact Or.inl (by simpa [qo4, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [qo4] using c0)
    · exact Or.inl (by simpa [qo4, qor] using
        (Or.inl ha' : qor mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [qo4, ma, qor] using
        (Or.inl ha' : qor mask bank a))
    · exact Or.inl (by simpa [qo4, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [qo4, qor] using
      (Or.inl ha' : qor mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem q6n {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, quj mask w) (gate : qgq mask bank out) :
    qor mask bank out ∨ q7x mask bank out := by
  have c0 : qor mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : qor mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : q55 mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ qan mask w := by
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
  · subst out; exact (q33 all false ha hb).imp id Or.inr
  · subst out; exact (q33 all true ha hb).imp id Or.inr
theorem q1n {roots values : List Nat}
    (all : ∀ w ∈ roots, quj mask w) (builds : qb8 mask roots values)
    (hit : q55 mask (values ++ roots) target) (p : qan mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, quj mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact qay all builds.1
      · exact all _ hv
    have ht : q55 mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := qk7 live (q6n all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩
theorem q4q {x w : Nat} {ws : List Nat} :
    x ∈ qbn w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [qbn]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: qbn w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem q24 {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (qbn w ws).Nodup := by
  induction ws with
  | nil => simp [qbn]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: qbn w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [q4q, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem q4b (w : Nat) (ws : List Nat) :
    (qbn w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [q4q]
theorem q63 {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
theorem q2b {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    qf9 a b op keep % 4 = keep ∧
    qf9 a b op keep / 4 % 3 = op ∧
    qf9 a b op keep / (4 * 3 * 64) = a ∧
    qf9 a b op keep / (4 * 3) % 64 = b := by
  unfold qf9
  omega
def qjn (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w
theorem qdq {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (qjn save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem qbs (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ qjn save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem qmc {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (qjn (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [qjn, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [qjn, hw, q63 nd, eq]
theorem q90 {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (qjn (decide (b ∈ U)) b (qjn (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := qmc nd eq
  rw [x] at h
  exact qmc (qdq nd _ _) h
theorem qm1 {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem qd2 {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : qan mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    qco mask (qf9 a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, qbn (mask ^^^ x) (qjn (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := q2b (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [qco, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, qjn]
theorem q9h {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : qan mask (qo4 d x y)) (fresh : qo4 d x y ∉ ws) :
    qco mask (qf9 a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, qbn (qo4 d x y)
        (qjn (keep.testBit 1) y (qjn (keep.testBit 0) x ws)),
        (qo4 d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := q2b (a := a) hb64 oh hk
  simp only [qco, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, qjn, qo4, qan]
def qcv (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset
def qhe (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    qco mask (qf9 a b op keep) state = some child
theorem q4v {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, qhe mask (fuel, ws, history) child ∧ qcv mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := qm1 xm
  have p := q2m tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := qjn save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, qbn (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := qd2 (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨q24 (qdq nd save x) (fun h => fn (qbs save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (qbn (mask ^^^ x) rest).toFinset
    rw [q4b, qmc nd he]
    exact tail
theorem q2n {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : qo4 d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (qo4 d x y) U)) :
    ∃ child, qhe mask (fuel, ws, history) child ∧ qcv mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := qm1 xm
  have hy : ws.getD b 0 = y := qm1 ym
  let v := qo4 d x y
  have p := q2m tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := qjn saveY y (qjn saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, qbn v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := q9h (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨q24 (qdq (qdq nd saveX x) saveY y)
      (fun h => fn (qbs saveX x ws _ (qbs saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (qbn v rest).toFinset
    rw [q4b, q90 nd xy he]
    exact tail
theorem q5o {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : qcv mask target state) :
    target ∈ state.2.1 ∨ ∃ child, qhe mask state child ∧ qcv mask target child := by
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
    · exact q4v nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← qm1 xm, same, qm1 ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact q2n nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : qo4 d y x ∉ insert y (insert x U) := by
        rw [q6s d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (qo4 d y x) U) := by
        rw [q6s d y x]; exact tail
      exact q2n nd width cap eq' xy.symm (by omega) fresh' tail'
theorem q1p (base : List Nat) (token : Nat) : (qej base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then qej ws (token >>> 1)
      else w :: qej ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem qfg (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (qej base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [qej]⟩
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
    · change (if code &&& 1 == 0 then qej ws (code >>> 1)
        else w :: qej ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem qb1 {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : qi7 i j mask)
    (all : ∀ w ∈ S, qi7 i j w) : qi7 i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [qi7, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [qi7, qo4, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem q2g {i : Nat} (mt : quj mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def qjf (rows : Nat) : Nat := 2 ^ rows - 1
theorem quy (v : BitVec rows) : (~~~v).toNat = qjf rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem q25 {bank : List Nat} {w : Nat}
    (av : q55 mask bank w) : qgq mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩
theorem q2l (bank : List (BitVec rows)) (i : Nat) :
    q55 (qjf rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def qdm (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => qdm m g n s ∨
    (∃ a ∈ s, qdm m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, qdm m g n (insert (qo4 d a b) s))
theorem qa7 {m g : Nat} {n s q} (sub : s ⊆ q) (h : qdm m g n s) : qdm m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)
abbrev qby (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m
def qmo (m : Nat) (s : Finset (Nat)) := s.filter (qby m)
def q6i (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m
theorem qvq {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (qmo m (insert a s)).card = (qmo m s).card + (if qby m a then 1 else 0) := by
  by_cases f : qby m a <;> simp [qmo,Finset.filter_insert,f,ha]
theorem qw7 (m a : Nat) (s : Finset (Nat)) :
    (qmo m (insert a s)).card ≤ (qmo m s).card + (if qby m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [qvq old]
theorem qw2 (m a : Nat) (s : Finset (Nat)) :
    q6i m (insert a s) = insert (a &&& m) (q6i m s) := Finset.image_insert ..
theorem qva {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem qf2 (m a b : Nat) (d : Bool) :
    qo4 d a b &&& m = qo4 d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [qo4, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem qvz {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    qby m (mask ^^^ a) ↔ qby m a := by
  unfold qby
  rw [qva sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
theorem qup {m a b : Nat} {d : Bool} (ha : qby m a) (hb : qby m b) :
    qby m (qo4 d a b) := by
  unfold qby at *
  rw [qf2]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [qo4, ha, hb]
theorem qg6 {m a b : Nat} {d : Bool} (h : qby m a ∨ qby m b) :
    qo4 d a b &&& m = 0 ∨ qo4 d a b &&& m = m ∨
      qo4 d a b &&& m = a &&& m ∨ qo4 d a b &&& m = b &&& m := by
  rw [qf2]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := q6y m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [qo4, *, top1, top2, right1, right2]
def q2u (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (q6i m s))
theorem q8k {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ qby m goal) :
    ∃ n, n+(qmo m s).card ≤ k ∧ qdm m (goal &&& m) n (q2u m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [qmo, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ q2u m {goal}
      simp [q2u,q6i]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [qvq nn] at cap
    have card := qw7 m a u
    have old : a &&& m ∈ q2u m (insert a u) := by simp [q2u,qw2]
    have sub : q2u m u ⊆ q2u m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : qby m a
    · have ff := (qvz submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,qa7 ?_ built⟩
      intro w hw
      simp only [q2u,qw2,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (qvz submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,qa7 ?_ built⟩)⟩
      intro w hw
      simp only [q2u,qw2,Finset.mem_insert] at hw ⊢
      rw [qva submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := qo4 d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(qmo m (insert v u)).card ≤ k at cap
    rw [qvq nn] at cap
    have ca := qw7 m a (insert b u)
    have cb := qw7 m b u
    by_cases simple : qby m a ∨ qby m b
    · have budget : n + (qmo m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : qby m a <;> by_cases fb : qby m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : qby m v := qup fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,qa7 ?_ built⟩
      intro w hw
      simp only [q2u,qw2,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := qg6 (d := d) simple
        tauto
      · tauto
    · have fa : ¬qby m a := fun h => simple (Or.inl h)
      have fb : ¬qby m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,qa7 ?_ built⟩)⟩
      · simp [q2u,qw2]
      · simp [q2u,qw2]
      · intro w hw
        simp only [q2u,qw2,Finset.mem_insert] at hw ⊢
        rw [qf2] at hw
        tauto
theorem q2a {mask : Nat} {bank : List Nat} {v : Nat} :
    qcf mask bank v = true ↔ q55 mask bank v := by
  simp [qcf, q55, or_assoc]
theorem q1q {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : qcz mask bank v a b = true) : qgq mask bank v := by
  simp only [qcz, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, q2a] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩
theorem qc (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : qb8 mask bank (q3n mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change qb8 mask bank
      (if needed.contains (w &&& mask) && !qcf mask bank (w &&& mask) &&
          qcz mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: q3n mask needed recipes ((w &&& mask) :: bank)
      else q3n mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨q1q (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _
theorem q4u (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    qef mask words = (qmo mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : qkm mask w = true ↔ qby mask w := by
      simp [qkm, qby]
    change (if qkm mask w then qef mask ws + 1 else qef mask ws) = _
    rw [List.toFinset_cons, qvq fresh, ih nd.2]
    by_cases h : qby mask w
    · simp [h, bool.mpr h]
    · have no : qkm mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
theorem q6r {mask : Nat} {roots first second : List Nat}
    (left : qb8 mask roots first)
    (right : qb8 mask (first ++ roots) second) :
    qb8 mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : qb8 mask bank vals) : qb8 mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨qbc (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right
theorem q30 {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : qdm mask goal n pool) (supply : ∀ w ∈ pool, q55 mask bank w) :
    ∃ values, values.length ≤ n ∧ qb8 mask bank values ∧
      q55 mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : qgq mask bank w)
        (tail : qdm mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ qb8 mask bank values ∧
          q55 mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, q55 mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact q1k (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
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
    · apply add (w := qo4 d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [qo4]⟩
def q8u (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem qe7 (f : (Fin rows → Bool)) (i : Fin rows) :
    (q8u f).getLsbD i.val = f i := by
  simp only [q8u, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem qft (a b : (Fin rows → Bool)) :
    q8u (fun i => a i && b i) = q8u a &&& q8u b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, qe7 a ⟨i, hi⟩, qe7 b ⟨i, hi⟩, qe7 _ ⟨i, hi⟩]
theorem qk6 (a b : (Fin rows → Bool)) :
    q8u (fun i => a i || b i) = q8u a ||| q8u b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, qe7 a ⟨i, hi⟩, qe7 b ⟨i, hi⟩, qe7 _ ⟨i, hi⟩]
def qdn (f : (Fin rows → Bool)) : Nat := (q8u f).toNat
def qq5 (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  qdn fun i => word.testBit (sourceIndex i).val
theorem qfl : qdn (fun _ : Fin rows => false) = 0 := by
  have eq : q8u (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [qe7 _ ⟨i, hi⟩]
    simp
  simp [qdn, eq]
theorem q8h (sourceIndex : Fin rows → Fin rows) : qq5 sourceIndex 0 = 0 := by
  simpa [qq5] using (qfl (rows := rows))
theorem qcu (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    qq5 sourceIndex (a &&& b) = qq5 sourceIndex a &&& qq5 sourceIndex b := by
  simp only [qq5, Nat.testBit_and, qdn, qft, BitVec.toNat_and]
theorem qdh (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    qq5 sourceIndex (a ||| b) = qq5 sourceIndex a ||| qq5 sourceIndex b := by
  simp only [qq5, Nat.testBit_or, qdn, qk6, BitVec.toNat_or]
theorem qaf (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    qq5 sourceIndex (a ^^^ b) = qq5 sourceIndex a ^^^ qq5 sourceIndex b := by
  have eq : q8u (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      q8u (fun i => a.testBit (sourceIndex i).val) ^^^
      q8u (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, qe7 _ ⟨i, hi⟩, qe7 _ ⟨i, hi⟩, qe7 _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [qq5, qdn, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem qh (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : qvt oldMask bank src minimum)
    (masks : qq5 sourceIndex newMask = oldMask)
    (goal : qq5 sourceIndex dst = src)
    (supply : ∀ w ∈ roots, q55 oldMask bank (qq5 sourceIndex w)) :
    qvt newMask roots dst minimum := by
  apply ql5 (qq5 sourceIndex) (q8h sourceIndex) masks
    (fun w => by rw [qaf, masks]) (qcu sourceIndex) (qdh sourceIndex) supply
  rwa [goal]
theorem qb3 (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (qq5 sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  qe7 _ i
theorem q2t (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (qq5 sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (q8u _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem qat (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : quj (qjf rows) a) (bb : quj (qjf rows) b)
    (eq : qq5 sourceIndex a = qq5 sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [qb3, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, qjf, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
theorem qrm (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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
theorem quw (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem quo (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem qvx (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem qvu (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
def q9c (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem qc4 {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : q9c goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := qo4 op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (q78 tail).2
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
    · exact qrm goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => quw a b e i h1 h2 h3) (fun e i h1 h2 h3 => quo a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact qrm goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => qvx a b e i h1 h2 h3) (fun e i h1 h2 h3 => qvu a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)
theorem q6g {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
        · exact ⟨a, Finset.mem_insert_self .., quw a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            quo a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., qvx a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            qvu a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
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
def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)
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
def avOK1Cov (as : List ℕ) : Bool :=
  Nat.beq (Nat.land (orL as) full) full && avOK1 as
theorem orL_tb (q : ℕ) : ∀ as : List ℕ, (orL as).testBit q = true ↔ ∃ a ∈ as, a.testBit q = true
  | [] => by simp [orL]
  | a :: l => by
    simp only [orL, tb_lor, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, orL_tb q l]
theorem avOK1Cov_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1Cov (zs.map Prod.snd) = true := by
  unfold avOK1Cov
  rw [Bool.and_eq_true]
  refine ⟨?_, avOK1_sound hP⟩
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, full_tb]
  by_cases hq : q < 144
  · obtain ⟨z, hz, hzq⟩ := hP.cov q hq
    have h1 : (orL (zs.map Prod.snd)).testBit q = true :=
      (orL_tb q _).mpr ⟨z.2, List.mem_map_of_mem hz, hP.sub z hz q hzq⟩
    simp [hq, h1]
  · simp [hq]
end PackedRect
def q8p (w : (Nat × Nat × Nat)) : Nat := w.1
def qb0 (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
theorem q12 {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : qb0 mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    q8p entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [qb0, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, qi7 p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [q8p, e] using hx)
    simpa [hw, qi7] using h
  have agree := qb1 live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [qi7, tp, falseBit] at agree
theorem q18 {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (qb0 mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map q8p).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact q12 (List.all_eq_true.mp ok entry mem) sub live
theorem q4g {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : qan mask target)
    (masked : ∀ w ∈ stock, quj mask w)
    (ok : witnesses.all (qb0 mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : qan cut (target &&& cut))
    (supplies : ∀ w ∈ stock, q55 cut cutStock (w &&& cut))
    (known : qvt cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (qmo cut (witnesses.map q8p).toFinset).card) :
    qvt mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := q1n masked build hit proper
  have subW := q18 ok sub live
  have subFlat : qmo cut (witnesses.map q8p).toFinset ⊆ qmo cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬qby cut target := by simpa [qby, qan] using cutProper
  obtain ⟨n, budget, built⟩ := q8k live cut submask pf
  have starts : ∀ w ∈ q2u cut S, q55 cut cutStock w := by
    intro w hw
    simp only [q2u, q6i, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys,len,built',out⟩ := q30 built starts
  have lower := known ys built' out
  omega
def q1v (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
def qn7 (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ qq5 select mask = mask ∧ qq5 select goal = goal
def qob (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def qfv (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem q4z : qfv (fun _ => 0) := by
  simp [qfv]
theorem q7v {f g : Nat → Nat} (hf : qfv f) (hg : qfv g) :
    qfv (fun w => f w ||| g w) := by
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
theorem q46 (mask n : Nat) : qfv (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem q2d (mask n : Nat) : qfv (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem q35 (move : (List (Nat × Nat) × List (Nat × Nat))) : qfv (qob move) := by
  obtain ⟨left, right⟩ := move
  unfold qob
  apply q7v
  · induction left with
    | nil => exact q4z
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact q7v (q46 part count) ih
  · induction right with
    | nil => exact q4z
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact q7v (q2d part count) ih
def qt3 (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (qob step w)) move) w
theorem q9m : qfv id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem q4s {f g : Nat → Nat} (hf : qfv f) (hg : qfv g) :
    qfv (fun w => f (g w)) := by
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
theorem q49 (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : qfv (qt3 move) := by
  induction move with
  | nil => exact q9m
  | cons op ops ih =>
    change qfv (fun w => qt3 ops (qob op w))
    exact q4s ih (q35 op)
theorem q4k (select : Fin rows → Fin rows) : qfv (qq5 select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (qq5 select w).testBit ii.val = true ↔ _
    rw [qb3]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (qq5 select (2 ^ (select ii).val)).testBit ii.val = true
      rw [qb3, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (qq5 select (2^j)).testBit ii.val = true at bit
      rw [qb3, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [q2t _ _ _ (Nat.le_of_not_gt inside)]
    simp [q2t _ _ _ (Nat.le_of_not_gt inside)]
theorem qq {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : quj (qjf rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      qt3 move (2 ^ i.val) = qq5 select (2 ^ i.val))
    {w : Nat} (masked : quj mask w) : qt3 move w = qq5 select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [q49, q4k]
  have source {j : Nat} (bit : w.testBit j = true) :
      qt3 move (2^j) = qq5 select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, qjf, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem q75 {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      qq5 select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (qq5 select (2 ^ j.val)).testBit pos.val = _
    rw [qb3, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [q2t _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem q1s {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : quj (qjf rows) mask)
    (gm : quj mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      qt3 move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : qt3 move mask = mask) (sameGoal : qt3 move goal = goal) :
    qn7 mask goal select ∧ ∀ w, quj mask w → qt3 move w = qq5 select w := by
  have agree {w : Nat} (hw : quj mask w) : qt3 move w = qq5 select w :=
    qq bm (fun i h => (basis i h).trans (q75 left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [quj])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem q80 {mask w : Nat} (bm : quj (qjf rows) mask)
    (bw : quj mask w) : quj (qjf rows) w := by
  unfold quj at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem q1z {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : qn7 mask goal select) (maskBounds : quj (qjf rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, quj mask w) :
    LiveWord mask goal k t (S.image (qq5 select)) := by
  let f := qq5 select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : quj mask a) (mb : quj mask b) :
      f a = f b → a = b :=
    qat select auto.1 (q80 maskBounds ma) (q80 maskBounds mb)
  have proper {a : Nat} (ma : quj mask a) (ha : qan mask a) :
      qan mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [quj]) (eq.trans (q8h select).symm)),
      fun eq => ha.2 (inj ma (by simp [quj]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : quj mask v)
      (ms : ∀ w ∈ S, quj mask w) : f v ∉ S.image f := by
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
    have mv : quj mask v := by
      apply qay (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, quj mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change qq5 select (mask ^^^ a) = _
      rw [qaf, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := qo4 op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : quj mask v := by
      apply qay (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, qo4]⟩
    have hnew : ∀ w ∈ insert v U, quj mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = qo4 op (f a) (f b) := by
      cases op
      · exact qcu ..
      · exact qdh ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht
def q5q (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => qbn (qt3 m w) next) ws
theorem qax {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, qt3 m w = qq5 select w) :
    (q5q m ws).toFinset = ws.toFinset.image (qq5 select) := by
  induction ws with
  | nil => simp [q5q]
  | cons w ws ih =>
    change (qbn (qt3 m w) (q5q m ws)).toFinset = _
    rw [q4b, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def qil (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0
def qfb (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows
theorem q6k (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (qfb w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (qfb w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]
def qfz (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := qfb w chart.val
def qs3 (mask goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, mask.testBit (qil chart i.val) = true ∧ goal.testBit (qil chart i.val) = true) ∧
  (∀ i : Fin 12, mask.testBit (qil chart (12 + i.val)) = true ∧ goal.testBit (qil chart (12 + i.val)) = false)
def qc6 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (qs3 mask goal c) (by unfold qs3; infer_instance)
theorem q7l {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : qc6 mask goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    qs3 mask goal c := by
  subst chart
  unfold qs3
  exact of_decide_eq_true ok
theorem q71 (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (qfz chart w).testBit i = w.testBit (qil chart i) := by
  exact q6k w chart.val i (by rw [chart.property]; exact hi)
theorem q5r {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : qs3 mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (qil chart i) = true := (ok.1 ⟨i, hi⟩).1
theorem qgy {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : qs3 mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (qil chart i) = true := (ok.1 ⟨i, hi⟩).2
theorem q6j {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : qs3 mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (qil chart (12 + i)) = true := (ok.2 ⟨i, hi⟩).1
theorem qhb {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : qs3 mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (qil chart (12 + i)) = false := (ok.2 ⟨i, hi⟩).2
theorem q1h {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : qs3 mask goal chart) (nd : ws.Nodup) (kw : q9c goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (qfz chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (qil chart p) (qil chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (qfz chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) : (12 * a + b) / 12 = a ∧ (12 * a + b) % 12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega, ?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (qgy ok hp) (qgy ok hp') (qhb ok hn)
        (qhb ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (qgy ok (show q / 12 < 12 by omega))
        (qhb ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (qgy ok hp) (qhb ok hn)).2
      change (label (q / 12) (q % 12)).testBit (qil chart (q / 12)) = true ∧
        (label (q / 12) (q % 12)).testBit (qil chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (qfz chart w) (q / 12) (q % 12) hp hn
        ((q71 chart w (by omega)).trans h.1)
        ((q71 chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw
theorem qcj {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : qs3 mask goal chart) (tight : ws.length = fuel + 1)
    (viable : qcv mask goal (fuel, ws, [])) : PackedRect.rectOK1 (ws.map (qfz chart)) = true := by
  obtain ⟨nd, k, t, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (q78 live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have ht0 : t = 0 := by omega
  subst ht0
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  exact q1h ok nd (qc4 live hk)
def qbb (mask : Nat) (sign : Nat → Bool) (w : Nat) : Nat :=
  if sign w then mask ^^^ w else w
def qt (mask goal : Nat) (ws : Finset Nat) (sign : Nat → Bool) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ ws ∧ (qbb mask sign (f e i)).testBit e = true ∧
        (qbb mask sign (f e i)).testBit i = false) ∧
    (∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
theorem q2w (mask goal : Nat) (D D' : Finset Nat) (sign sign' : Nat → Bool)
    (u v w : Nat) (c : Nat → Nat → Bool) (f : Nat → Nat → Nat)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D ∧ sign x = sign' x)
    (hf : ∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ D' ∧ (qbb mask sign' (f e i)).testBit e = true ∧
        (qbb mask sign' (f e i)).testBit i = false)
    (hr : ∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qbb mask sign' w).testBit e = true → (qbb mask sign' w).testBit i = false →
      c e i = true → (qbb mask sign u).testBit e = true ∧ (qbb mask sign u).testBit i = false)
    (hcv : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qbb mask sign' w).testBit e = true → (qbb mask sign' w).testBit i = false →
      c e i = false → (qbb mask sign v).testBit e = true ∧ (qbb mask sign v).testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    qt mask goal D sign := by
  have hg : ∀ e i, f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i h
    rw [ite_eq_left h]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i hme he hmi hi
    dsimp only
    obtain ⟨h1, h2, h3⟩ := hf e i hme he hmi hi
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i hme hmi h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i hme hmi h2 h3 hcc⟩
    · rw [ite_eq_right hw]
      obtain ⟨hmem, hsg⟩ := hsub _ h1 hw
      exact ⟨hmem, by simpa [qbb, hsg] using h2, by simpa [qbb, hsg] using h3⟩
  · intro e i e' i' hme he hme' he' hmi hi hmi' hi' heq
    dsimp only at heq ⊢
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
        (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' hme he hme' he' hmi hi hmi' hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left h3, ite_eq_left h1, hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right h2] at heq'
        have hm := (hf e' i' hme' he' hmi' hi').1
        rcases hg e i h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right h1] at heq'
        have hm := (hf e i hme he hmi hi).1
        rcases hg e' i' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' hme he hme' he' hmi hi hmi' hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right h3n]
        exact h3
theorem qsp (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hai : a.testBit i <;> cases hbi : b.testBit i <;> simp_all
theorem qm6 (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem qu6 (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> simp_all
theorem qvn (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q1e {mask goal : Nat} {k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (tight : S.card + t = k + 1) :
    ∃ sign : Nat → Bool, qt mask goal S sign := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, _⟩ := live
    refine ⟨fun _ => false, fun _ _ => goal, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    intro e i _ he _ hi
    exact ⟨by simp, by simpa [qbb] using he, by simpa [qbb] using hi⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, rfl, rfl, pa, fresh, tail⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · let v := mask ^^^ a
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have tailSize := (q78 tail).2
      change (insert v U).card + u ≤ k + 1 at tailSize
      rw [Finset.card_insert_of_notMem vU] at tailSize
      have paCard := Finset.card_insert_le a U
      have aU : a ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        omega
      rw [Finset.card_insert_of_notMem aU] at tight
      obtain ⟨sign', f', hf', hr'⟩ := ih tail (by
        change (insert v U).card + u = k + 1
        rw [Finset.card_insert_of_notMem vU]
        omega)
      let sign : Nat → Bool := fun x => if x = a then !sign' v else sign' x
      have aNotIn : a ∉ insert v U := by simp [vA.symm, aU]
      have flipBit (r : Nat) (mr : mask.testBit r = true) :
          (qbb mask sign a).testBit r = (qbb mask sign' v).testBit r := by
        simp only [qbb, sign, ite_true, v]
        cases sign' v <;> simp [Nat.testBit_xor, mr]
      refine ⟨sign, fun e i => if f' e i = v then a else f' e i, ?_, ?_⟩
      · intro e i hme he hmi hi
        dsimp only
        obtain ⟨h1, h2, h3⟩ := hf' e i hme he hmi hi
        by_cases hv : f' e i = v
        · rw [hv] at h2 h3
          rw [ite_eq_left hv]
          exact ⟨Finset.mem_insert_self .., by rwa [flipBit e hme], by rwa [flipBit i hmi]⟩
        · rw [ite_eq_right hv]
          have hmem : f' e i ∈ U := (Finset.mem_insert.mp h1).resolve_left hv
          have hne : f' e i ≠ a := fun eq => aU (eq ▸ hmem)
          exact ⟨Finset.mem_insert_of_mem hmem,
            by simpa [qbb, sign, hne] using h2,
            by simpa [qbb, sign, hne] using h3⟩
      · intro e i e' i' hme he hme' he' hmi hi hmi' hi' heq
        dsimp only at heq ⊢
        have hInj : ∀ x ∈ insert v U, ∀ y ∈ insert v U,
            (if x = v then a else x) = (if y = v then a else y) → x = y := by
          intro x hx y hy hxy
          by_cases hxv : x = v <;> by_cases hyv : y = v
          · exact hxv.trans hyv.symm
          · rw [ite_eq_left hxv, ite_eq_right hyv] at hxy
            exact absurd (hxy ▸ hy) aNotIn
          · rw [ite_eq_right hxv, ite_eq_left hyv] at hxy
            exact absurd (hxy.symm ▸ hx) aNotIn
          · simpa [hxv, hyv] using hxy
        have eqf := hInj _ (hf' e i hme he hmi hi).1 _ (hf' e' i' hme' he' hmi' hi').1 heq
        have hstep := hr' e i e' i' hme he hme' he' hmi hi hmi' hi' eqf
        rw [hstep]
    · let v := qo4 op a b
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have vB : v ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
      have tailSize := (q78 tail).2
      change (insert v U).card + t ≤ k + 1 at tailSize
      rw [Finset.card_insert_of_notMem vU] at tailSize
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
      have aNotIn : a ∉ insert v U := by simp [vA.symm, aU]
      have bNotIn : b ∉ insert v U := by simp [vB.symm, bU]
      obtain ⟨sign', f', hf', hr'⟩ := ih tail (by
        change (insert v U).card + t = k + 1
        rw [Finset.card_insert_of_notMem vU]
        omega)
      let s := sign' v
      let sign : Nat → Bool := fun x => if x = a ∨ x = b then s else sign' x
      have hsub : ∀ x ∈ insert v U, x ≠ v → x ∈ insert a (insert b U) ∧ sign x = sign' x := by
        intro x hx hnv
        have hxU : x ∈ U := (Finset.mem_insert.mp hx).resolve_left hnv
        have hxa : x ≠ a := fun eq => aU (eq ▸ hxU)
        have hxb : x ≠ b := fun eq => bU (eq ▸ hxU)
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxU), by simp [sign, hxa, hxb]⟩
      have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
      have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
      have hsa : sign a = s := by simp [sign]
      have hsb : sign b = s := by simp [sign]
      refine ⟨sign, ?_⟩
      cases hs : s with
      | false =>
        have hwa : qbb mask sign a = a := by simp [qbb, hsa, hs]
        have hwb : qbb mask sign b = b := by simp [qbb, hsb, hs]
        have hwv : qbb mask sign' v = qo4 op a b := by simp [qbb, s, hs, v]
        cases op
        · exact q2w mask goal _ _ sign sign' a b v (fun _ i => !(a.testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact quw a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact quo a b e i h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
        · exact q2w mask goal _ _ sign sign' a b v (fun e _ => a.testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact qvx a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact qvu a b e i h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
      | true =>
        have hwa : qbb mask sign a = mask ^^^ a := by simp [qbb, hsa, hs]
        have hwb : qbb mask sign b = mask ^^^ b := by simp [qbb, hsb, hs]
        have hwv : qbb mask sign' v = mask ^^^ qo4 op a b := by simp [qbb, s, hs, v]
        cases op
        · exact q2w mask goal _ _ sign sign' a b v (fun e _ => (mask ^^^ a).testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact qsp mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact qm6 mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
        · exact q2w mask goal _ _ sign sign' a b v (fun _ i => !((mask ^^^ a).testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact qu6 mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact qvn mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
theorem q6 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    {ws : List Nat} {sign : Nat → Bool}
    (ok : qs3 mask goal chart) (nd : ws.Nodup) (kw : qt mask goal ws.toFinset sign) :
    PackedRect.avOK1Cov (ws.map (fun w => PackedRect.rectW (qfz chart (qbb mask sign w)))) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (qil chart p) (qil chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (qfz chart (qbb mask sign w)))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) : (12 * a + b) / 12 = a ∧ (12 * a + b) % 12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega, ?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (q5r ok hp) (qgy ok hp) (q5r ok hp') (qgy ok hp')
        (q6j ok hn) (qhb ok hn) (q6j ok hn') (qhb ok hn')
        (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt q (by decide)
      have member := (good _ _ (q5r ok hp) (qgy ok hp) (q6j ok hn) (qhb ok hn)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (q5r ok hp) (qgy ok hp) (q6j ok hn) (qhb ok hn)).2
      change (qbb mask sign (label (q / 12) (q % 12))).testBit (qil chart (q / 12)) = true ∧
        (qbb mask sign (label (q / 12) (q % 12))).testBit (qil chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (qfz chart (qbb mask sign w)) (q / 12) (q % 12) hp hn
        ((q71 chart _ (by omega)).trans h.1)
        ((q71 chart _ (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1Cov_sound partition
  simpa only [List.map_map, Function.comp_def, part] using hw
def q6m {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem q2y {α : Type} (word : Nat) (cont : Nat → α) :
    q6m word cont = cont word := by cases word <;> rfl
def q4l (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => q6m w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem q29 (words : List Nat) (cont : List Nat → Bool) :
    q4l words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change q6m w (fun v => q4l ws (fun rest => cont (v :: rest))) = _
    rw [q2y, ih]
def q2h (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (q8p entry))
def qis (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (qdt stock fuel token) else none
      else (previous (parent - 1)).bind (qco mask token)) (fuel + 1)) i
def q6o (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      q6m (p &&& w) (fun up =>
        q6m (n &&& w) (fun down =>
          rest up down &&
            q6m (p ^^^ up) (fun offP =>
              q6m (if directed then n else n ^^^ down) (rest offP))))) ws
theorem qa3 {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem qu {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : q6o directed ws positive negative = false) :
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
      q6m (positive &&& w) (fun up =>
        q6m (negative &&& w) (fun down =>
          q6o directed ws up down &&
            q6m (positive ^^^ up) (fun offP =>
              q6m (if directed then negative else negative ^^^ down)
                (q6o directed ws offP))))) = false at fail
    simp only [q2y, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := qa3 hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply qa3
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
theorem q1d {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : quj mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    q6o directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : q6o directed ws goal (mask ^^^ goal) = false := by
    cases h : q6o directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := qu openPair
  have pm := q2g goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => q2g goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := qb1 live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,qi7] using agree w (List.mem_toFinset.mp hw))
    simp [qi7, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := q6g live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same
def q4f (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      q6m tag.1 (fun up => q6m tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use
theorem q26 (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    q4f tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change q6m a (fun up => q6m b (fun down =>
      q4f rest (fun tail => use ((up,down)::tail)))) = _
    simp only [q2y, ih]
def q11 (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2
def q61 (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))
def q3s (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      q6m (q11 directed full tag) (fun column =>
        more (fun acc =>
          q6m (acc.1 ||| column) (fun once =>
            q6m (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              q6m (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use
theorem q23 (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : q3s directed full tags use =
    use (tags.foldr (fun tag acc => q61 acc (q11 directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change q6m (q11 directed full tag) (fun column =>
      q3s directed full tags (fun acc =>
        q6m (acc.1 ||| column) (fun once =>
          q6m (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            q6m (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [q2y, ih]
    rfl
def qcs (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      q6m (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0
def q5j (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)
theorem q6l {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : quj mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : q5j mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := qb1 live ((q2g masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, qi7] using pair)
    simp [qi7, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := q6g live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair
def q6f (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1
def qc7 (n fuel token : Nat) : Bool :=
  q6f n (token / 4 % 3) (token % 4) > (fuel-1) + 1
def qpx (ws : List Nat) (op keep x y : Nat) : List Nat :=
  qjn (op == 2 || keep.testBit 1) y (qjn (keep.testBit 0) x ws)
def q9o (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x
def q2s (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, qbn out (qpx ws op keep x y), (out,x,y) :: history)
theorem q13 {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    q2s mask state a b op keep x y (q9o mask op x y) =
      qco mask (qf9 a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := q2b (a := a) hb hop hk
  simp only [qco, keepEq, opEq, aEq, bEq]
  rfl
def q9i (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, qvg positive width i, qvg negative width i) :: next (i+1)) stock) 0
def qd1 (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token
def qaz (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank
def q7g (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank
def qbq (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (q9o mask op x.1 y.1, q9o full op x.2.1 y.2.1, q9o full op x.2.2 y.2.2)
  q7g tag (qaz (op == 2 || keep.testBit 1) y.1 (qaz (keep.testBit 0) x.1 bank))
def q6p (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then qd1 root token
      else qbq mask (qjf width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags
def qas (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem q2z {mask : Nat} {ws : List Nat} (ok : qas mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, quj mask w := by
  simp only [qas, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
theorem q1o (w : Nat) (ws : List Nat) :
    (qbn w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: qbn w ws).length = _
    split <;> simp [ih]
theorem q41 (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (qjn keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [qjn]
theorem q6z {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qco mask token state = some child)
    (wide : qc7 state.2.1.length state.1 token = true) :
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
  let rest := qjn b y (qjn a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, qbn z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, qbn z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (qbn z rest).length > fuel - 1 + 1
  rw [q1o]
  have h1 := q41 a x ws
  have h2 := q41 b y (qjn a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
theorem qa4 {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ qjn keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [qjn, nd.mem_erase_iff, and_comm] using h
  · simpa [qjn] using h
theorem q64 {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (qjn keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd
theorem q32 {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qco mask token state = some child)
    (masked : ∀ w ∈ state.2.1, quj mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, quj mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := qjn (op == 2 || keep.testBit 1) y (qjn (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, qbn z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, qbn z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : q55 mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : quj mask z := by
    apply qay masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases q4q.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply qbs (keep.testBit 0) x ws w
    exact qbs (op == 2 || keep.testBit 1) y _ w other
def qab (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, qn7 mask goal select ∧
      ∀ w, quj mask w → qt3 m w = qq5 select w
def ql4 (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray
def ql {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& qjf width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      qt3 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    qt3 move mask = mask ∧ qt3 move goal = goal
def q1u {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& qjf width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      qt3 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    qt3 move mask = mask ∧ qt3 move goal = goal)
theorem q10 {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : q1u mask goal entry = true) : ql mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold ql
  exact of_decide_eq_true ok
theorem q1x {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (q1u mask goal) = true) :
    qab mask goal width (ql4 cert) := by
  intro i m get
  simp only [ql4, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      q10 (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, q1s left right bm gm basis mm mg⟩
def q1w (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem qi {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, quj mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
theorem q1l {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => qcf oldMask old (rename w)) = true) :
    ∀ w ∈ new, q55 oldMask old (rename w) := by
  intro w hw
  exact q2a.mp (List.all_eq_true.mp h w hw)
abbrev qw9 := Nat × List Nat × List (Nat × Nat × Nat)
abbrev qw4 := Nat × List Nat × Nat × Nat
abbrev qvy := Nat × List Nat × Nat × Nat × Nat × List (Nat × Nat)
abbrev qw3 := { rows : List Nat // rows.length = 24 }
abbrev qwa := List (List (Nat × Nat) × List (Nat × Nat))
theorem q4e (a b : Nat) : Nat.beq a b = (a == b) := rfl
theorem q72 {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  beq_eq_false_iff_ne.mpr h
def qur (v : Nat) (l : List Nat) : Bool :=
  List.rec false (fun x _ next => if Nat.beq x v then true else next) l
theorem qev (v : Nat) (l : List Nat) : qur v l = l.contains v := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (if Nat.beq x v then true else qur v xs) = (x :: xs).contains v
    rw [ih, List.contains_cons, q4e]
    by_cases h : x = v
    · subst h; simp
    · have h1 : (x == v) = false := beq_eq_false_iff_ne.mpr h
      have h2 : (v == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp [h1, h2]
theorem qca {v : Nat} {l : List Nat} : qur v l = true ↔ v ∈ l := by
  rw [qev, List.contains_iff_mem]
def qw5 (x s : Nat) : Nat :=
  q6m x fun v => Nat.lor v (Nat.shiftRight v s)
def qw0 (x s : Nat) : Nat :=
  q6m x fun v => Nat.lor v (Nat.shiftLeft v s)
def qtc (p : Nat) : Nat :=
  Nat.land (qw5 (qw5 (qw5 (qw5 p 6) 3) 1) 1) PackedRect.rowM
def qrc (p : Nat) : Nat :=
  Nat.land (qw5 (qw5 (qw5 (qw5 p 96) 48) 24) 12) 4095
def qvv (p : Nat) : Nat :=
  q6m (Nat.land p PackedRect.full) fun pf =>
    q6m (qtc pf) fun rp =>
      q6m (qrc pf) fun cp =>
        Nat.land (qw0 (qw0 (qw0 (qw0 rp 6) 3) 1) 1)
                 (qw0 (qw0 (qw0 (qw0 cp 96) 48) 24) 12)
def qwb (as : List Nat) (o t : Nat) (k : Nat → Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => Nat → Nat → (Nat → Nat → Bool) → Bool)
    (fun o t cont => cont o t)
    (fun a _ ih o t cont =>
      q6m (Nat.lor o a) fun o' =>
        q6m (Nat.lor t (Nat.land o a)) fun t' =>
          ih o' t' cont)
    as) o t k
def qjd (invT : Nat) (as : List Nat) (acc : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool)
    (fun _ => true)
    (fun a _ ih acc =>
      q6m (qvv (Nat.land a invT)) fun p =>
        Nat.beq (Nat.land p a) p &&
        Nat.beq (Nat.land acc p) 0 &&
        q6m (Nat.lor acc p) fun acc' => ih acc')
    as) acc
def qg3 (as : List Nat) : Bool :=
  qwb as 0 0 fun o t =>
    Nat.beq (Nat.land o PackedRect.full) PackedRect.full &&
    q6m (Nat.xor t PackedRect.full) fun invT =>
      qjd invT as 0
def qvs (x J : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 =>
    q6m (qvs x J e) fun r =>
      if PackedRect.tb x e then Nat.lor (Nat.shiftLeft J (Nat.mul 12 e)) r else r
def quc (x : Nat) : Nat :=
  q6m x fun v =>
    q6m (Nat.xor (Nat.shiftRight v 12) 4095) fun J =>
      qvs v J 12
theorem qqe (x s : Nat) : qw5 x s = PackedRect.orS x s := by
  simp [qw5, PackedRect.orS, q2y]
theorem qjg (x s : Nat) : qw0 x s = PackedRect.orSL x s := by
  simp [qw0, PackedRect.orSL, q2y]
theorem qkg (p : Nat) : qvv p = PackedRect.hull p := by
  simp [qvv, qtc, qrc, PackedRect.hull, PackedRect.hullC, PackedRect.rowsOf,
    PackedRect.colsOf, q2y, qqe, qjg]
theorem qv3 (as : List Nat) (o t : Nat) (k : Nat → Nat → Bool) :
    qwb as o t k = k (Nat.lor o (PackedRect.orL as)) (PackedRect.tw as o t) := by
  induction as generalizing o t with
  | nil =>
    change k o t = k (o ||| 0) t
    simp
  | cons a l ih =>
    change q6m (Nat.lor o a) (fun o' =>
      q6m (Nat.lor t (Nat.land o a)) (fun t' => qwb l o' t' k)) = _
    rw [q2y, q2y, ih]
    change k ((o ||| a) ||| PackedRect.orL l) _ =
      k (o ||| (a ||| PackedRect.orL l)) _
    rw [Nat.lor_assoc]; rfl
theorem q84 (t : Nat) (as : List Nat) (acc : Nat) :
    qjd (Nat.xor t PackedRect.full) as acc = PackedRect.hullsOK t as acc := by
  induction as generalizing acc with
  | nil => rfl
  | cons a l ih =>
    change q6m (qvv (Nat.land a (Nat.xor t PackedRect.full))) (fun p =>
      Nat.beq (Nat.land p a) p && Nat.beq (Nat.land acc p) 0 &&
      q6m (Nat.lor acc p) (fun acc' => qjd (Nat.xor t PackedRect.full) l acc')) = _
    simp only [q2y, qkg, ih, PackedRect.hullsOK, PackedRect.priv, Bool.and_assoc]
theorem q5w (as : List Nat) : qg3 as = PackedRect.avOK1Cov as := by
  unfold qg3 PackedRect.avOK1Cov PackedRect.avOK1
  rw [qv3, q2y, q84]
  have h0 : Nat.lor 0 (PackedRect.orL as) = PackedRect.orL as := Nat.zero_or _
  rw [h0]
def qv9 (as : List Nat) : Bool :=
  qwb as 0 0 fun _ t =>
    q6m (Nat.xor t PackedRect.full) fun invT => qjd invT as 0
theorem qdg (as : List Nat) : qv9 as = PackedRect.avOK1 as := by
  unfold qv9 PackedRect.avOK1
  rw [qv3, q2y, q84]
theorem qj7 (x J : Nat) : ∀ n, qvs x J n = PackedRect.rect x J n
  | 0 => rfl
  | n + 1 => by
    unfold qvs PackedRect.rect
    rw [q2y, qj7 x J n]
    cases PackedRect.tb x n <;> simp
theorem qdr (x : Nat) : quc x = PackedRect.rectW x := by
  simp [quc, PackedRect.rectW, q2y, qj7]
theorem q7n (w : Nat) (rows : List Nat) : qfb w rows < 2 ^ rows.length := by
  induction rows with
  | nil => simp [qfb]
  | cons r rs ih =>
    change (((w >>> r) &&& 1) ||| (qfb w rs <<< 1)) < 2 ^ (rs.length + 1)
    have hb : ((w >>> r) &&& 1) < 2 := by
      have : ((w >>> r) &&& 1) ≤ 1 := Nat.and_le_right
      omega
    have hlo : (((w >>> r) &&& 1) ||| (qfb w rs <<< 1)) =
        (qfb w rs) * 2 + ((w >>> r) &&& 1) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      cases i with
      | zero =>
        simp only [Nat.not_le.mpr (by decide : 0 < 1), decide_false, Bool.false_and, Bool.or_false]
        have hm : (qfb w rs * 2 + ((w >>> r) &&& 1)) % 2 = ((w >>> r) &&& 1) % 2 := by omega
        simp [Nat.testBit_zero, hm]
      | succ i =>
        have hgt : 1 ≤ i + 1 := by omega
        have hsub : i + 1 - 1 = i := by omega
        have hzero : ((w >>> r) &&& 1).testBit (i + 1) = false := by
          apply Nat.testBit_lt_two_pow
          have : 2 ≤ 2 ^ (i + 1) := by
            calc 2 = 2 ^ 1 := by rfl
            _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hge : decide (i + 1 ≥ 1) = true := decide_eq_true (by omega)
        rw [hzero, Bool.false_or, hge, Bool.true_and, hsub]
        have hdiv : (qfb w rs * 2 + ((w >>> r) &&& 1)) / 2 = qfb w rs := by omega
        rw [Nat.testBit_succ, hdiv]
    rw [hlo, Nat.pow_succ]
    omega
theorem q42 {mask goal : Nat} {c : qw3}
    (ok : qs3 mask goal c) (w : Nat) :
    qfz c (mask ^^^ w) = 16777215 ^^^ qfz c w := by
  have h16 : (16777215 : Nat) = 2 ^ 24 - 1 := by decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, h16, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 24
  · rw [q71 c (mask ^^^ w) hi, q71 c w hi, Nat.testBit_xor, decide_eq_true hi]
    have hm : mask.testBit (qil c i) = true := by
      by_cases h12 : i < 12
      · exact q5r ok h12
      · have hsub : 12 + (i - 12) = i := by omega
        rw [← hsub]
        exact q6j ok (by omega)
    rw [hm]
  · have hge : 24 ≤ i := Nat.le_of_not_lt hi
    have hlt1 : qfz c (mask ^^^ w) < 2 ^ i := by
      calc qfz c (mask ^^^ w) < 2 ^ c.val.length := q7n _ _
      _ = 2 ^ 24 := by rw [c.property]
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    have hlt2 : qfz c w < 2 ^ i := by
      calc qfz c w < 2 ^ c.val.length := q7n _ _
      _ = 2 ^ 24 := by rw [c.property]
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2, decide_eq_false hi]
    rfl
def q2p (ws : List Nat) (bit p n accP accN : Nat)
    (k : Nat → Nat → Bool) : Bool :=
  (List.rec
    (motive := fun _ => Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool)
    (fun _ _ _ ap an cont => cont ap an)
    (fun w rest ih b p n ap an cont =>
      if Nat.beq p 0 || Nat.beq n 0 then cont ap an
      else
        q6m (p &&& w) fun p1 =>
          q6m (n &&& w) fun n1 =>
            q6m (p ^^^ p1) fun p0 =>
              q6m (n ^^^ n1) fun n0 =>
                match q6o false rest p1 n0 with
                | false =>
                  match q6o false rest p0 n1 with
                  | false => true
                  | true =>
                    q6m (ap ||| b) fun ap1 =>
                      if !Nat.beq (ap1 &&& an) 0 then true
                      else q6m (b + b) fun b2 =>
                        ih b2 p1 n1 ap1 an (fun ap2 an2 =>
                          if !Nat.beq (ap2 &&& an2) 0 then true
                          else ih b2 p0 n0 ap2 an2 cont)
                | true =>
                  match q6o false rest p0 n1 with
                  | false =>
                    q6m (an ||| b) fun an1 =>
                      if !Nat.beq (ap &&& an1) 0 then true
                      else q6m (b + b) fun b2 =>
                        ih b2 p1 n1 ap an1 (fun ap2 an2 =>
                          if !Nat.beq (ap2 &&& an2) 0 then true
                          else ih b2 p0 n0 ap2 an2 cont)
                  | true =>
                    q6m (b + b) fun b2 =>
                      ih b2 p1 n1 ap an (fun ap2 an2 =>
                        if !Nat.beq (ap2 &&& an2) 0 then true
                        else ih b2 p0 n0 ap2 an2 cont))
    ws) bit p n accP accN k
theorem qa {mask : Nat} {all : List Nat} {sign : Nat → Bool} {f : Nat → Nat → Nat}
    {ws : List Nat} {idx bit p n ap an : Nat} {cont : Nat → Nat → Bool}
    (hDrop : all.drop idx = ws) (hBit : bit = 1 <<< idx)
    (hAcc : (∀ j, ap.testBit j = true → sign (all.getD j 0) = false) ∧
            (∀ j, an.testBit j = true → sign (all.getD j 0) = true))
    (hAct : ∀ p' n', p.testBit p' = true → n.testBit n' = true →
      f p' n' ∈ ws ∧ mask.testBit p' = true ∧ mask.testBit n' = true ∧
      (qbb mask sign (f p' n')).testBit p' = true ∧
      (qbb mask sign (f p' n')).testBit n' = false)
    (hCont : ∀ fp fn,
      (∀ j, fp.testBit j = true → sign (all.getD j 0) = false) →
      (∀ j, fn.testBit j = true → sign (all.getD j 0) = true) →
      cont fp fn = false) :
    q2p ws bit p n ap an cont = false := by
  have sepNe {u : Nat} {p' n' : Nat} (hmp : mask.testBit p' = true) (hmn : mask.testBit n' = true)
      (h1 : (qbb mask sign u).testBit p' = true)
      (h2 : (qbb mask sign u).testBit n' = false)
      (heq : u.testBit p' = u.testBit n') : False := by
    cases hs : sign u <;> simp only [qbb, hs, Bool.false_eq_true, ite_false, ite_true,
      Nat.testBit_xor, hmp, hmn, heq] at h1 h2
    · exact Bool.noConfusion (h1.symm.trans h2)
    · exact Bool.noConfusion (h1.symm.trans h2)
  have noConflict {x y : Nat}
      (hx : ∀ j, x.testBit j = true → sign (all.getD j 0) = false)
      (hy : ∀ j, y.testBit j = true → sign (all.getD j 0) = true) :
      (!Nat.beq (x &&& y) 0) = false := by
    have hz : x &&& y = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases hxj : x.testBit j
      · rfl
      · cases hyj : y.testBit j
        · rfl
        · exact False.elim (Bool.noConfusion ((hx j hxj).symm.trans (hy j hyj)))
    simp [hz]
  induction ws generalizing idx bit p n ap an cont with
  | nil => exact hCont ap an hAcc.1 hAcc.2
  | cons w rest ih =>
    change (if Nat.beq p 0 || Nat.beq n 0 then cont ap an
      else q6m (p &&& w) fun p1 =>
        q6m (n &&& w) fun n1 =>
          q6m (p ^^^ p1) fun p0 =>
            q6m (n ^^^ n1) fun n0 =>
              match q6o false rest p1 n0 with
              | false =>
                match q6o false rest p0 n1 with
                | false => true
                | true =>
                  q6m (ap ||| bit) fun ap1 =>
                    if !Nat.beq (ap1 &&& an) 0 then true
                    else q6m (bit + bit) fun b2 =>
                      q2p rest b2 p1 n1 ap1 an (fun ap2 an2 =>
                        if !Nat.beq (ap2 &&& an2) 0 then true
                        else q2p rest b2 p0 n0 ap2 an2 cont)
              | true =>
                match q6o false rest p0 n1 with
                | false =>
                  q6m (an ||| bit) fun an1 =>
                    if !Nat.beq (ap &&& an1) 0 then true
                    else q6m (bit + bit) fun b2 =>
                      q2p rest b2 p1 n1 ap an1 (fun ap2 an2 =>
                        if !Nat.beq (ap2 &&& an2) 0 then true
                        else q2p rest b2 p0 n0 ap2 an2 cont)
                | true =>
                  q6m (bit + bit) fun b2 =>
                    q2p rest b2 p1 n1 ap an (fun ap2 an2 =>
                      if !Nat.beq (ap2 &&& an2) 0 then true
                      else q2p rest b2 p0 n0 ap2 an2 cont)) = false
    by_cases h0 : (Nat.beq p 0 || Nat.beq n 0) = true
    · simp only [h0, ite_true]; exact hCont ap an hAcc.1 hAcc.2
    · simp only [h0, Bool.false_eq_true, ite_false, q2y]
      have hidxLt : idx < all.length := by
        by_contra hge
        have : all.drop idx = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
        rw [this] at hDrop; cases hDrop
      have hwEq : all.getD idx 0 = w := by
        have hcons := List.drop_eq_getElem_cons hidxLt
        rw [hDrop] at hcons
        have := (List.cons.inj hcons).1
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt] using this.symm
      have hDrop' : all.drop (idx + 1) = rest := by
        have hcons := List.drop_eq_getElem_cons hidxLt
        rw [hDrop] at hcons
        exact (List.cons.inj hcons).2.symm
      have hBit2 : bit + bit = 1 <<< (idx + 1) := by
        rw [hBit, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.pow_succ]
        omega
      have bitTest (j : Nat) : bit.testBit j = true → j = idx := by
        intro h
        rw [hBit, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h
        exact (decide_eq_true_eq.mp h).symm
      have hAct1 : ∀ p' n', (p &&& w).testBit p' = true → (n &&& w).testBit n' = true →
          f p' n' ∈ rest ∧ mask.testBit p' = true ∧ mask.testBit n' = true ∧
          (qbb mask sign (f p' n')).testBit p' = true ∧
          (qbb mask sign (f p' n')).testBit n' = false := by
        intro p' n' hp' hn'
        rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
        obtain ⟨hmem, hmp, hmn, h1, h2⟩ := hAct p' n' hp'.1 hn'.1
        rcases List.mem_cons.mp hmem with heq | hrest
        · rw [heq] at h1 h2
          exact False.elim (sepNe hmp hmn h1 h2 (hp'.2.trans hn'.2.symm))
        · exact ⟨hrest, hmp, hmn, h1, h2⟩
      have hAct0 : ∀ p' n', (p ^^^ (p &&& w)).testBit p' = true → (n ^^^ (n &&& w)).testBit n' = true →
          f p' n' ∈ rest ∧ mask.testBit p' = true ∧ mask.testBit n' = true ∧
          (qbb mask sign (f p' n')).testBit p' = true ∧
          (qbb mask sign (f p' n')).testBit n' = false := by
        intro p' n' hp' hn'
        have hp0 := qa3 hp'
        have hn0 := qa3 hn'
        obtain ⟨hmem, hmp, hmn, h1, h2⟩ := hAct p' n' hp0.1 hn0.1
        rcases List.mem_cons.mp hmem with heq | hrest
        · rw [heq] at h1 h2
          exact False.elim (sepNe hmp hmn h1 h2 (hp0.2.trans hn0.2.symm))
        · exact ⟨hrest, hmp, hmn, h1, h2⟩
      have hSignF (hP : q6o false rest (p &&& w) (n ^^^ (n &&& w)) = false) :
          sign w = false := by
        obtain ⟨p', n', hp', hn', hall⟩ := qu hP
        rw [Nat.testBit_and, Bool.and_eq_true] at hp'
        have hn0 := qa3 hn'
        obtain ⟨hmem, hmp, hmn, h1, h2⟩ := hAct p' n' hp'.1 hn0.1
        have hfw : f p' n' = w := by
          rcases List.mem_cons.mp hmem with heq | hrest
          · exact heq
          · exact False.elim (sepNe hmp hmn h1 h2 (by simpa using hall _ hrest))
        rw [hfw] at h1
        cases hs : sign w with
        | false => rfl
        | true =>
          simp only [qbb, hs, ite_true, Nat.testBit_xor, hmp, hp'.2] at h1
          simp at h1
      have hSignT (hN : q6o false rest (p ^^^ (p &&& w)) (n &&& w) = false) :
          sign w = true := by
        obtain ⟨p', n', hp', hn', hall⟩ := qu hN
        have hp0 := qa3 hp'
        rw [Nat.testBit_and, Bool.and_eq_true] at hn'
        obtain ⟨hmem, hmp, hmn, h1, h2⟩ := hAct p' n' hp0.1 hn'.1
        have hfw : f p' n' = w := by
          rcases List.mem_cons.mp hmem with heq | hrest
          · exact heq
          · exact False.elim (sepNe hmp hmn h1 h2 (by simpa using hall _ hrest))
        rw [hfw] at h1
        cases hs : sign w with
        | true => rfl
        | false =>
          simp only [qbb, hs, Bool.false_eq_true, ite_false] at h1
          rw [hp0.2] at h1; simp at h1
      have runTail {ap1 an1 : Nat}
          (h1 : (∀ j, ap1.testBit j = true → sign (all.getD j 0) = false) ∧
                (∀ j, an1.testBit j = true → sign (all.getD j 0) = true)) :
          q2p rest (bit + bit) (p &&& w) (n &&& w) ap1 an1
            (fun ap2 an2 => if !Nat.beq (ap2 &&& an2) 0 then true
              else q2p rest (bit + bit) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) ap2 an2 cont) = false := by
        apply ih hDrop' hBit2 h1 hAct1
        intro ap2 an2 hap2 han2
        rw [noConflict hap2 han2]
        exact ih hDrop' hBit2 ⟨hap2, han2⟩ hAct0 hCont
      cases hP : q6o false rest (p &&& w) (n ^^^ (n &&& w)) <;>
        cases hN : q6o false rest (p ^^^ (p &&& w)) (n &&& w)
      · exact False.elim (Bool.noConfusion ((hSignF hP).symm.trans (hSignT hN)))
      · have hsw := hSignF hP
        have hAp1 : ∀ j, (ap ||| bit).testBit j = true → sign (all.getD j 0) = false := by
          intro j hj
          rw [Nat.testBit_or, Bool.or_eq_true] at hj
          rcases hj with hj | hj
          · exact hAcc.1 j hj
          · rw [bitTest j hj, hwEq]; exact hsw
        dsimp only
        rw [noConflict hAp1 hAcc.2]
        exact runTail ⟨hAp1, hAcc.2⟩
      · have hsw := hSignT hN
        have hAn1 : ∀ j, (an ||| bit).testBit j = true → sign (all.getD j 0) = true := by
          intro j hj
          rw [Nat.testBit_or, Bool.or_eq_true] at hj
          rcases hj with hj | hj
          · exact hAcc.2 j hj
          · rw [bitTest j hj, hwEq]; exact hsw
        dsimp only
        rw [noConflict hAcc.1 hAn1]
        exact runTail ⟨hAcc.1, hAn1⟩
      · exact runTail hAcc
def q1g (c : qw3)
    (fpMask fnMask : Nat) : List Nat → Nat → Nat → (List Nat → Bool) → Bool
  | [], _, _, k => k []
  | w :: rest, idx, ambig, k =>
    if fpMask.testBit idx then
      q6m (quc (qfz c w)) fun rw =>
        q1g c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if fnMask.testBit idx then
      q6m (quc (16777215 ^^^ qfz c w)) fun rw =>
        q1g c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if Nat.beq ambig 0 then false
    else
      q6m (qfz c w) fun cw =>
        q6m (quc cw) fun rwP =>
          q6m (quc (16777215 ^^^ cw)) fun rwN =>
            q1g c fpMask fnMask rest (idx + 1) (ambig - 1) (fun tl => k (rwP :: tl) && k (rwN :: tl))
theorem q7 {mask goal : Nat} {c : qw3}
    (ok : qs3 mask goal c)
    {all xs : List Nat} {idx fpMask fnMask ambig : Nat} {sign : Nat → Bool} {k : List Nat → Bool}
    (hDrop : all.drop idx = xs)
    (hMask : (∀ j, fpMask.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, fnMask.testBit j = true → sign (all.getD j 0) = true))
    (hok : q1g c fpMask fnMask xs idx ambig k = true) :
    k (xs.map (fun w => PackedRect.rectW (qfz c (qbb mask sign w)))) = true := by
  induction xs generalizing idx ambig k with
  | nil => exact hok
  | cons w rest ih =>
    have hidxLt : idx < all.length := by
      by_contra hge
      have : all.drop idx = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
      rw [this] at hDrop; cases hDrop
    have hwEq : all.getD idx 0 = w := by
      have hcons := List.drop_eq_getElem_cons hidxLt
      rw [hDrop] at hcons
      have := (List.cons.inj hcons).1
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt] using this.symm
    have hDrop' : all.drop (idx + 1) = rest := by
      have hcons := List.drop_eq_getElem_cons hidxLt
      rw [hDrop] at hcons
      exact (List.cons.inj hcons).2.symm
    unfold q1g at hok
    cases hfp : fpMask.testBit idx
    · cases hfn : fnMask.testBit idx
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false] at hok
        cases ambig with
        | zero => simp at hok
        | succ ambig =>
          have hnz : Nat.beq (ambig + 1) 0 = false := q72 (Nat.succ_ne_zero ambig)
          simp only [hnz, Bool.false_eq_true, ite_false, q2y, qdr] at hok
          have r := ih hDrop' hok
          rcases Bool.and_eq_true_iff.mp r with ⟨rP, rN⟩
          cases hs : sign w
          · simpa [qbb, hs] using rP
          · simpa [qbb, hs, q42 ok w] using rN
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false, ite_true, q2y, qdr] at hok
        have hs : sign w = true := by rw [← hwEq]; exact hMask.2 idx hfn
        simpa [qbb, hs, q42 ok w] using ih hDrop' hok
    · simp only [hfp, ite_true, q2y, qdr] at hok
      have hs : sign w = false := by rw [← hwEq]; exact hMask.1 idx hfp
      simpa [qbb, hs] using ih hDrop' hok
def qe (mask goal : Nat) (c : qw3) (ws : List Nat) : Bool :=
  q2p ws 1 goal (mask ^^^ goal) 0 0 (fun fp fn =>
    if !Nat.beq (fp &&& fn) 0 then true
    else q1g c fp fn ws 0 4 (fun rws => !qg3 rws))
theorem qm {mask goal fuel : Nat} {c : qw3} {ws : List Nat}
    (goalMask : quj mask goal) (ok : qs3 mask goal c) (tight : ws.length = fuel)
    {k : Nat} (nd : ws.Nodup) (hkLe : k ≤ fuel) (live : LiveWord mask goal k 1 ws.toFinset) :
    qe mask goal c ws = false := by
  have card := (q78 live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 1 ≤ k + 1 at card
  have hk : ws.toFinset.card + 1 = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  obtain ⟨sign, skw⟩ := q1e live hk
  have rectTrue := q6 ok nd skw
  obtain ⟨f, hf, _⟩ := skw
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => q2g goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  unfold qe
  apply qa (all := ws) (sign := sign) (f := f) (idx := 0) (by simp) (by rfl)
    ⟨fun j h => by simp at h, fun j h => by simp at h⟩
  · intro p' n' hp' hn'
    have pm := q2g goalMask hp'
    have nm := negInfo hn'
    have fspec := hf p' n' pm hp' nm.1 nm.2
    exact ⟨List.mem_toFinset.mp fspec.1, pm, nm.1, fspec.2.1, fspec.2.2⟩
  · intro fp fn hfp hfn
    have hz : fp &&& fn = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases h1 : fp.testBit j
      · rfl
      · cases h2 : fn.testBit j
        · rfl
        · exact False.elim (Bool.noConfusion ((hfp j h1).symm.trans (hfn j h2)))
    simp only [hz, Nat.beq_refl, Bool.not_true, Bool.false_eq_true, ite_false]
    apply Bool.eq_false_iff.mpr
    intro hbad
    have contra := q7 ok (all := ws) (idx := 0) (by simp) ⟨hfp, hfn⟩ hbad
    simp [q5w, rectTrue] at contra
def qoo : Nat → List Nat → List Nat
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: qoo k xs
theorem q1c {ws : List Nat} {k : Nat} (nd : ws.Nodup) (hk : k < ws.length) :
    qoo k ws = ws.erase (ws.getD k 0) := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w ws ih =>
    obtain ⟨hnotin, nd'⟩ := List.nodup_cons.mp nd
    cases k with
    | zero => simp [qoo, List.erase_cons_head]
    | succ k =>
      have hk' : k < ws.length := by simpa using hk
      have hmem : ws.getD k 0 ∈ ws := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
        exact List.getElem_mem hk'
      have hne : w ≠ ws.getD k 0 := fun h => hnotin (h ▸ hmem)
      have hne_beq : (w == ws.getD k 0) = false := beq_eq_false_iff_ne.mpr hne
      simp only [qoo, List.getD_cons_succ, List.erase_cons, hne_beq, Bool.false_eq_true, ite_false]
      rw [ih nd' hk']
theorem q1j {ws : List Nat} {a b : Nat} (hab : a < b) :
    (qoo b ws).getD a 0 = ws.getD a 0 := by
  induction ws generalizing a b with
  | nil => simp [qoo]
  | cons w ws ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases a with
      | zero => rfl
      | succ a =>
        simp only [qoo, List.getD_cons_succ]
        exact ih (by omega)
theorem q2o {ws : List Nat} {k : Nat} (hk : k < ws.length) :
    (qoo k ws).length + 1 = ws.length := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w ws ih =>
    cases k with
    | zero => simp [qoo]
    | succ k =>
      simp only [qoo, List.length_cons]
      have := ih (by simpa using hk)
      omega
theorem q4h {ws : List Nat} {k : Nat} (nd : ws.Nodup) (hk : k < ws.length) :
    (qoo k ws).Nodup := by
  rw [q1c nd hk]
  exact nd.erase _
def q9f (ws : List Nat) (a b : Nat) (kl kr : Bool) : List Nat :=
  if kl then
    if kr then ws else qoo b ws
  else
    if kr then qoo a ws else qoo a (qoo b ws)
theorem q2e {ws : List Nat} {a b op keep : Nat} (nd : ws.Nodup)
    (ha : a < ws.length) (hb : b < ws.length)
    (hlegal : (a = b ∧ op = 2) ∨ (a < b ∧ op < 2)) :
    q9f ws a b (keep.testBit 0) (op == 2 || keep.testBit 1) =
      qpx ws op keep (ws.getD a 0) (ws.getD b 0) := by
  unfold q9f qpx
  rcases hlegal with ⟨rfl, rfl⟩ | ⟨hab, hop⟩
  · simp only [beq_self_eq_true, Bool.true_or, ite_true, qjn]
    cases keep.testBit 0
    · exact q1c nd ha
    · rfl
  · have hop2 : (op == 2) = false := q72 (by omega)
    simp only [hop2, Bool.false_or]
    cases keep.testBit 0 <;> cases keep.testBit 1
    · simp only [Bool.false_eq_true, ite_false, qjn]
      have hlen : a < (qoo b ws).length := by
        have := q2o hb; omega
      have hndB := q4h nd hb
      rw [q1c hndB hlen, q1j hab, q1c nd hb]
      exact List.erase_comm (ws.getD b 0) (ws.getD a 0)
    · simp only [Bool.false_eq_true, ite_false, ite_true, qjn]
      exact q1c nd ha
    · simp only [Bool.false_eq_true, ite_false, ite_true, qjn]
      exact q1c nd hb
    · simp only [ite_true, qjn]
theorem qs {cm : Nat} {ws : List Nat} {k : Nat} (hk : k < ws.length) :
    qef cm (qoo k ws) + (if qkm cm (ws.getD k 0) then 1 else 0) = qef cm ws := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w ws ih =>
    cases k with
    | zero =>
      change qef cm ws + (if qkm cm w then 1 else 0) =
        if qkm cm w then qef cm ws + 1 else qef cm ws
      cases qkm cm w <;> simp
    | succ k =>
      have hk' : k < ws.length := by simpa using hk
      have := ih hk'
      change (if qkm cm w then qef cm (qoo k ws) + 1 else qef cm (qoo k ws)) +
        (if qkm cm (ws.getD k 0) then 1 else 0) =
        if qkm cm w then qef cm ws + 1 else qef cm ws
      cases qkm cm w <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
def qcm (mask : Nat) (stock needed : List Nat) (word : Nat) : List Nat :=
  q6m (word &&& mask) fun v =>
    if Nat.beq v 0 || Nat.beq v mask || qur v stock || qur v needed then needed
    else v :: needed
def q2x (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      q6m (out &&& mask) fun v =>
        next (if qur v seen then qcm mask stock (qcm mask stock seen a) b else seen))
    history start
def qlv (mask : Nat) (bank : List Nat) (v : Nat) : Bool :=
  Nat.beq v 0 || Nat.beq v mask || qur v bank
theorem qcb (mask : Nat) (bank : List Nat) (v : Nat) :
    qlv mask bank v = qcf mask bank v := by
  simp [qlv, qcf, qev, q4e]
def qa5 (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => List Nat → (List Nat → Bool) → Bool)
    (fun _ cont => cont [])
    (fun (w, a, b) _ next bank cont =>
      q6m (w &&& mask) fun v =>
        if qur v needed && !qlv mask bank v then
          q6m (a &&& mask) fun am =>
            q6m (b &&& mask) fun bm =>
              if qlv mask bank am &&
                 (Nat.beq v (mask ^^^ am) ||
                  (qlv mask bank bm && (Nat.beq v (am &&& bm) || Nat.beq v (am ||| bm)))) then
                next (v :: bank) (fun rl => cont (v :: rl))
              else next bank cont
        else next bank cont)
    recipes) bank k
theorem q40 (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) (k : List Nat → Bool) :
    qa5 mask needed recipes bank k =
      k (q3n mask needed recipes bank) := by
  induction recipes generalizing bank k with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨w, a, b⟩ := r
    change q6m (w &&& mask) (fun v =>
      if qur v needed && !qlv mask bank v then
        q6m (a &&& mask) fun am =>
          q6m (b &&& mask) fun bm =>
            if qlv mask bank am &&
               (Nat.beq v (mask ^^^ am) ||
                (qlv mask bank bm && (Nat.beq v (am &&& bm) || Nat.beq v (am ||| bm)))) then
              qa5 mask needed rs (v :: bank) (fun rl => k (v :: rl))
            else qa5 mask needed rs bank k
      else qa5 mask needed rs bank k) = _
    simp only [q2y, qev, qcb, ih]
    change (if needed.contains (w &&& mask) && !qcf mask bank (w &&& mask) then
      if qcz mask bank (w &&& mask) (a &&& mask) (b &&& mask) then _
      else _ else _) = _
    unfold q3n
    dsimp only
    cases h1 : (needed.contains (w &&& mask) && !qcf mask bank (w &&& mask))
    · simp [h1]
    · cases h2 : qcz mask bank (w &&& mask) (a &&& mask) (b &&& mask) <;> simp [h1, h2]
def q6h (cm : Nat) (cstock : List Nat) :
    Nat → Nat → Nat → List (Nat × Nat) → List Nat →
    (Nat → Nat → List (Nat × Nat) → Bool) → Bool
  | _, fc, fmask, ns, [], cont => cont fc fmask ns
  | j, fc, fmask, ns, w :: rest, cont =>
    q6m (w &&& cm) fun v =>
      if Nat.beq v 0 || Nat.beq v cm then
        q6m (fc + 1) fun fc' =>
          q6m (fmask ||| (1 <<< j)) fun fm' =>
            q6h cm cstock (j + 1) fc' fm' ns rest cont
      else if qur v cstock then
        q6h cm cstock (j + 1) fc fmask ns rest cont
      else
        q6h cm cstock (j + 1) fc fmask ((j, v) :: ns) rest cont
def q73 (ws : List Nat) (cuts : List qw4)
    (k : List qvy → Bool) : Bool :=
  (List.rec (motive := fun _ => (List qvy → Bool) → Bool)
    (fun c => c [])
    (fun bound _ next c =>
      let (cm, cstock, lower, _goal) := bound
      q6h cm cstock 0 0 0 [] ws fun fc fmask ns =>
        next fun tl => c ((cm, cstock, lower, fc, fmask, ns) :: tl))
    cuts) k
def q8q (mask target : Nat) (ws : List Nat)
    (pc : qvy) : Prop :=
  let (cm, cstock, lower, pfc, pfmask, pns) := pc
  qvt cm cstock (target &&& cm) lower ∧
  mask &&& cm = cm ∧
  (target &&& cm) ≠ 0 ∧ (target &&& cm) ≠ cm ∧
  pfc = qef cm ws ∧
  (∀ j, j < ws.length → pfmask.testBit j = qkm cm (ws.getD j 0)) ∧
  (∀ j, j < ws.length → qcf cm cstock (ws.getD j 0 &&& cm) = false →
    (j, ws.getD j 0 &&& cm) ∈ pns)
theorem q1f {cm : Nat} {cstock all rest : List Nat}
    {j fc fmask : Nat} {ns : List (Nat × Nat)}
    {cont : Nat → Nat → List (Nat × Nat) → Bool}
    (hDrop : all.drop j = rest)
    (hFc : fc + qef cm rest = qef cm all)
    (hFmLt : ∀ i, i < j → fmask.testBit i = qkm cm (all.getD i 0))
    (hFmGe : ∀ i, j ≤ i → fmask.testBit i = false)
    (hNs : ∀ i, i < j → qcf cm cstock (all.getD i 0 &&& cm) = false →
      (i, all.getD i 0 &&& cm) ∈ ns)
    (hRun : q6h cm cstock j fc fmask ns rest cont = true) :
    ∃ fc' fmask' ns',
      fc' = qef cm all ∧
      (∀ i, i < all.length → fmask'.testBit i = qkm cm (all.getD i 0)) ∧
      (∀ i, i < all.length → qcf cm cstock (all.getD i 0 &&& cm) = false →
        (i, all.getD i 0 &&& cm) ∈ ns') ∧
      cont fc' fmask' ns' = true := by
  induction rest generalizing j fc fmask ns with
  | nil =>
    have hjGe : all.length ≤ j := List.drop_eq_nil_iff.mp hDrop
    exact ⟨fc, fmask, ns, by simpa [qef] using hFc,
      fun i hi => hFmLt i (by omega), fun i hi => hNs i (by omega), hRun⟩
  | cons w tail ih =>
    have hjLt : j < all.length := by
      by_contra hge
      have : all.drop j = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
      rw [this] at hDrop; cases hDrop
    have hwEq : all.getD j 0 = w := by
      have hcons := List.drop_eq_getElem_cons hjLt
      rw [hDrop] at hcons
      have := (List.cons.inj hcons).1
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt] using this.symm
    have hDrop' : all.drop (j + 1) = tail := by
      have hcons := List.drop_eq_getElem_cons hjLt
      rw [hDrop] at hcons
      exact (List.cons.inj hcons).2.symm
    unfold q6h at hRun
    rw [q2y] at hRun
    have hFlEq : (Nat.beq (w &&& cm) 0 || Nat.beq (w &&& cm) cm) = qkm cm w := by
      simp [qkm, q4e]
    cases hfl : (Nat.beq (w &&& cm) 0 || Nat.beq (w &&& cm) cm)
    · have hmf : qkm cm w = false := hFlEq.symm.trans hfl
      have hFc' : fc + qef cm tail = qef cm all := by
        change fc + (if qkm cm w then qef cm tail + 1 else qef cm tail) = qef cm all at hFc
        simpa [hmf] using hFc
      have hFmLt' : ∀ i, i < j + 1 → fmask.testBit i = qkm cm (all.getD i 0) := by
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · exact hFmLt i hlt
        · subst heq; rw [hwEq, hmf]; exact hFmGe i (Nat.le_refl _)
      have hFmGe' : ∀ i, j + 1 ≤ i → fmask.testBit i = false := fun i hi => hFmGe i (by omega)
      simp only [hfl, Bool.false_eq_true, ite_false] at hRun
      cases hmem : qur (w &&& cm) cstock
      · simp only [hmem, Bool.false_eq_true, ite_false] at hRun
        apply ih hDrop' hFc' hFmLt' hFmGe' _ hRun
        intro i hi hav
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact List.mem_cons_of_mem _ (hNs i hlt hav)
        · rw [hwEq]; exact List.mem_cons_self
      · simp only [hmem, ite_true] at hRun
        apply ih hDrop' hFc' hFmLt' hFmGe' _ hRun
        intro i hi hav
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · exact hNs i hlt hav
        · subst heq
          rw [hwEq] at hav
          have hmem' : cstock.contains (w &&& cm) = true := by rw [← qev]; exact hmem
          simp only [qcf, hmem', Bool.or_true] at hav
          cases hav
    · have hmf : qkm cm w = true := hFlEq.symm.trans hfl
      have hFc' : (fc + 1) + qef cm tail = qef cm all := by
        change fc + (if qkm cm w then qef cm tail + 1 else qef cm tail) = qef cm all at hFc
        simp only [hmf, ite_true] at hFc
        omega
      have hFmLt' : ∀ i, i < j + 1 → (fmask ||| (1 <<< j)).testBit i = qkm cm (all.getD i 0) := by
        intro i hi
        rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · have hne : j ≠ i := by omega
          simp [hne, hFmLt i hlt]
        · subst heq; rw [hwEq, hmf]; simp
      have hFmGe' : ∀ i, j + 1 ≤ i → (fmask ||| (1 <<< j)).testBit i = false := by
        intro i hi
        rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        have hne : j ≠ i := by omega
        simp [hne, hFmGe i (by omega)]
      simp only [hfl, ite_true, q2y] at hRun
      apply ih hDrop' hFc' hFmLt' hFmGe' _ hRun
      intro i hi hav
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
      · exact hNs i hlt hav
      · subst heq
        rw [hwEq] at hav
        have hv : ((w &&& cm) == 0 || (w &&& cm) == cm) = true := by simpa [qkm] using hmf
        simp only [qcf, hv, Bool.true_or] at hav
        contradiction
theorem q16 {mask target : Nat} {ws : List Nat}
    {cuts : List qw4}
    {k : List qvy → Bool}
    (hKnown : qvw cuts)
    (hValid : ∀ b ∈ cuts, mask &&& b.1 = b.1 ∧ target &&& b.1 = b.2.2.2 ∧
      b.2.2.2 ≠ 0 ∧ b.2.2.2 ≠ b.1)
    (hRun : q73 ws cuts k = true) :
    ∃ pcs, (∀ pc ∈ pcs, q8q mask target ws pc) ∧ k pcs = true := by
  induction cuts generalizing k with
  | nil => exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), hRun⟩
  | cons b bs ih =>
    obtain ⟨cm, cstock, lower, goal⟩ := b
    change q6h cm cstock 0 0 0 [] ws (fun fc fmask ns =>
      q73 ws bs (fun tl => k ((cm, cstock, lower, fc, fmask, ns) :: tl))) = true at hRun
    obtain ⟨fc', fmask', ns', hfc, hfm, hns, htail⟩ :=
      q1f (all := ws) (by simp) (by simp) (fun _ h => by omega) (fun _ _ => by simp)
        (fun _ h => by omega) hRun
    obtain ⟨pcs, hpcs, hk⟩ := ih (fun x hx => hKnown x (List.mem_cons_of_mem _ hx))
      (fun x hx => hValid x (List.mem_cons_of_mem _ hx)) htail
    have hbK := hKnown _ List.mem_cons_self
    have hbV := hValid _ List.mem_cons_self
    obtain ⟨hsm, hge, hnz, hnf⟩ := hbV
    refine ⟨(cm, cstock, lower, fc', fmask', ns') :: pcs, ?_, hk⟩
    intro pc hpc
    rcases List.mem_cons.mp hpc with rfl | hmem
    · refine ⟨by simpa [hge] using hbK, hsm, ?_, ?_, hfc, hfm, hns⟩
      · simpa [hge] using hnz
      · simpa [hge] using hnf
    · exact hpcs pc hmem
def qg (a b : Nat) (kl kr : Bool) (ns : List (Nat × Nat)) (init : List Nat)
    (initLen maxLen : Nat) (k : List Nat → Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => List Nat → Nat → (List Nat → Nat → Bool) → Bool)
    (fun acc len c => c acc len)
    (fun p _ next acc len c =>
      if (!kl && Nat.beq p.1 a) || (!kr && Nat.beq p.1 b) then next acc len c
      else if qur p.2 acc then next acc len c
      else
        q6m (len + 1) fun len' =>
          if Nat.ble maxLen len' then false
          else next (p.2 :: acc) len' c)
    ns) init initLen k
theorem q4 {a b : Nat} {kl kr : Bool} {ns : List (Nat × Nat)}
    {init : List Nat} {initLen maxLen : Nat} {k : List Nat → Nat → Bool}
    (hRun : qg a b kl kr ns init initLen maxLen k = true) :
    ∃ start len,
      (∀ v ∈ init, v ∈ start) ∧
      (∀ p ∈ ns, (kl = true ∨ p.1 ≠ a) → (kr = true ∨ p.1 ≠ b) → p.2 ∈ start) ∧
      k start len = true := by
  induction ns generalizing init initLen with
  | nil => exact ⟨init, initLen, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h), hRun⟩
  | cons p ps ih =>
    change (if (!kl && Nat.beq p.1 a) || (!kr && Nat.beq p.1 b) then
        qg a b kl kr ps init initLen maxLen k
      else if qur p.2 init then
        qg a b kl kr ps init initLen maxLen k
      else
        q6m (initLen + 1) fun len' =>
          if Nat.ble maxLen len' then false
          else qg a b kl kr ps (p.2 :: init) len' maxLen k) = true at hRun
    by_cases hskip : ((!kl && Nat.beq p.1 a) || (!kr && Nat.beq p.1 b)) = true
    · simp only [hskip, ite_true] at hRun
      obtain ⟨st, ln, hinit, hps, hk⟩ := ih hRun
      refine ⟨st, ln, hinit, ?_, hk⟩
      intro q hq hka hkb
      rcases List.mem_cons.mp hq with rfl | htl
      · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hskip
        rcases hskip with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hka with h | h <;> simp_all
        · rcases hkb with h | h <;> simp_all
      · exact hps q htl hka hkb
    · simp only [hskip, Bool.false_eq_true, ite_false] at hRun
      cases hmem : qur p.2 init
      · simp only [hmem, Bool.false_eq_true, ite_false, q2y] at hRun
        cases hcap : Nat.ble maxLen (initLen + 1)
        · simp only [hcap, Bool.false_eq_true, ite_false] at hRun
          obtain ⟨st, ln, hinit, hps, hk⟩ := ih hRun
          refine ⟨st, ln, fun v hv => hinit v (List.mem_cons_of_mem _ hv), ?_, hk⟩
          intro q hq hka hkb
          rcases List.mem_cons.mp hq with rfl | htl
          · exact hinit q.2 List.mem_cons_self
          · exact hps q htl hka hkb
        · simp [hcap] at hRun
      · simp only [hmem, ite_true] at hRun
        obtain ⟨st, ln, hinit, hps, hk⟩ := ih hRun
        refine ⟨st, ln, hinit, ?_, hk⟩
        intro q hq hka hkb
        rcases List.mem_cons.mp hq with rfl | htl
        · exact hinit q.2 (qca.mp hmem)
        · exact hps q htl hka hkb
def qk (cfuel a b : Nat) (kl kr : Bool) (out x y : Nat)
    (chist revHist : List (Nat × Nat × Nat))
    (pc : qvy) : Bool :=
  let (cm, cstock, lower, pfc, pfmask, pns) := pc
  q6m (out &&& cm) fun ov =>
    let outFlat := Nat.beq ov 0 || Nat.beq ov cm
    let dropA := if !kl && pfmask.testBit a then 1 else 0
    let dropB := if !kr && pfmask.testBit b then 1 else 0
    let childFc := pfc + (if outFlat then 1 else 0) - dropA - dropB
    q6m (cfuel - childFc) fun remaining =>
      if Nat.blt remaining lower then
        q6m (lower - remaining) fun maxStart =>
          let outInStock := outFlat || qur ov cstock
          let initStart := if outInStock then [] else [ov]
          let initLen := if outInStock then 0 else 1
          if Nat.ble maxStart initLen then false
          else
            qg a b kl kr pns initStart initLen maxStart fun start _ =>
              match start with
              | [] => true
              | _ =>
                q4l (q2x cm cstock chist start) fun needed =>
                  if Nat.blt (needed.length + remaining) lower then
                    qa5 cm needed (revHist ++ [(out, x, y)]) cstock fun replay =>
                      Nat.blt (replay.length + remaining) lower &&
                        start.all (fun v => qur v replay)
                  else false
      else false
theorem q0 {mask target cfuel a b : Nat} {kl kr : Bool}
    {out x y : Nat} {ws : List Nat} {history : List (Nat × Nat × Nat)}
    {pc : qvy}
    (hNd : ws.Nodup) (ha : a < ws.length) (hb : b < ws.length)
    (hDistinct : (a = b ∧ kr = true) ∨ a < b)
    (hValid : q8q mask target ws pc)
    (hViable : qcv mask target (cfuel, out :: q9f ws a b kl kr, (out, x, y) :: history)) :
    qk cfuel a b kl kr out x y ((out, x, y) :: history) history.reverse pc = false := by
  obtain ⟨cm, cstock, lower, pfc, pfmask, pns⟩ := pc
  obtain ⟨hKnown, hSub, hNz, hNf, hPfc, hPfmask, hPns⟩ := hValid
  let rest := q9f ws a b kl kr
  let cws := out :: rest
  let chist := (out, x, y) :: history
  obtain ⟨cNd, k, t, hkFuel, hLive⟩ := hViable
  change k ≤ cfuel at hkFuel
  change LiveWord mask target k t cws.toFinset at hLive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold qk at hc
  simp only [q2y] at hc
  have hChildFc : pfc + (if (Nat.beq (out &&& cm) 0 || Nat.beq (out &&& cm) cm) then 1 else 0) -
      (if !kl && pfmask.testBit a then 1 else 0) - (if !kr && pfmask.testBit b then 1 else 0) =
      qef cm cws := by
    have hFlOut : (Nat.beq (out &&& cm) 0 || Nat.beq (out &&& cm) cm) = qkm cm out := by
      simp [qkm, q4e]
    have hCwsFc : qef cm cws = qef cm rest + (if qkm cm out then 1 else 0) := by
      change (if qkm cm out then qef cm rest + 1 else qef cm rest) = _
      cases qkm cm out <;> simp
    rw [hFlOut, hCwsFc, hPfc, hPfmask a ha, hPfmask b hb]
    have hRestFc : qef cm rest + (if !kl && qkm cm (ws.getD a 0) then 1 else 0) +
        (if !kr && qkm cm (ws.getD b 0) then 1 else 0) = qef cm ws := by
      unfold rest q9f
      rcases hDistinct with ⟨rfl, rfl⟩ | hab
      · cases kl
        · simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true,
            Bool.true_and, Bool.false_and, Nat.add_zero]
          exact qs ha
        · simp
      · cases kl <;> cases kr
        · simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
          have ha' : a < (qoo b ws).length := by have := q2o hb; omega
          have h1 := qs (cm := cm) ha'
          rw [q1j hab] at h1
          have h2 := qs (cm := cm) hb
          omega
        · simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true,
            Bool.true_and, Bool.false_and, Nat.add_zero]
          exact qs ha
        · simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true,
            Bool.true_and, Bool.false_and, Nat.add_zero]
          exact qs hb
        · simp
    omega
  rw [hChildFc] at hc
  split at hc <;> try contradiction
  rename_i hRemLt
  have hRemLt' : cfuel - qef cm cws < lower := Nat.blt_eq.mp hRemLt
  by_cases hCapOut : Nat.ble (lower - (cfuel - qef cm cws))
      (if (Nat.beq (out &&& cm) 0 || Nat.beq (out &&& cm) cm || qur (out &&& cm) cstock) = true then 0 else 1) = true
  · simp only [hCapOut, ite_true] at hc
    cases hc
  simp only [hCapOut, ite_false] at hc
  obtain ⟨start, _, hInitSub, hNsSub, hStartOK⟩ := q4 hc
  have hPn : ¬qby cm target := fun h => h.elim hNz hNf
  obtain ⟨n, hn, hBuild⟩ := q8k hLive cm hSub hPn
  rw [← q4u cm cNd] at hn
  change n + qef cm cws ≤ k at hn
  have hMemOrStart : ∀ w ∈ cws, q55 cm cstock (w &&& cm) ∨ (w &&& cm) ∈ start := by
    intro w hw
    rcases List.mem_cons.mp hw with heq | hwRest
    · subst heq
      have hOutEq : (Nat.beq (w &&& cm) 0 || Nat.beq (w &&& cm) cm || qur (w &&& cm) cstock) =
          qcf cm cstock (w &&& cm) := by
        simp [qcf, qev, q4e, Bool.or_assoc]
      cases hav : qcf cm cstock (w &&& cm)
      · right
        apply hInitSub
        have hfalse : (Nat.beq (w &&& cm) 0 || Nat.beq (w &&& cm) cm || qur (w &&& cm) cstock) = false :=
          hOutEq.trans hav
        simp [hfalse]
      · exact Or.inl (q2a.mp hav)
    · have hRestEq : rest = qjn kr (ws.getD b 0) (qjn kl (ws.getD a 0) ws) := by
        unfold rest q9f
        rcases hDistinct with ⟨rfl, rfl⟩ | hab
        · cases kl <;> simp [qjn, q1c hNd ha]
        · cases kl <;> cases kr
          · simp only [Bool.false_eq_true, ite_false, qjn]
            have ha' : a < (qoo b ws).length := by have := q2o hb; omega
            rw [q1c (q4h hNd hb) ha', q1j hab, q1c hNd hb]
            exact List.erase_comm (ws.getD b 0) (ws.getD a 0)
          · simp [qjn, q1c hNd ha]
          · simp [qjn, q1c hNd hb]
          · simp [qjn]
      rw [hRestEq] at hwRest
      have hRight := qa4 (q64 hNd kl (ws.getD a 0)) hwRest
      have hLeft := qa4 hNd hRight.1
      obtain ⟨j, hjLt, hjEq⟩ := List.mem_iff_getElem.mp hLeft.1
      have hAt : ws.getD j 0 = w := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt] using hjEq
      have hKa : kl = true ∨ j ≠ a := hLeft.2.imp id (fun hne heq => hne (heq ▸ hAt).symm)
      have hKb : kr = true ∨ j ≠ b := hRight.2.imp id (fun hne heq => hne (heq ▸ hAt).symm)
      cases hav : qcf cm cstock (w &&& cm)
      · right
        have hInNs := hPns j hjLt (by rwa [hAt])
        have hInSt := hNsSub (j, ws.getD j 0 &&& cm) hInNs hKa hKb
        rw [← hAt]; exact hInSt
      · exact Or.inl (q2a.mp hav)
  cases start with
  | nil =>
    have hSupply : ∀ w ∈ q2u cm cws.toFinset, q55 cm cstock w := by
      intro w hw
      simp only [q2u, q6i, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at hw
      rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (hMemOrStart v hv).resolve_right (List.not_mem_nil)
    obtain ⟨ys, hy, hBuilt, hAvail⟩ := q30 hBuild hSupply
    have hEnough := hKnown ys hBuilt hAvail
    omega
  | cons s0 ss =>
    simp only [q29] at hStartOK
    split at hStartOK <;> try contradiction
    rw [q40] at hStartOK
    simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, qca] at hStartOK
    obtain ⟨hRlenLt, hStartRep⟩ := hStartOK
    let needed := q2x cm cstock chist (s0 :: ss)
    let r := q3n cm needed (history.reverse ++ [(out, x, y)]) cstock
    have hSupply : ∀ w ∈ q2u cm cws.toFinset, q55 cm (r ++ cstock) w := by
      intro w hw
      simp only [q2u, q6i, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at hw
      rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases hMemOrStart v hv with hav | hst
        · exact q1k (fun u hu => Or.inr (Or.inr (List.mem_append_right _ hu))) hav
        · exact Or.inr (Or.inr (List.mem_append_left _ (hStartRep _ hst)))
    obtain ⟨ys, hy, hBuilt, hAvail⟩ := q30 hBuild hSupply
    have hRBuilt : qb8 cm cstock r :=
      qc cm needed (history.reverse ++ [(out, x, y)]) cstock
    have hBoth := q6r hRBuilt hBuilt
    have hHit : q55 cm ((r ++ ys) ++ cstock) (target &&& cm) :=
      q1k (fun v hv => Or.inr (Or.inr (by
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) hAvail
    have hEnough := hKnown (r ++ ys) hBoth hHit
    simp only [List.length_append] at hEnough
    dsimp only [r, needed, chist] at hEnough
    omega
def qd5 {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: tl, n + 1 => qd5 tl n
theorem q2c {α : Type} {xs : List α} {n : Nat} {a : α}
    (h : qd5 xs n = some a) : a ∈ xs := by
  induction xs generalizing n with
  | nil => cases h
  | cons x tl ih =>
    cases n with
    | zero => cases h; exact List.mem_cons_self
    | succ n => exact List.mem_cons_of_mem _ (ih h)
def q22 (cuts : Array qw4)
    (entryBits emask : Nat) : Nat → Nat → List qw4
  | 0, _ => []
  | k + 1, r =>
    let code := r &&& emask
    if Nat.beq code 0 then []
    else match cuts[code - 1]? with
         | none => q22 cuts entryBits emask k (r >>> entryBits)
         | some b => b :: q22 cuts entryBits emask k (r >>> entryBits)
def q3k (cuts : Array qw4)
    (packed nodeW entryBits maxK i : Nat) : List qw4 :=
  q22 cuts entryBits (qjf entryBits) maxK (qvg packed nodeW i)
theorem qf {cuts : Array qw4}
    {entryBits emask maxK r : Nat} {b : qw4}
    (hb : b ∈ q22 cuts entryBits emask maxK r) :
    b ∈ cuts.toList := by
  induction maxK generalizing r with
  | zero => cases hb
  | succ k ih =>
    unfold q22 at hb
    dsimp only at hb
    split at hb
    · cases hb
    · split at hb
      · exact ih hb
      next b' hget =>
        rcases List.mem_cons.mp hb with rfl | htl
        · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget)
        · exact ih htl
theorem qr {cuts : Array qw4}
    {packed nodeW entryBits maxK i : Nat} {b : qw4}
    (hb : b ∈ q3k cuts packed nodeW entryBits maxK i) :
    b ∈ cuts.toList :=
  qf hb
def q2r (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& qjf 36) ||| (tail <<< 36)) ws
def q2q (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 36)) n
theorem q53 {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 36) :
    (q2r ws).testBit (36 * i + row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& qjf 36) ||| (q2r ws <<< 36)).testBit (36 * i + row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, qjf, Nat.testBit_two_pow_sub_one, ge_iff_le,
        decide_eq_true width, Bool.and_true, decide_eq_false (Nat.not_le.mpr width), Bool.false_and,
        Bool.or_false]
      rfl
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 36 ≤ 36 * i.succ + row := by omega
      have offset : 36 * i.succ + row - 36 = 36 * i + row := by omega
      have past : ¬ 36 * i.succ + row < 36 := by omega
      simp only [qjf, Nat.testBit_two_pow_sub_one, ge_iff_le, decide_eq_false past,
        Bool.and_false, Bool.false_or, decide_eq_true crossed, Bool.true_and, offset, ih hi]
      rfl
theorem q4r {length i : Nat} (inside : i < length) :
    (q2q length).testBit (36 * i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (q2q length <<< 36)).testBit (36 * i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 36 ≤ 36 * i.succ := by omega
      have offset : 36 * i.succ - 36 = 36 * i := by omega
      simp [crossed, offset, ih hi]
def q7u (mask goal : Nat) (sample : Nat × Nat) : Bool :=
  qgc 0 sample.2 fun idx =>
    let code := qvg sample.1 18 idx
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 36 && Nat.blt n 36
def qn (sampleTable sampleSize packed marks erased out : Nat)
    (directed : Bool) (idx : Nat) : Bool :=
  Nat.blt idx sampleSize &&
  q6m (qvg sampleTable 18 idx) fun code =>
    q6m (code &&& 511) fun p =>
      q6m (code >>> 9) fun n =>
        let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
        gateOK &&
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          Nat.beq (contrast &&& (marks ^^^ erased)) 0
theorem q1 {mask goal out : Nat} {sample : Nat × Nat} {ws : List Nat}
    {directed : Bool} {a b idx : Nat} {left right : Bool}
    (nd : ws.Nodup) (hSamp : q7u mask goal sample = true)
    (checked : qn sample.1 sample.2 (q2r ws) (q2q ws.length)
      ((if left then 0 else 1 <<< (36 * a)) ||| (if right then 0 else 1 <<< (36 * b)))
      out directed idx = true) :
    q5j mask goal directed
      (out :: qjn right (ws.getD b 0) (qjn left (ws.getD a 0) ws))
      [qvg sample.1 18 idx] = true := by
  unfold qn at checked
  simp only [q2y, Bool.and_eq_true, Nat.blt_eq] at checked
  obtain ⟨hIdxLt, output, closure⟩ := checked
  have hAt := q6c hSamp (i := idx) (Nat.zero_le _) (by simpa using hIdxLt)
  simp only [Bool.and_eq_true, Nat.blt_eq] at hAt
  obtain ⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩ := hAt
  apply List.any_eq_true.mpr
  refine ⟨qvg sample.1 18 idx, List.mem_cons_self, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp, hn⟩, neg⟩, List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := qa4 (q64 nd left (ws.getD a 0)) later
  have leftMem := qa4 nd rightMem.1
  obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  let erased := (if left then 0 else 1 <<< (36 * a)) ||| (if right then 0 else 1 <<< (36 * b))
  have omitted : erased.testBit (36 * i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (36 * j)).testBit (36 * i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 36 * j ≠ 36 * i by omega]
    simp [erased, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let code := qvg sample.1 18 idx
  let p := code &&& 511
  let n := code >>> 9
  let marks := q2q ws.length
  let signal := q2r ws
  have mark : marks.testBit (36 * i) = true := q4r inside
  have test {j : Nat} (within : j < 36) :
      ((signal >>> j) &&& marks).testBit (36 * i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, q53 inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (36 * i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ erased)).testBit (36 * i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px, nx, pt, nt, Nat.testBit_and, Nat.testBit_xor, mark, omitted, p, n, code] at h ⊢
theorem q2v {mask goal a b op keep out idx : Nat} {sample : Nat × Nat}
    {state child : qw9} {directed : Bool}
    (masked : quj mask goal) (hSamp : q7u mask goal sample = true)
    (viable : qcv mask goal child) (parent : state.2.1.Nodup)
    (eval : q2s mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child)
    (hDir : directed = true → child.2.1.length = child.1 + 1) :
    qn sample.1 sample.2 (q2r state.2.1) (q2q state.2.1.length)
      ((if keep.testBit 0 then 0 else 1 <<< (36 * a)) |||
       (if op == 2 || keep.testBit 1 then 0 else 1 <<< (36 * b)))
      out directed idx = false := by
  obtain ⟨fuel, ws, history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := q1 parent hSamp closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := qpx ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel - 1, qbn out bank, (out, x, y) :: history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h, h'] at eval
  have eq : (fuel - 1, qbn out bank, (out, x, y) :: history) = child := by simpa [h, h'] using eval
  subst child
  obtain ⟨nd, k, t, cap, live⟩ := viable
  have same : (out :: bank).toFinset = (qbn out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, q4q]
  have openBank := q6l (pairs := [qvg sample.1 18 idx]) (directed := directed) masked
    (show LiveWord mask goal k t (out :: bank).toFinset by rwa [same])
    (fun hd => by
      have hlen := hDir hd
      have hcard := (q78 live).2
      rw [List.toFinset_card_of_nodup nd] at hcard
      change k ≤ fuel - 1 at cap
      change (qbn out bank).length + t ≤ k + 1 at hcard
      change (qbn out bank).length = fuel - 1 + 1 at hlen
      omega)
  exact Bool.noConfusion (closed.symm.trans openBank)
def qo (mask goal : Nat) (chart : Option qw3)
    (cut : Bool) (state : qw9) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 ||
    (!qur goal ws &&
      (Nat.beq fuel 0 ||
        cut ||
        (if Nat.beq ws.length (fuel + 1) then
           chart.any (fun c => !qv9 (ws.map (fun w => quc (qfz c w)))) ||
           !q6o true ws goal (mask ^^^ goal)
         else
           (if Nat.beq ws.length fuel then
              !q6o true ws goal (mask ^^^ goal) &&
              chart.any (fun c => qe mask goal c ws)
            else false) ||
           !q6o false ws goal (mask ^^^ goal))))
theorem q5 {mask goal : Nat} {chart : Option qw3}
    {cut : Bool} {state : qw9}
    (masked : quj mask goal) (chartOK : ∀ c, chart = some c → qs3 mask goal c)
    (viable : qcv mask goal state) (noCut : cut = false) :
    qo mask goal chart cut state = false := by
  obtain ⟨fuel, ws, history⟩ := state
  have ⟨nd, k, t, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (q78 live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  unfold qo
  dsimp only
  simp only [fit, decide_false, noCut, Bool.false_or]
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_, eq, _⟩ := live
    have hm : qur goal ws = true := qca.mpr (List.mem_toFinset.mp (by rw [eq]; simp))
    simp [hm]
  · have hz' : Nat.beq fuel 0 = false := q72 hz
    simp only [hz', Bool.false_or]
    have hinner :
        (if Nat.beq ws.length (fuel + 1) then
           chart.any (fun c => !qv9 (ws.map (fun w => quc (qfz c w)))) ||
           !q6o true ws goal (mask ^^^ goal)
         else
           (if Nat.beq ws.length fuel then
              !q6o true ws goal (mask ^^^ goal) &&
              chart.any (fun c => qe mask goal c ws)
            else false) ||
           !q6o false ws goal (mask ^^^ goal)) = false := by
      cases htight : Nat.beq ws.length (fuel + 1)
      · simp only [Bool.false_eq_true, ite_false]
        have sep := q1d (directed := false) masked live (fun h => by cases h)
        simp only [sep, Bool.not_true, Bool.or_false]
        cases hEq : Nat.beq ws.length fuel
        · rfl
        · simp only [ite_true]
          have hwf : ws.length = fuel := Nat.beq_eq.mp hEq
          cases hdir : q6o true ws goal (mask ^^^ goal)
          · simp only [Bool.not_false, Bool.true_and]
            have ht1 : t = 1 := by
              by_cases ht0 : t = 0
              · have hd := q1d (directed := true) masked live (fun _ => ht0)
                rw [hd] at hdir; cases hdir
              · omega
            subst ht1
            cases hc : chart with
            | none => rfl
            | some c =>
              simp only [Option.any_some]
              exact qm masked (chartOK c hc) hwf nd cap live
          · simp
      · simp only [ite_true]
        have hwf : ws.length = fuel + 1 := Nat.beq_eq.mp htight
        have ht0 : t = 0 := by omega
        have hk : k = fuel := by omega
        have dir := q1d (directed := true) masked live (fun _ => ht0)
        simp only [dir, Bool.not_true, Bool.or_false]
        cases hc : chart with
        | none => rfl
        | some c =>
          simp only [Option.any_some, Bool.not_eq_false']
          have htightChart := qcj (chartOK c hc) hwf ⟨nd, k, t, cap, live⟩
          simpa [qdg, qdr, PackedRect.rectOK1, List.map_map, Function.comp_def] using htightChart
    rw [hinner]
    simp
def qx (index data indexWidth sizeBits tokenBits destBits autoBits : Nat)
    (parent : Nat) : List (Nat × Nat × Nat) :=
  let entry := qvg index indexWidth parent
  let size := entry &&& qjf sizeBits
  if Nat.beq size 0 then []
  else
    let offset := entry >>> sizeBits
    let width := tokenBits + destBits + autoBits
    let tokMask := qjf tokenBits
    let dstMask := qjf destBits
    let slice := (data >>> (width * offset)) &&& qjf (width * size)
    (Nat.rec (motive := fun _ => Nat → List (Nat × Nat × Nat)) (fun _ => [])
      (fun _ next s =>
        q6m (s &&& tokMask) fun tok =>
          q6m ((s >>> tokenBits) &&& dstMask) fun dst =>
            q6m ((s >>> (tokenBits + destBits)) &&& qjf autoBits) fun auto =>
              (tok, dst, auto) :: next (s >>> width))
      size) slice
def q15 (tok : Nat) (bucket : List (Nat × Nat × Nat)) : Option (Nat × Nat) :=
  List.rec none (fun e _ next => if Nat.beq e.1 tok then some (e.2.1, e.2.2) else next) bucket
def q5g (count : Nat) (states : Nat → Option qw9)
    (moves : Array qwa)
    (bucket : List (Nat × Nat × Nat)) (token : Nat)
    (cfuel : Nat) (sortedWs : List Nat) : Bool :=
  match q15 token bucket with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        Nat.beq saved.1 cfuel &&
          if Nat.beq auto 0 then saved.2.1 == sortedWs
          else match moves[auto - 1]? with
               | none => false
               | some m => saved.2.1 == q5q m sortedWs
theorem q1i {mask goal : Nat} {width count : Nat}
    {states : Nat → Option qw9}
    {moves : Array qwa}
    {bucket : List (Nat × Nat × Nat)} {token cfuel : Nat} {sortedWs : List Nat}
    (bounds : quj (qjf width) mask)
    (valid : qab mask goal width moves)
    (masked : ∀ w ∈ sortedWs, quj mask w)
    (ok : q5g count states moves bucket token cfuel sortedWs = true)
    {k t : Nat} (live : LiveWord mask goal k t sortedWs.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = cfuel ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold q5g at ok
  split at ok
  · contradiction
  next destination auto _ =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, Nat.beq_eq] at finish
      obtain ⟨hf, last⟩ := finish
      refine ⟨destination, saved, hd, eq, hf, ?_⟩
      split at last
      · have same : saved.2.1 = sortedWs := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select, auto, agree⟩ := valid _ _ hm
          have same : saved.2.1 = q5q m sortedWs := beq_iff_eq.mp last
          rw [same, qax (fun w hw => agree w (masked w hw))]
          exact q1z auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
def q8v (b : List (Nat × Nat × Nat)) (k : List (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat × Nat) → Bool) → Bool) (fun c => c [])
    (fun e _ next c => q6m e.1 fun a => q6m e.2.1 fun b => q6m e.2.2 fun d =>
      next fun tl => c ((a, b, d) :: tl)) b) k
theorem q3b (b : List (Nat × Nat × Nat)) (k : List (Nat × Nat × Nat) → Bool) :
    q8v b k = k b := by
  induction b generalizing k with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a, b, d⟩ := e
    change q6m a (fun a => q6m b (fun b => q6m d (fun d =>
      q8v es (fun tl => k ((a, b, d) :: tl))))) = _
    simp only [q2y, ih]
def q2i (acc : List (Nat × Nat × Nat)) :
    List (Nat × Nat × Nat) → (List (Nat × Nat × Nat) → Bool) → Bool
  | [], c => c acc
  | x :: xs, c => q2i (x :: acc) xs c
theorem q17 (acc h : List (Nat × Nat × Nat)) (k : List (Nat × Nat × Nat) → Bool) :
    q2i acc h k = k (h.reverse ++ acc) := by
  induction h generalizing acc with
  | nil => simp [q2i]
  | cons x xs ih =>
    unfold q2i
    rw [ih, List.reverse_cons, List.append_assoc]
    rfl
def q5v (h : List (Nat × Nat × Nat)) (k : List (Nat × Nat × Nat) → Bool) : Bool :=
  q2i [] h k
theorem q2f (h : List (Nat × Nat × Nat)) (k : List (Nat × Nat × Nat) → Bool) :
    q5v h k = k h.reverse := by
  unfold q5v
  rw [q17, List.append_nil]
def q6q (full : Nat) :
    List Nat → List (Nat × Nat) → (List (Nat × (Nat × Nat) × Nat × Nat) → Bool) → Bool
  | [], _, c => c []
  | w :: wr, t :: tr, c =>
    q6m (q11 false full t) fun cn =>
      q6m (q11 true full t) fun ct =>
        q6q full wr tr fun tl => c ((w, t, cn, ct) :: tl)
  | w :: wr, [], c => q6q full wr [] fun tl => c ((w, (0, 0), 0, 0) :: tl)
theorem q19 {full : Nat} {ws : List Nat} {tags : List (Nat × Nat)}
    {k : List (Nat × (Nat × Nat) × Nat × Nat) → Bool}
    (hRun : q6q full ws tags k = true) :
    ∃ entries, entries.map Prod.fst = ws ∧ k entries = true := by
  induction ws generalizing tags k with
  | nil => exact ⟨[], rfl, hRun⟩
  | cons w wr ih =>
    cases tags with
    | nil =>
      unfold q6q at hRun
      obtain ⟨tl, htl, hk⟩ := ih hRun
      exact ⟨(w, (0, 0), 0, 0) :: tl, by simp [htl], hk⟩
    | cons t tr =>
      unfold q6q at hRun
      simp only [q2y] at hRun
      obtain ⟨tl, htl, hk⟩ := ih hRun
      exact ⟨(w, t, q11 false full t, q11 true full t) :: tl, by simp [htl], hk⟩
abbrev qrg :=
  Nat → Nat → Nat → Nat → Nat → Nat → (Nat × Nat) → (Nat × Nat) →
  Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat
def qi0 (doGate : qrg)
    (a omitA x : Nat) (xs : Nat × Nat) (cxN cxT binRet : Nat) :
    Nat → Nat → List (Nat × (Nat × Nat) × Nat × Nat) → Nat → Option Nat
  | _, _, [], s => some s
  | b, omitB, (y, ys, cyN, cyT) :: rest, s =>
    match doGate a b omitA omitB x y xs ys cxN cxT cyN cyT 0 binRet s with
    | none => none
    | some s1 =>
      match doGate a b omitA omitB x y xs ys cxN cxT cyN cyT 1 binRet s1 with
      | none => none
      | some s2 =>
        q6m (omitB <<< 36) fun omitB' =>
          qi0 doGate a omitA x xs cxN cxT binRet (b + 1) omitB' rest s2
def qkf (doGate : qrg) (unRet binRet : Nat) :
    Nat → Nat → List (Nat × (Nat × Nat) × Nat × Nat) → Nat → Option Nat
  | _, _, [], s => some s
  | a, omitA, (x, xs, cxN, cxT) :: rest, s =>
    match (if Nat.beq unRet 0 then some s else doGate a a omitA omitA x x xs xs cxN cxT cxN cxT 2 unRet s) with
    | none => none
    | some s1 =>
      q6m (omitA <<< 36) fun omitA' =>
        match qi0 doGate a omitA x xs cxN cxT binRet (a + 1) omitA' rest s1 with
        | none => none
        | some s2 => qkf doGate unRet binRet (a + 1) omitA' rest s2
theorem q9d {doGate : qrg}
    {a omitA x : Nat} {xs : Nat × Nat} {cxN cxT binRet startB startOmitB s0 sEnd : Nat}
    {entries : List (Nat × (Nat × Nat) × Nat × Nat)} {off : Nat}
    (hOmit : startOmitB = 1 <<< (36 * startB))
    (hLoop : qi0 doGate a omitA x xs cxN cxT binRet startB startOmitB entries s0 = some sEnd)
    (hOff : off < entries.length) :
    ∃ ys cyN cyT sA sB sC,
      let y := (entries.map Prod.fst).getD off 0
      doGate a (startB + off) omitA (1 <<< (36 * (startB + off))) x y xs ys cxN cxT cyN cyT 0 binRet sA = some sB ∧
      doGate a (startB + off) omitA (1 <<< (36 * (startB + off))) x y xs ys cxN cxT cyN cyT 1 binRet sB = some sC := by
  induction entries generalizing startB startOmitB s0 off with
  | nil => simp at hOff
  | cons e rest ih =>
    obtain ⟨y, ys, cyN, cyT⟩ := e
    unfold qi0 at hLoop
    split at hLoop
    · cases hLoop
    · rename_i s1 h0
      split at hLoop
      · cases hLoop
      · rename_i s2 h1
        simp only [q2y] at hLoop
        cases off with
        | zero =>
          refine ⟨ys, cyN, cyT, s0, s1, s2, ?_, ?_⟩
          · simpa [hOmit] using h0
          · simpa [hOmit] using h1
        | succ off =>
          have hOmit' : startOmitB <<< 36 = 1 <<< (36 * (startB + 1)) := by
            rw [hOmit, ← Nat.shiftLeft_add, show 36 * startB + 36 = 36 * (startB + 1) by omega]
          obtain ⟨ys', cyN', cyT', sA, sB, sC, hg0, hg1⟩ := ih hOmit' hLoop (by simpa using hOff)
          refine ⟨ys', cyN', cyT', sA, sB, sC, ?_, ?_⟩
          · simpa [show startB + 1 + off = startB + (off + 1) by omega] using hg0
          · simpa [show startB + 1 + off = startB + (off + 1) by omega] using hg1
theorem q7r {doGate : qrg}
    {unRet binRet startA startOmitA s0 sEnd : Nat}
    {entries : List (Nat × (Nat × Nat) × Nat × Nat)}
    (hOmit : startOmitA = 1 <<< (36 * startA))
    (hLoop : qkf doGate unRet binRet startA startOmitA entries s0 = some sEnd) :
    (∀ a, a < entries.length → unRet ≠ 0 →
      ∃ xs cxN cxT sA sB,
        let x := (entries.map Prod.fst).getD a 0
        doGate (startA + a) (startA + a) (1 <<< (36 * (startA + a))) (1 <<< (36 * (startA + a)))
          x x xs xs cxN cxT cxN cxT 2 unRet sA = some sB) ∧
    (∀ a b, a < b → b < entries.length →
      ∃ xs ys cxN cxT cyN cyT sA sB sC,
        let x := (entries.map Prod.fst).getD a 0
        let y := (entries.map Prod.fst).getD b 0
        doGate (startA + a) (startA + b) (1 <<< (36 * (startA + a))) (1 <<< (36 * (startA + b)))
          x y xs ys cxN cxT cyN cyT 0 binRet sA = some sB ∧
        doGate (startA + a) (startA + b) (1 <<< (36 * (startA + a))) (1 <<< (36 * (startA + b)))
          x y xs ys cxN cxT cyN cyT 1 binRet sB = some sC) := by
  induction entries generalizing startA startOmitA s0 with
  | nil => constructor <;> (intro a; simp)
  | cons e rest ih =>
    obtain ⟨x, xs, cxN, cxT⟩ := e
    unfold qkf at hLoop
    split at hLoop
    · cases hLoop
    · rename_i s1 hu
      simp only [q2y] at hLoop
      have hOmit' : startOmitA <<< 36 = 1 <<< (36 * (startA + 1)) := by
        rw [hOmit, ← Nat.shiftLeft_add, show 36 * startA + 36 = 36 * (startA + 1) by omega]
      split at hLoop
      · cases hLoop
      · rename_i s2 hbLoop
        obtain ⟨ihU, ihB⟩ := ih hOmit' hLoop
        constructor
        · intro a ha hun
          cases a with
          | zero =>
            have hnz : Nat.beq unRet 0 = false := q72 hun
            refine ⟨xs, cxN, cxT, s0, s1, ?_⟩
            simpa [hOmit, hnz] using hu
          | succ a =>
            obtain ⟨xs', cxN', cxT', sA, sB, h⟩ := ihU a (by simpa using ha) hun
            exact ⟨xs', cxN', cxT', sA, sB, by simpa [show startA + 1 + a = startA + (a + 1) by omega] using h⟩
        · intro a b hab hb
          cases a with
          | zero =>
            cases b with
            | zero => omega
            | succ b =>
              obtain ⟨ys, cyN, cyT, sA, sB, sC, h0, h1⟩ := q9d hOmit' hbLoop (off := b) (by simpa using hb)
              refine ⟨xs, ys, cxN, cxT, cyN, cyT, sA, sB, sC, ?_, ?_⟩
              · simpa [hOmit, show startA + 1 + b = startA + (b + 1) by omega] using h0
              · simpa [hOmit, show startA + 1 + b = startA + (b + 1) by omega] using h1
          | succ a =>
            cases b with
            | zero => omega
            | succ b =>
              obtain ⟨xs', ys', cxN', cxT', cyN', cyT', sA, sB, sC, h0, h1⟩ := ihB a b (by omega) (by simpa using hb)
              refine ⟨xs', ys', cxN', cxT', cyN', cyT', sA, sB, sC, ?_, ?_⟩
              · simpa [show startA + 1 + a = startA + (a + 1) by omega,
                       show startA + 1 + b = startA + (b + 1) by omega] using h0
              · simpa [show startA + 1 + a = startA + (a + 1) by omega,
                       show startA + 1 + b = startA + (b + 1) by omega] using h1
def q1r (mask goal : Nat) (chart : Option qw3)
    (sample : Nat × Nat) (packed marks full : Nat)
    (ws : List Nat) (history revHist : List (Nat × Nat × Nat))
    (pc0 pc1 : Option qvy) (restCuts : List qvy)
    (extBits extMask : Nat)
    (bucket : List (Nat × Nat × Nat)) (hasLinks : Bool)
    (refFn : List (Nat × Nat × Nat) → Nat → Nat → List Nat → Bool)
    (cfuel a b op x y out : Nat) (directed : Bool)
    (keep : Nat) (kl kr : Bool) (erased restMask s : Nat) : Option Nat :=
  q6m (restMask ^^^ full) fun missing =>
    if !Nat.beq missing 0 &&
       qn sample.1 sample.2 packed marks erased out directed (qcs missing) then
      some s
    else
      let rest := q9f ws a b kl kr
      if hasLinks && refFn bucket (qf9 a b op keep) cfuel (qbn out rest) then
        some s
      else
        match pc0 with
        | none =>
          if qo mask goal chart false (cfuel, out :: rest, (out, x, y) :: history)
          then some s else none
        | some c0 =>
          if Nat.beq (s &&& 1) 0 then
            if qk cfuel a b kl kr out x y ((out, x, y) :: history) revHist c0
            then q6m (s >>> 1) some else none
          else if Nat.beq (s &&& 2) 0 then
            match pc1 with
            | none => none
            | some c1 =>
              if qk cfuel a b kl kr out x y ((out, x, y) :: history) revHist c1
              then q6m (s >>> 2) some else none
          else
            q6m (s >>> 2) fun s2 =>
              let h := s2 &&& extMask
              let ok :=
                if Nat.beq h 0 then
                  qo mask goal chart false (cfuel, out :: rest, (out, x, y) :: history)
                else
                  match qd5 restCuts (h - 1) with
                  | none => false
                  | some pc => qk cfuel a b kl kr out x y ((out, x, y) :: history) revHist pc
              if ok then q6m (s2 >>> extBits) some else none
def q5f (mask goal : Nat) (chart : Option qw3)
    (sample : Nat × Nat) (packed marks full : Nat)
    (ws : List Nat) (history revHist : List (Nat × Nat × Nat))
    (pc0 pc1 : Option qvy) (restCuts : List qvy)
    (extBits extMask : Nat)
    (bucket : List (Nat × Nat × Nat)) (hasLinks : Bool)
    (refFn : List (Nat × Nat × Nat) → Nat → Nat → List Nat → Bool)
    (cfuel nc1 nc2 nc3 tc1 tc2 tc3 : Nat)
    (dM1 d0 dP1 : Bool)
    (a b omitA omitB x y : Nat) (xs ys : Nat × Nat) (cxN cxT cyN cyT op retains s : Nat) : Option Nat :=
  q6m (q9o mask op x y) fun out =>
    if Nat.beq out 0 || Nat.beq out mask || qur out ws then some s
    else
      q6m (q9o full op xs.1 ys.1) fun up =>
        q6m (q9o full op xs.2 ys.2) fun down =>
          q6m (nc3 ||| q11 false full (up, down)) fun brN =>
            q6m (tc3 ||| q11 true full (up, down)) fun brT =>
              let chk := q1r mask goal chart sample packed marks full ws history revHist
                pc0 pc1 restCuts extBits extMask bucket hasLinks refFn cfuel a b op x y out
              if Nat.beq op 2 then
                let r0 := if d0 then brT ||| tc2 ||| (tc1 ^^^ (tc1 &&& cxT)) else brN ||| nc2 ||| (nc1 ^^^ (nc1 &&& cxN))
                match chk d0 0 false true omitA r0 s with
                | none => none
                | some s1 =>
                  if Nat.blt 1 retains then
                    let r1 := if dP1 then brT ||| tc2 ||| tc1 else brN ||| nc2 ||| nc1
                    chk dP1 1 true true 0 r1 s1
                  else some s1
              else
                let r0 := if dM1 then brT ||| (tc2 ^^^ (tc2 &&& cxT &&& cyT)) ||| (tc1 ^^^ (tc1 &&& (cxT ||| cyT)))
                          else brN ||| (nc2 ^^^ (nc2 &&& cxN &&& cyN)) ||| (nc1 ^^^ (nc1 &&& (cxN ||| cyN)))
                match chk dM1 0 false false (omitA ||| omitB) r0 s with
                | none => none
                | some s1 =>
                  if Nat.blt 1 retains then
                    let r1 := if d0 then brT ||| tc2 ||| (tc1 ^^^ (tc1 &&& cyT)) else brN ||| nc2 ||| (nc1 ^^^ (nc1 &&& cyN))
                    match chk d0 1 true false omitB r1 s1 with
                    | none => none
                    | some s2 =>
                      if Nat.blt 2 retains then
                        let r2 := if d0 then brT ||| tc2 ||| (tc1 ^^^ (tc1 &&& cxT)) else brN ||| nc2 ||| (nc1 ^^^ (nc1 &&& cxN))
                        match chk d0 2 false true omitA r2 s2 with
                        | none => none
                        | some s3 =>
                          if Nat.blt 3 retains then
                            let r3 := if dP1 then brT ||| tc2 ||| tc1 else brN ||| nc2 ||| nc1
                            chk dP1 3 true true 0 r3 s3
                          else some s3
                      else some s2
                  else some s1
def q3t (pcs : List qvy)
    (k : Option qvy → Option qvy → List qvy → Bool) : Bool :=
  match pcs with
  | [] => k none none []
  | [c0] => k (some c0) none []
  | c0 :: c1 :: rc => k (some c0) (some c1) rc
theorem qv {mask target : Nat} {ws : List Nat} {pcs : List qvy}
    {k : Option qvy → Option qvy → List qvy → Bool}
    (hValid : ∀ pc ∈ pcs, q8q mask target ws pc)
    (hRun : q3t pcs k = true) :
    ∃ pc0 pc1 rc,
      (∀ c, pc0 = some c → q8q mask target ws c) ∧
      (∀ c, pc1 = some c → q8q mask target ws c) ∧
      (∀ c ∈ rc, q8q mask target ws c) ∧
      k pc0 pc1 rc = true := by
  cases pcs with
  | nil =>
    exact ⟨none, none, [], (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), hRun⟩
  | cons c0 tl =>
    cases tl with
    | nil =>
      exact ⟨some c0, none, [],
        (fun _ h => by cases h; exact hValid c0 List.mem_cons_self),
        (fun _ h => by cases h), (fun _ h => by cases h), hRun⟩
    | cons c1 rc =>
      exact ⟨some c0, some c1, rc,
        (fun _ h => by cases h; exact hValid c0 List.mem_cons_self),
        (fun _ h => by cases h; exact hValid c1 (List.mem_cons_of_mem _ List.mem_cons_self)),
        (fun _ hc => hValid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))), hRun⟩
def q9 (mask goal : Nat) (chart : Option qw3)
    (cuts : List qw4) (extBits extMask stream : Nat)
    (bucket : List (Nat × Nat × Nat))
    (refFn : List (Nat × Nat × Nat) → Nat → Nat → List Nat → Bool)
    (state : qw9) (sample : (Nat × Nat))
    (tags : List (Nat × Nat)) : Bool :=
  let (fuel, ws, history) := state
  let n := ws.length
  Nat.ble n 64 && !qur goal ws &&
  q6m (q2r ws) fun packed =>
    q6m (q2q n) fun marks =>
      q4f tags fun tags =>
        q6m (qjf sample.2) fun full =>
          q3s false full tags fun normal =>
            q3s true full tags fun tight =>
              q6m (fuel - 1) fun cfuel =>
                q6q full ws tags fun entries =>
                  q8v bucket fun bucket =>
                    q5v history fun revHist =>
                      q73 ws cuts fun preCuts =>
                        q3t preCuts fun pc0 pc1 restCuts =>
                          let dM1 := Nat.beq (n - 1) fuel
                          let d0 := Nat.beq n fuel
                          let dP1 := Nat.beq (n + 1) fuel
                          let doGate := q5f mask goal chart sample packed marks full
                            ws history revHist pc0 pc1 restCuts extBits extMask
                            bucket (!bucket.isEmpty) refFn
                            cfuel normal.1 normal.2.1 normal.2.2 tight.1 tight.2.1 tight.2.2 dM1 d0 dP1
                          let unRet := if n > fuel then 0 else if d0 then 1 else 2
                          let binRet := if n > fuel then 1 else if d0 then 3 else 4
                          (qkf doGate unRet binRet 0 1 entries stream).isSome
def q1a (mask goal : Nat) (chart : Option qw3)
    (nodeCuts : Nat → List qw4) (extBits extMask : Nat) (streams : Array Nat)
    (count : Nat) (states : Nat → Option qw9)
    (moves : Array qwa)
    (buckets : Nat → List (Nat × Nat × Nat))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => q4l ws fun forced =>
      qas mask forced &&
      q9 mask goal chart (nodeCuts i) extBits extMask (streams.getD i 0)
        (buckets (i + 1)) (q5g count states moves)
        (fuel, forced, history) sample (tags i)
theorem q2 {ws : List Nat} {a b op keep out : Nat}
    (nd : ws.Nodup) (ha : a < ws.length) (hb : b < ws.length)
    (hLegal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ op < 2 ∧ keep < 4))
    (hOut : out ∉ ws) :
    (qbn out (qpx ws op keep (ws.getD a 0) (ws.getD b 0))).length =
      q6f ws.length op keep := by
  have hlenIns : (qbn out (qpx ws op keep (ws.getD a 0) (ws.getD b 0))).length =
      (qpx ws op keep (ws.getD a 0) (ws.getD b 0)).length + 1 := by
    have hnd : (qpx ws op keep (ws.getD a 0) (ws.getD b 0)).Nodup :=
      q64 (q64 nd _ _) _ _
    have hnot : out ∉ qpx ws op keep (ws.getD a 0) (ws.getD b 0) := fun hm =>
      hOut (qa4 nd (qa4 (q64 nd _ _) hm).1).1
    have hcard := List.toFinset_card_of_nodup (q24 hnd hnot)
    rw [q4b, Finset.card_insert_of_notMem (by simpa [List.mem_toFinset] using hnot),
        List.toFinset_card_of_nodup hnd] at hcard
    exact hcard.symm
  rw [hlenIns]
  have hKeptEq := q2e (keep := keep) nd ha hb
    (hLegal.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩))
  rw [← hKeptEq]
  unfold q9f q6f
  have tbSmall : (0 : Nat).testBit 0 = false ∧ (0 : Nat).testBit 1 = false ∧
      (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧
      (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧
      (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
  rcases hLegal with ⟨rfl, rfl, hk⟩ | ⟨hab, hop, hk⟩
  · rcases (show keep = 0 ∨ keep = 1 by omega) with rfl | rfl
    · simp only [tbSmall, beq_self_eq_true, Bool.true_or, Bool.false_eq_true, ite_true, ite_false, q2o ha]
      omega
    · simp only [tbSmall, beq_self_eq_true, Bool.true_or, ite_true]
      omega
  · have hop2 : (op == 2) = false := q72 (by omega)
    rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl
    · have hbl := q2o hb
      have ha' : a < (qoo b ws).length := by omega
      simp only [tbSmall, hop2, Bool.false_or, Bool.false_eq_true, ite_false, q2o ha']
      omega
    · simp only [tbSmall, hop2, Bool.false_or, Bool.false_eq_true, ite_true, ite_false, q2o hb]
      omega
    · simp only [tbSmall, hop2, Bool.false_or, Bool.false_eq_true, ite_true, ite_false, q2o ha]
      omega
    · simp only [tbSmall, hop2, Bool.false_or, ite_true]
      omega
theorem q8 {mask goal : Nat} {chart : Option qw3}
    {sample : Nat × Nat} {full : Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    {pc0 pc1 : Option qvy} {restCuts : List qvy}
    {extBits extMask : Nat}
    {bucket : List (Nat × Nat × Nat)}
    {refFn : List (Nat × Nat × Nat) → Nat → Nat → List Nat → Bool}
    {fuel a b op keep : Nat} {directed : Bool} {child : qw9}
    {erased restMask s s' : Nat}
    (nd : ws.Nodup) (ha : a < ws.length) (hb : b < ws.length)
    (hLegal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ op < 2 ∧ keep < 4))
    (hFuelPos : 0 < fuel)
    (hDir : directed = true → q6f ws.length op keep = fuel)
    (masked : quj mask goal) (chartOK : ∀ c, chart = some c → qs3 mask goal c)
    (hSamp : q7u mask goal sample = true)
    (hPc0 : ∀ c, pc0 = some c → q8q mask goal ws c)
    (hPc1 : ∀ c, pc1 = some c → q8q mask goal ws c)
    (hRestCuts : ∀ c ∈ restCuts, q8q mask goal ws c)
    (viable : qcv mask goal child)
    (direct : q2s mask (fuel, ws, history) a b op keep
      (ws.getD a 0) (ws.getD b 0) (q9o mask op (ws.getD a 0) (ws.getD b 0)) = some child)
    (hNotStale : (q9o mask op (ws.getD a 0) (ws.getD b 0) == 0 ||
      q9o mask op (ws.getD a 0) (ws.getD b 0) == mask ||
      ws.contains (q9o mask op (ws.getD a 0) (ws.getD b 0))) = false)
    (hChildForm : child = (fuel - 1,
      qbn (q9o mask op (ws.getD a 0) (ws.getD b 0)) (qpx ws op keep (ws.getD a 0) (ws.getD b 0)),
      (q9o mask op (ws.getD a 0) (ws.getD b 0), ws.getD a 0, ws.getD b 0) :: history))
    (hChk : q1r mask goal chart sample (q2r ws) (q2q ws.length) full
      ws history history.reverse pc0 pc1 restCuts extBits extMask bucket (!bucket.isEmpty) refFn
      (fuel - 1) a b op
      (ws.getD a 0) (ws.getD b 0) (q9o mask op (ws.getD a 0) (ws.getD b 0))
      directed keep (keep.testBit 0) (op == 2 || keep.testBit 1) erased restMask s = some s')
    (hErased : erased = (if keep.testBit 0 then 0 else 1 <<< (36 * a)) |||
      (if op == 2 || keep.testBit 1 then 0 else 1 <<< (36 * b))) :
    refFn bucket (qf9 a b op keep) child.1 child.2.1 = true := by
  let x := ws.getD a 0
  let y := ws.getD b 0
  let out := q9o mask op x y
  let rest := q9f ws a b (keep.testBit 0) (op == 2 || keep.testBit 1)
  have hLegalShort : (a = b ∧ op = 2) ∨ (a < b ∧ op < 2) :=
    hLegal.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
  have hKeptEq : rest = qpx ws op keep x y :=
    q2e (keep := keep) nd ha hb hLegalShort
  have hDistinct : (a = b ∧ (op == 2 || keep.testBit 1) = true) ∨ a < b := by
    rcases hLegalShort with ⟨rfl, rfl⟩ | ⟨hab, _⟩
    · exact Or.inl ⟨rfl, by simp⟩
    · exact Or.inr hab
  have hOutNotInWs : out ∉ ws := by
    intro hmem
    have hc : ws.contains out = true := List.contains_iff_mem.mpr hmem
    change (out == 0 || out == mask || ws.contains out) = false at hNotStale
    rw [hc] at hNotStale
    simp at hNotStale
  have hUnsortedViable : qcv mask goal (fuel - 1, out :: rest, (out, x, y) :: history) := by
    rw [hChildForm] at viable
    obtain ⟨cnd, ck, ct, ccap, clive⟩ := viable
    have hSameSet : (out :: rest).toFinset = (qbn out (qpx ws op keep x y)).toFinset := by
      rw [hKeptEq]; ext w; simp only [List.mem_toFinset, List.mem_cons, q4q]
    have hRestNd : rest.Nodup := by
      rw [hKeptEq]; exact q64 (q64 nd _ _) _ _
    have hOutNotRest : out ∉ rest := by
      intro hmem
      rw [hKeptEq] at hmem
      exact hOutNotInWs (qa4 nd (qa4 (q64 nd _ _) hmem).1).1
    exact ⟨List.nodup_cons.mpr ⟨hOutNotRest, hRestNd⟩, ck, ct, ccap, by rwa [hSameSet]⟩
  unfold q1r at hChk
  simp only [q2y] at hChk
  rw [hErased] at hChk
  have hEarly : qn sample.1 sample.2 (q2r ws) (q2q ws.length)
      ((if keep.testBit 0 then 0 else 1 <<< (36 * a)) |||
       (if op == 2 || keep.testBit 1 then 0 else 1 <<< (36 * b)))
      out directed (qcs (restMask ^^^ full)) = false := by
    apply q2v (sample := sample) (idx := qcs (restMask ^^^ full))
      masked hSamp viable nd direct
    intro hd
    rw [hChildForm]
    change (qbn out (qpx ws op keep x y)).length = fuel - 1 + 1
    rw [q2 nd ha hb hLegal hOutNotInWs, hDir hd]
    omega
  have hLocOff : qo mask goal chart false
      (fuel - 1, out :: rest, (out, x, y) :: history) = false :=
    q5 masked chartOK hUnsortedViable rfl
  dsimp only [out, x, y, rest] at hEarly hLocOff
  rw [hEarly, Bool.and_false] at hChk
  simp only [Bool.false_eq_true, ite_false] at hChk
  cases href : (!bucket.isEmpty && refFn bucket (qf9 a b op keep) (fuel - 1)
      (qbn (q9o mask op (ws.getD a 0) (ws.getD b 0))
        (q9f ws a b (keep.testBit 0) (op == 2 || keep.testBit 1))))
  · rw [href] at hChk
    simp only [Bool.false_eq_true, ite_false] at hChk
    cases pc0 with
    | none =>
      rw [hLocOff] at hChk
      cases hChk
    | some c0 =>
      dsimp only at hChk
      split at hChk
      · have h0 := q0 nd ha hb hDistinct (hPc0 c0 rfl) hUnsortedViable
        dsimp only [out, x, y] at h0
        rw [h0] at hChk
        cases hChk
      · split at hChk
        · cases pc1 with
          | none => cases hChk
          | some c1 =>
            have h1 := q0 nd ha hb hDistinct (hPc1 c1 rfl) hUnsortedViable
            dsimp only [out, x, y] at h1
            dsimp only at hChk
            rw [h1] at hChk
            cases hChk
        · split at hChk
          · rw [hLocOff] at hChk
            cases hChk
          · cases hget : qd5 restCuts (((s >>> 2) &&& extMask) - 1) with
            | none => simp [hget] at hChk
            | some pc =>
              have hpc := q0 nd ha hb hDistinct (hRestCuts pc (q2c hget)) hUnsortedViable
              dsimp only [out, x, y] at hpc
              simp only [hget, hpc] at hChk
              cases hChk
  · have hr := (Bool.and_eq_true _ _).mp href
    have hr2 := hr.2
    rw [hChildForm]
    dsimp only [out, x, y, rest] at hKeptEq
    change refFn bucket (qf9 a b op keep) (fuel - 1)
      (qbn (q9o mask op (ws.getD a 0) (ws.getD b 0))
        (qpx ws op keep (ws.getD a 0) (ws.getD b 0))) = true
    rwa [hKeptEq] at hr2
theorem qd {mask goal : Nat} {chart : Option qw3}
    {sample : Nat × Nat} {full : Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    {pc0 pc1 : Option qvy} {restCuts : List qvy}
    {extBits extMask : Nat}
    {bucket : List (Nat × Nat × Nat)}
    {refFn : List (Nat × Nat × Nat) → Nat → Nat → List Nat → Bool}
    {fuel nc1 nc2 nc3 tc1 tc2 tc3 a b op keep retains s sEnd : Nat}
    {xs ys : Nat × Nat} {cxN cxT cyN cyT : Nat}
    {child : qw9}
    (nd : ws.Nodup) (ha : a < ws.length) (hb : b < ws.length)
    (hLegal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ op < 2 ∧ keep < 4))
    (hFuelPos : 0 < fuel)
    (hkRet : keep < retains)
    (masked : quj mask goal) (chartOK : ∀ c, chart = some c → qs3 mask goal c)
    (hSamp : q7u mask goal sample = true)
    (hPc0 : ∀ c, pc0 = some c → q8q mask goal ws c)
    (hPc1 : ∀ c, pc1 = some c → q8q mask goal ws c)
    (hRestCuts : ∀ c ∈ restCuts, q8q mask goal ws c)
    (viable : qcv mask goal child)
    (direct : q2s mask (fuel, ws, history) a b op keep
      (ws.getD a 0) (ws.getD b 0) (q9o mask op (ws.getD a 0) (ws.getD b 0)) = some child)
    (hNotStale : (q9o mask op (ws.getD a 0) (ws.getD b 0) == 0 ||
      q9o mask op (ws.getD a 0) (ws.getD b 0) == mask ||
      ws.contains (q9o mask op (ws.getD a 0) (ws.getD b 0))) = false)
    (hChildForm : child = (fuel - 1,
      qbn (q9o mask op (ws.getD a 0) (ws.getD b 0)) (qpx ws op keep (ws.getD a 0) (ws.getD b 0)),
      (q9o mask op (ws.getD a 0) (ws.getD b 0), ws.getD a 0, ws.getD b 0) :: history))
    (hGate : q5f mask goal chart sample (q2r ws) (q2q ws.length) full
      ws history history.reverse pc0 pc1 restCuts extBits extMask bucket (!bucket.isEmpty) refFn
      (fuel - 1) nc1 nc2 nc3 tc1 tc2 tc3
      (Nat.beq (ws.length - 1) fuel) (Nat.beq ws.length fuel) (Nat.beq (ws.length + 1) fuel)
      a b (1 <<< (36 * a)) (1 <<< (36 * b)) (ws.getD a 0) (ws.getD b 0) xs ys cxN cxT cyN cyT op retains s = some sEnd) :
    refFn bucket (qf9 a b op keep) child.1 child.2.1 = true := by
  have tbSmall : (0 : Nat).testBit 0 = false ∧ (0 : Nat).testBit 1 = false ∧
      (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧
      (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧
      (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
  have hNotStaleNat : (Nat.beq (q9o mask op (ws.getD a 0) (ws.getD b 0)) 0 ||
      Nat.beq (q9o mask op (ws.getD a 0) (ws.getD b 0)) mask ||
      qur (q9o mask op (ws.getD a 0) (ws.getD b 0)) ws) = false := by
    rw [qev, q4e, q4e]
    exact hNotStale
  unfold q5f at hGate
  simp only [q2y, hNotStaleNat, Bool.false_eq_true, ite_false] at hGate
  rcases hLegal with ⟨rfl, rfl, hk⟩ | ⟨hab, hop, hk⟩
  · simp only [Nat.beq_refl, ite_true] at hGate
    split at hGate
    · cases hGate
    · rename_i s1 h0
      rcases (show keep = 0 ∨ keep = 1 by omega) with rfl | rfl
      · exact q8 (directed := Nat.beq ws.length fuel)
          nd ha hb (Or.inl ⟨rfl, rfl, hk⟩) hFuelPos
          (fun hd => by
            have heq := Nat.beq_eq.mp hd
            simp only [q6f, beq_self_eq_true, Bool.true_or, Bool.false_eq_true, tbSmall, ite_true, ite_false]
            omega)
          masked chartOK hSamp hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm
          (by simpa only [beq_self_eq_true, Bool.true_or, tbSmall] using h0)
          (by simp [tbSmall, Nat.or_zero, Nat.zero_or])
      · have hlt1 : Nat.blt 1 retains = true := Nat.blt_eq.mpr hkRet
        rw [hlt1] at hGate; simp only [ite_true] at hGate
        exact q8 (directed := Nat.beq (ws.length + 1) fuel)
          nd ha hb (Or.inl ⟨rfl, rfl, hk⟩) hFuelPos
          (fun hd => by
            have heq := Nat.beq_eq.mp hd
            simp only [q6f, beq_self_eq_true, Bool.true_or, tbSmall, ite_true]
            omega)
          masked chartOK hSamp hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm
          (by simpa only [beq_self_eq_true, Bool.true_or, tbSmall] using hGate)
          (by simp [tbSmall, Nat.or_zero, Nat.zero_or])
  · have hop2 : Nat.beq op 2 = false := q72 (by omega)
    have hop2b : (op == 2) = false := hop2
    simp only [hop2, Bool.false_eq_true, ite_false] at hGate
    split at hGate
    · cases hGate
    · rename_i s1 h0
      rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl
      · exact q8 (directed := Nat.beq (ws.length - 1) fuel)
          nd ha hb (Or.inr ⟨hab, hop, hk⟩) hFuelPos
          (fun hd => by
            have heq := Nat.beq_eq.mp hd
            simp only [q6f, hop2b, Bool.false_or, Bool.false_eq_true, tbSmall, ite_false]
            omega)
          masked chartOK hSamp hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm
          (by simpa only [hop2b, Bool.false_or, tbSmall] using h0)
          (by simp [tbSmall, hop2b, Nat.or_zero, Nat.zero_or])
      · have hlt1 : Nat.blt 1 retains = true := Nat.blt_eq.mpr (by omega)
        rw [hlt1] at hGate; simp only [ite_true] at hGate
        split at hGate
        · cases hGate
        · rename_i s2 h1
          exact q8 (directed := Nat.beq ws.length fuel)
            nd ha hb (Or.inr ⟨hab, hop, hk⟩) hFuelPos
            (fun hd => by
              have heq := Nat.beq_eq.mp hd
              simp only [q6f, hop2b, Bool.false_or, Bool.false_eq_true, tbSmall, ite_true, ite_false]
              omega)
            masked chartOK hSamp hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm
            (by simpa only [hop2b, Bool.false_or, tbSmall] using h1)
            (by simp [tbSmall, hop2b, Nat.or_zero, Nat.zero_or])
      · have hlt1 : Nat.blt 1 retains = true := Nat.blt_eq.mpr (by omega)
        have hlt2 : Nat.blt 2 retains = true := Nat.blt_eq.mpr (by omega)
        rw [hlt1] at hGate; simp only [ite_true] at hGate
        split at hGate
        · cases hGate
        · rw [hlt2] at hGate; simp only [ite_true] at hGate
          split at hGate
          · cases hGate
          · rename_i s3 h2
            exact q8 (directed := Nat.beq ws.length fuel)
              nd ha hb (Or.inr ⟨hab, hop, hk⟩) hFuelPos
              (fun hd => by
                have heq := Nat.beq_eq.mp hd
                simp only [q6f, hop2b, Bool.false_or, Bool.false_eq_true, tbSmall, ite_true, ite_false]
                omega)
              masked chartOK hSamp hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm
              (by simpa only [hop2b, Bool.false_or, tbSmall] using h2)
              (by simp [tbSmall, hop2b, Nat.or_zero, Nat.zero_or])
      · have hlt1 : Nat.blt 1 retains = true := Nat.blt_eq.mpr (by omega)
        have hlt2 : Nat.blt 2 retains = true := Nat.blt_eq.mpr (by omega)
        have hlt3 : Nat.blt 3 retains = true := Nat.blt_eq.mpr (by omega)
        rw [hlt1] at hGate; simp only [ite_true] at hGate
        split at hGate
        · cases hGate
        · rw [hlt2] at hGate; simp only [ite_true] at hGate
          split at hGate
          · cases hGate
          · rw [hlt3] at hGate; simp only [ite_true] at hGate
            exact q8 (directed := Nat.beq (ws.length + 1) fuel)
              nd ha hb (Or.inr ⟨hab, hop, hk⟩) hFuelPos
              (fun hd => by
                have heq := Nat.beq_eq.mp hd
                simp only [q6f, hop2b, Bool.false_or, tbSmall, ite_true]
                omega)
              masked chartOK hSamp hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm
              (by simpa only [hop2b, Bool.false_or, tbSmall] using hGate)
              (by simp [tbSmall, hop2b, Nat.or_zero, Nat.zero_or])
theorem q2k {mask goal : Nat} {chart : Option qw3}
    {cuts : List qw4} {extBits extMask stream : Nat}
    {bucket : List (Nat × Nat × Nat)}
    {refFn : List (Nat × Nat × Nat) → Nat → Nat → List Nat → Bool}
    {state child : qw9}
    {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : q9 mask goal chart cuts extBits extMask stream bucket refFn state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : qco mask (qf9 a b op keep) state = some child)
    (masked : quj mask goal) (chartOK : ∀ c, chart = some c → qs3 mask goal c)
    (hSamp : q7u mask goal sample = true)
    (hKnown : qvw cuts)
    (hCutsValid : ∀ c ∈ cuts, mask &&& c.1 = c.1 ∧ goal &&& c.1 = c.2.2.2 ∧
      c.2.2.2 ≠ 0 ∧ c.2.2.2 ≠ c.1)
    (viable : qcv mask goal child) (nd : state.2.1.Nodup) :
    refFn bucket (qf9 a b op keep) child.1 child.2.1 = true := by
  have fuelPos : 0 < state.1 := by
    obtain ⟨f, w, h⟩ := state
    change 0 < f
    by_contra hf
    have hf0 : f = 0 := by omega
    simp [qco, hf0] at eval
  obtain ⟨fuel, ws, history⟩ := state
  dsimp only at ha legal eval nd fuelPos
  have hbLt : b < ws.length := by
    rcases legal with ⟨rfl, _, _⟩ | ⟨_, hb, _, _⟩ <;> omega
  have hopLt : op < 3 := by
    rcases legal with ⟨_, rfl, _⟩ | ⟨_, _, hop, _⟩ <;> omega
  have hkLt : keep < 4 := by
    rcases legal with ⟨_, _, hk⟩ | ⟨_, _, _, hk⟩ <;> omega
  have narrow : qc7 ws.length fuel (qf9 a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := q6z eval h
    obtain ⟨cnd, ck, ct, ccap, clive⟩ := viable
    have card := (q78 clive).2
    rw [List.toFinset_card_of_nodup cnd] at card
    omega
  have tbSmall : (0 : Nat).testBit 0 = false ∧ (0 : Nat).testBit 1 = false ∧
      (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧
      (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧
      (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
  unfold q9 at checked
  simp only [q2y, q26, q23, q3b, q2f,
    Bool.and_eq_true, Nat.ble_eq] at checked
  obtain ⟨⟨hWidth, _⟩, hEntriesRun⟩ := checked
  obtain ⟨entries, hEntMap, hPreRun⟩ := q19 hEntriesRun
  obtain ⟨preCuts, hPreValid, hUnpackRun⟩ := q16 hKnown hCutsValid hPreRun
  obtain ⟨pc0, pc1, restCuts, hPc0, hPc1, hRestCuts, hLoop⟩ := qv hPreValid hUnpackRun
  have hEntLen : entries.length = ws.length := by rw [← List.length_map Prod.fst, hEntMap]
  have fields := q13 (mask := mask) (state := (fuel, ws, history))
    (a := a) (b := b) (op := op) (keep := keep) (by omega) hopLt hkLt
  have direct := fields.trans eval
  have hChildEq :
      let x := ws.getD a 0
      let y := ws.getD b 0
      let out := q9o mask op x y
      (out == 0 || out == mask || ws.contains out) = false ∧
      child = (fuel - 1, qbn out (qpx ws op keep x y), (out, x, y) :: history) := by
    dsimp only
    unfold q2s at direct
    dsimp only at direct
    have hbad : (fuel == 0 || b ≥ ws.length ||
        (if op == 2 then a != b || keep ≥ 2 else a ≥ b)) = false := by
      rcases legal with ⟨rfl, rfl, hk⟩ | ⟨hab, hb, hop, _⟩
      · have : fuel ≠ 0 := by omega
        have : ¬a ≥ ws.length := by omega
        have : ¬keep ≥ 2 := by omega
        simp_all
      · have : fuel ≠ 0 := by omega
        have : ¬b ≥ ws.length := by omega
        have : op ≠ 2 := by omega
        have : ¬a ≥ b := by omega
        simp_all
    simp only [hbad, Bool.false_eq_true, ite_false] at direct
    cases hst : (q9o mask op (ws.getD a 0) (ws.getD b 0) == 0 ||
        q9o mask op (ws.getD a 0) (ws.getD b 0) == mask ||
        ws.contains (q9o mask op (ws.getD a 0) (ws.getD b 0)))
    · simp only [hst, Bool.false_eq_true, ite_false, Option.some.injEq] at direct
      exact ⟨rfl, direct.symm⟩
    · simp only [hst, ite_true] at direct
      cases direct
  obtain ⟨hNotStale, hChildForm⟩ := hChildEq
  obtain ⟨sEnd, hLoopSome⟩ := Option.isSome_iff_exists.mp hLoop
  obtain ⟨hLoopU, hLoopB⟩ := q7r (startA := 0) (by rfl) hLoopSome
  rcases legal with ⟨rfl, rfl, hk⟩ | ⟨hab, hb, hop, hk⟩
  · have hfit : q6f ws.length 2 keep ≤ fuel := by
      obtain ⟨ke, oe, _, _⟩ := q2b (a := a) (by omega : a < 64) (by decide : 2 < 3) hkLt
      have h : q6f ws.length 2 keep ≤ fuel - 1 + 1 := by
        simpa [qc7, ke, oe] using narrow
      omega
    have hkRet : keep < (if ws.length > fuel then 0 else if Nat.beq ws.length fuel then 1 else 2) := by
      simp only [q6f, beq_self_eq_true, Bool.true_or, ite_true, Nat.sub_zero] at hfit
      have hlen : 1 ≤ ws.length := by omega
      split
      · rcases (show keep = 0 ∨ keep = 1 by omega) with rfl | rfl <;> simp [tbSmall] at hfit <;> omega
      · split
        · have hwf : ws.length = fuel := Nat.beq_eq.mp ‹_›
          rcases (show keep = 0 ∨ keep = 1 by omega) with rfl | rfl <;> simp [tbSmall] at hfit <;> omega
        · exact hk
    obtain ⟨xs, cxN, cxT, sA, sB, hg⟩ := hLoopU a (by omega) (by omega)
    simp only [Nat.zero_add, hEntMap] at hg
    exact qd nd ha ha (Or.inl ⟨rfl, rfl, hk⟩) fuelPos hkRet masked chartOK hSamp
      hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm hg
  · have hfit : q6f ws.length op keep ≤ fuel := by
      obtain ⟨ke, oe, _, _⟩ := q2b (a := a) (by omega : b < 64) hopLt hkLt
      have hop2 : (op == 2) = false := q72 (by omega)
      have h : q6f ws.length op keep ≤ fuel - 1 + 1 := by
        simpa [qc7, ke, oe, hop2] using narrow
      omega
    have hkRet : keep < (if ws.length > fuel then 1 else if Nat.beq ws.length fuel then 3 else 4) := by
      have hop2 : (op == 2) = false := q72 (by omega)
      simp only [q6f, hop2, Bool.false_or] at hfit
      have hlen : 2 ≤ ws.length := by omega
      split
      · rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
          simp [tbSmall] at hfit <;> omega
      · split
        · have hwf : ws.length = fuel := Nat.beq_eq.mp ‹_›
          rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simp [tbSmall] at hfit <;> omega
        · exact hk
    obtain ⟨xs, ys, cxN, cxT, cyN, cyT, sA, sB, sC, hg0, hg1⟩ := hLoopB a b hab (by omega)
    cases op with
    | zero =>
      simp only [Nat.zero_add, hEntMap] at hg0
      exact qd nd ha hb (Or.inr ⟨hab, hop, hk⟩) fuelPos hkRet masked chartOK hSamp
        hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm hg0
    | succ o =>
      cases o with
      | zero =>
        simp only [Nat.zero_add, hEntMap] at hg1
        exact qd nd ha hb (Or.inr ⟨hab, hop, hk⟩) fuelPos hkRet masked chartOK hSamp
          hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm hg1
      | succ _ => omega
theorem q1m {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option qw3}
    {nodeCuts : Nat → List qw4} {extBits extMask : Nat} {streams : Array Nat}
    {forest : (Nat → Nat × Nat)} {moves : Array qwa}
    {buckets : Nat → List (Nat × Nat × Nat)} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : quj (qjf width) mask)
    (goalMask : quj mask goal)
    (chartOK : ∀ c, chart = some c → qs3 mask goal c)
    (hSamp : q7u mask goal sample = true)
    (hNodeKnown : ∀ i, qvw (nodeCuts i))
    (hNodeCutsValid : ∀ i, ∀ c ∈ nodeCuts i, mask &&& c.1 = c.1 ∧
      goal &&& c.1 = c.2.2.2 ∧ c.2.2.2 ≠ 0 ∧ c.2.2.2 ≠ c.1)
    (autos : qab mask goal width moves)
    (verified : qgc 0 count (q1a mask goal chart nodeCuts extBits extMask streams count
      (qis mask stock fuel forest) moves buckets sample tags) = true) :
    ∀ cap i saved, i < count → qis mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : qw9 := (remaining, words, history)
    let states := qis mask stock fuel forest
    change states i = some s at stateEq
    have checked := q6c verified (Nat.zero_le i) (by simpa using iBound)
    change q1a mask goal chart nodeCuts extBits extMask streams count states moves buckets sample tags i = true at checked
    simp only [q1a, stateEq, q29, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := q2z checked.1
    have ok := checked.2
    have viable : qcv mask goal s := ⟨nd, k, t, sFuel ▸ kBound, live⟩
    have scanned := ok
    unfold q9 at scanned
    simp only [Bool.and_eq_true, Nat.ble_eq] at scanned
    have wide : words.length ≤ 64 := scanned.1.1
    have absent := scanned.1.2
    rcases q5o wide viable with hit | ⟨child, possible, cv⟩
    · have hmem : qur goal words = true := qca.mpr hit
      change (!qur goal words) = true at absent
      rw [hmem] at absent
      simp at absent
    obtain ⟨a, b, op, keep, ha, legal, eval⟩ := possible
    have r := q2k ok ha legal eval goalMask chartOK hSamp (hNodeKnown i) (hNodeCutsValid i) cv nd
    have ⟨less, cm⟩ := q32 eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', t', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, tail⟩ :=
      q1i maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail
def q7m (cm : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => (if qkm cm w then 1 else 0) + 2 * q7m cm ws
def qw6 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x &&& 1) + qw6 n (x >>> 1)
def qw8 (x : Nat) : Nat := (0x4332322132212110 >>> (x <<< 2)) &&& 7
theorem qqf : ∀ x < 16, qw8 x = qw6 4 x := by decide
def qw1 (x : Nat) : Nat :=
  qw8 (x &&& 15) + qw8 ((x >>> 4) &&& 15) + qw8 ((x >>> 8) &&& 15)
theorem qjv (a b x : Nat) : qw6 (a + b) x = qw6 a x + qw6 b (x >>> a) := by
  induction a generalizing x with
  | zero => simp [qw6]
  | succ a ih =>
    rw [Nat.succ_add]
    change (x &&& 1) + qw6 (a + b) (x >>> 1) = (x &&& 1) + qw6 a (x >>> 1) + qw6 b (x >>> (a + 1))
    rw [ih (x >>> 1)]
    have hsh : (x >>> 1) >>> a = x >>> (a + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm]
    rw [hsh]
    omega
theorem q1b (i : Nat) : (1 : Nat).testBit (i + 1) = false := by
  rw [Nat.testBit_succ]; simp
theorem q2j (n x : Nat) : qw6 n (x &&& qjf n) = qw6 n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change ((x &&& qjf (n + 1)) &&& 1) + qw6 n ((x &&& qjf (n + 1)) >>> 1) =
      (x &&& 1) + qw6 n (x >>> 1)
    have h1 : (x &&& qjf (n + 1)) &&& 1 = x &&& 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and]
      cases i with
      | zero => simp [qjf, Nat.testBit_two_pow_sub_one]
      | succ i => simp [q1b]
    have h2 : (x &&& qjf (n + 1)) >>> 1 = (x >>> 1) &&& qjf n := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_and, qjf, Nat.testBit_two_pow_sub_one]
      have : (1 + i < n + 1) ↔ (i < n) := by omega
      simp [this]
    rw [h1, h2, ih]
theorem qet (n : Nat) : qw6 n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => change (0 &&& 1) + qw6 n (0 >>> 1) = 0; simpa using ih
theorem qop {n m x : Nat} (hnm : n ≤ m) (hx : x < 2 ^ n) : qw6 m x = qw6 n x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [qjv]
  have hz : x >>> n = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hx
  rw [hz, qet, Nat.add_zero]
theorem qi9 {x : Nat} (hx : x < 4096) : qw1 x = qw6 12 x := by
  unfold qw1
  have h0 : x &&& 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have h1 : (x >>> 4) &&& 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have h2 : (x >>> 8) &&& 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  rw [qqf _ h0, qqf _ h1, qqf _ h2]
  have hf4 : qjf 4 = 15 := by decide
  rw [← hf4, q2j, q2j, q2j]
  have h12 : qw6 12 x = qw6 4 x + qw6 8 (x >>> 4) := qjv 4 8 x
  have h8 : qw6 8 (x >>> 4) = qw6 4 (x >>> 4) + qw6 4 ((x >>> 4) >>> 4) := qjv 4 4 (x >>> 4)
  have hsh : (x >>> 4) >>> 4 = x >>> 8 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul]
  rw [h12, h8, hsh]
  omega
theorem q1y (cm : Nat) (stock : List Nat) : q7m cm stock < 2 ^ stock.length := by
  induction stock with
  | nil => simp [q7m]
  | cons w ws ih =>
    change (if qkm cm w then 1 else 0) + 2 * q7m cm ws < 2 ^ (ws.length + 1)
    rw [Nat.pow_succ]
    cases qkm cm w <;> simp <;> omega
theorem qb (cm : Nat) (stock : List Nat) (token : Nat) :
    qef cm (qej stock token) = qw6 stock.length (token &&& q7m cm stock) := by
  induction stock generalizing token with
  | nil => rfl
  | cons w ws ih =>
    have hbit0 : (token &&& q7m cm (w :: ws)) &&& 1 =
        if (token &&& 1 == 0) then 0 else if qkm cm w then 1 else 0 := by
      have hm : q7m cm (w :: ws) % 2 = if qkm cm w then 1 else 0 := by
        change ((if qkm cm w then 1 else 0) + 2 * q7m cm ws) % 2 = _
        cases qkm cm w <;> simp <;> omega
      rw [Nat.and_one_is_mod, Nat.and_one_is_mod]
      have htb : (token &&& q7m cm (w :: ws)) % 2 = (token % 2) &&& (q7m cm (w :: ws) % 2) := by
        rw [← Nat.and_one_is_mod, ← Nat.and_one_is_mod, ← Nat.and_one_is_mod]
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_and]
        cases i with
        | zero => simp
        | succ i => simp [q1b]
      rw [htb, hm]
      have ht2 : token % 2 = 0 ∨ token % 2 = 1 := by omega
      rcases ht2 with h0 | h1
      · rw [h0]; simp
      · rw [h1]; cases qkm cm w <;> decide
    have hshr : (token &&& q7m cm (w :: ws)) >>> 1 = (token >>> 1) &&& q7m cm ws := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_and]
      have hm : (q7m cm (w :: ws)).testBit (1 + i) = (q7m cm ws).testBit i := by
        change ((if qkm cm w then 1 else 0) + 2 * q7m cm ws).testBit (1 + i) = _
        rw [Nat.add_comm 1 i, Nat.testBit_succ]
        have hdiv : ((if qkm cm w then 1 else 0) + 2 * q7m cm ws) / 2 = q7m cm ws := by
          cases qkm cm w <;> simp <;> omega
        rw [hdiv]
      rw [hm]
    change qef cm (if token &&& 1 == 0 then qej ws (token >>> 1) else w :: qej ws (token >>> 1)) =
      ((token &&& q7m cm (w :: ws)) &&& 1) + qw6 ws.length ((token &&& q7m cm (w :: ws)) >>> 1)
    rw [hbit0, hshr, ← ih (token >>> 1)]
    cases (token &&& 1 == 0)
    · simp only [Bool.false_eq_true, ite_false]
      change (if qkm cm w then qef cm (qej ws (token >>> 1)) + 1 else qef cm (qej ws (token >>> 1))) = _
      cases qkm cm w <;> simp <;> omega
    · simp
def q31 (stock : List Nat) :
    List qw4 → (List (Nat × Nat) → Bool) → Bool
  | [], k => k []
  | b :: bs, k =>
    q6m (q7m b.1 stock) fun fm =>
      q31 stock bs fun rest => k ((fm, b.2.2.1) :: rest)
def qp (fuel token : Nat) (rmasks : List (Nat × Nat)) : Bool :=
  List.rec false (fun rm _ later =>
    Nat.blt (fuel - qw1 (token &&& rm.1)) rm.2 || later) rmasks
theorem qj {mask goal : Nat} {stock : List Nat}
    {bounds : List qw4} {k : List (Nat × Nat) → Bool}
    (hKnown : qvw bounds)
    (hValid : ∀ b ∈ bounds, mask &&& b.1 = b.1 ∧ goal &&& b.1 = b.2.2.2 ∧
      b.2.2.2 ≠ 0 ∧ b.2.2.2 ≠ b.1)
    (hAvail : ∀ b ∈ bounds, ∀ w ∈ stock, q55 b.1 b.2.1 (w &&& b.1))
    (hRun : q31 stock bounds k = true) :
    ∃ rmasks,
      (∀ rm ∈ rmasks, ∃ b ∈ bounds, rm.1 = q7m b.1 stock ∧ rm.2 = b.2.2.1) ∧
      k rmasks = true := by
  induction bounds generalizing k with
  | nil => exact ⟨[], (fun _ h => by cases h), hRun⟩
  | cons b bs ih =>
    unfold q31 at hRun
    simp only [q2y] at hRun
    have hKn' : qvw bs := fun x hx => hKnown x (List.mem_cons_of_mem _ hx)
    have hVal' : ∀ c ∈ bs, mask &&& c.1 = c.1 ∧ goal &&& c.1 = c.2.2.2 ∧
        c.2.2.2 ≠ 0 ∧ c.2.2.2 ≠ c.1 := fun c hc => hValid c (List.mem_cons_of_mem _ hc)
    have hAv' : ∀ c ∈ bs, ∀ w ∈ stock, q55 c.1 c.2.1 (w &&& c.1) :=
      fun c hc => hAvail c (List.mem_cons_of_mem _ hc)
    obtain ⟨rms, hrms, hk⟩ := ih hKn' hVal' hAv' hRun
    refine ⟨(q7m b.1 stock, b.2.2.1) :: rms, ?_, hk⟩
    intro rm hrm
    rcases List.mem_cons.mp hrm with rfl | htl
    · exact ⟨b, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨c, hc, h1, h2⟩ := hrms rm htl
      exact ⟨c, List.mem_cons_of_mem _ hc, h1, h2⟩
theorem q3 {mask goal fuel token : Nat}
    {stock : List Nat} {bounds : List qw4} {rmasks : List (Nat × Nat)}
    (hLen : stock.length ≤ 12) (hNd : stock.Nodup)
    (hKnown : qvw bounds)
    (hValid : ∀ b ∈ bounds, mask &&& b.1 = b.1 ∧ goal &&& b.1 = b.2.2.2 ∧
      b.2.2.2 ≠ 0 ∧ b.2.2.2 ≠ b.1)
    (hAvail : ∀ b ∈ bounds, ∀ w ∈ stock, q55 b.1 b.2.1 (w &&& b.1))
    (hRms : ∀ rm ∈ rmasks, ∃ b ∈ bounds, rm.1 = q7m b.1 stock ∧ rm.2 = b.2.2.1)
    (hViable : qcv mask goal (qdt stock fuel token)) :
    qp fuel token rmasks = false := by
  induction rmasks with
  | nil => rfl
  | cons rm rms ih =>
    change (Nat.blt (fuel - qw1 (token &&& rm.1)) rm.2 || qp fuel token rms) = false
    rw [ih (fun x hx => hRms x (List.mem_cons_of_mem _ hx)), Bool.or_false]
    apply Bool.eq_false_iff.mpr
    intro hlt
    have hlt' : fuel - qw1 (token &&& rm.1) < rm.2 := Nat.blt_eq.mp hlt
    obtain ⟨b, hb, hfm, hlo⟩ := hRms rm List.mem_cons_self
    obtain ⟨cm, cstock, lower, cgoal⟩ := b
    dsimp only at hfm hlo
    have hValB := hValid _ hb
    dsimp only at hValB
    obtain ⟨hSub, hGoalEq, hNz, hNf⟩ := hValB
    obtain ⟨cNd, k, t, hkFuel, hLive⟩ := hViable
    change (qej stock token).Nodup at cNd
    change k ≤ fuel at hkFuel
    change LiveWord mask goal k t (qej stock token).toFinset at hLive
    have hPn : ¬qby cm goal := by
      unfold qby; rw [hGoalEq]; exact fun h => h.elim hNz hNf
    obtain ⟨n, hn, hBuild⟩ := q8k hLive cm hSub hPn
    rw [← q4u cm cNd] at hn
    change n + qef cm (qej stock token) ≤ k at hn
    have hSupply : ∀ w ∈ q2u cm (qej stock token).toFinset, q55 cm cstock w := by
      intro w hw
      simp only [q2u, q6i, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at hw
      rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact hAvail _ hb v ((q1p stock token).subset hv)
    obtain ⟨ys, hy, hBuilt, hAvGoal⟩ := q30 hBuild hSupply
    rw [hGoalEq] at hAvGoal
    have hEnough : lower ≤ ys.length := hKnown _ hb ys hBuilt hAvGoal
    have hXlt : token &&& q7m cm stock < 2 ^ stock.length :=
      Nat.lt_of_le_of_lt Nat.and_le_right (q1y cm stock)
    have hPow : 2 ^ stock.length ≤ 4096 := by
      have : 2 ^ stock.length ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) hLen
      omega
    have hPop : qw1 (token &&& q7m cm stock) = qef cm (qej stock token) := by
      rw [qi9 (by omega), qop hLen hXlt, qb]
    rw [hfm, hlo, hPop] at hlt'
    omega
def qw (mask goal : Nat) (chart : Option qw3)
    (bounds : List qw4) (witnesses : List (Nat × Nat × Nat))
    (reference : Nat → qw9 → Bool) (stock : List Nat) (fuel : Nat) : Bool :=
  q31 stock bounds fun rmasks =>
    qgc 0 (2 ^ stock.length) fun token =>
      qp fuel token rmasks ||
      (let state := qdt stock fuel token
       !q2h witnesses state.2.1 || qo mask goal chart false state || reference token state)
theorem q7o {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option qw3}
    {nodeCuts : Nat → List qw4} {extBits extMask : Nat} {streams : Array Nat}
    {forest : (Nat → Nat × Nat)} {moves : Array qwa}
    {buckets : Nat → List (Nat × Nat × Nat)} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List qw4} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : quj (qjf width) mask)
    (goalMask : quj mask goal) (proper : qan mask goal)
    (chartOK : ∀ c, chart = some c → qs3 mask goal c)
    (hSamp : q7u mask goal sample = true)
    (autos : qab mask goal width moves)
    (stockMasked : ∀ w ∈ stock, quj mask w) (stockNd : stock.Nodup)
    (hStockLen : stock.length ≤ 12)
    (essential : witnesses.all (qb0 mask goal stock) = true)
    (known : qvw bounds)
    (cutsValid : ∀ b ∈ bounds, mask &&& b.1 = b.1 ∧
      goal &&& b.1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 ∧ b.2.2.2 ≠ b.1)
    (cutsAvail : ∀ b ∈ bounds, ∀ w ∈ stock, q55 b.1 b.2.1 (w &&& b.1))
    (hNodeSub : ∀ i, ∀ b ∈ nodeCuts i, b ∈ bounds)
    (rootCheck : qw mask goal chart bounds witnesses
      (fun t s => q5g count (qis mask stock fuel forest) moves (buckets 0) t s.1 s.2.1)
      stock fuel = true)
    (nodeCheck : qgc 0 count (q1a mask goal chart nodeCuts extBits extMask streams
      count (qis mask stock fuel forest) moves buckets sample tags) = true) :
    qvt mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, live, sub⟩ := q1n stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token, tokenBound, eq⟩ := qfg stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := qdt stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have fits : k ≤ fuel := by omega
  have v : qcv mask goal state := ⟨(q1p stock token).nodup stockNd, k, t, fits, by rwa [eq']⟩
  unfold qw at rootCheck
  obtain ⟨rmasks, hRms, hRootTree⟩ := qj known cutsValid cutsAvail rootCheck
  have hCutOff := q3 hStockLen stockNd known cutsValid cutsAvail hRms v
  have openRoot := q5 goalMask chartOK v rfl
  have allowed : q2h witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact q12 (List.all_eq_true.mp essential entry mem) sub live
  have checked := q6c hRootTree (Nat.zero_le token) (by simpa using tokenBound)
  change (qp fuel token rmasks ||
    (!q2h witnesses state.2.1 || qo mask goal chart false state ||
    q5g count (qis mask stock fuel forest) moves (buckets 0) token state.1 state.2.1)) = true at checked
  simp only [hCutOff, allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := q1m maskBounds goalMask chartOK hSamp
    (fun i b hb => known b (hNodeSub i b hb))
    (fun i b hb => cutsValid b (hNodeSub i b hb)) autos nodeCheck
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, quj mask w := by
    intro w hw
    exact stockMasked _ ((q1p stock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, plan⟩ := q1i maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan
theorem q5z {m g : Nat} {bs : List qw4}
    (h : bs.all (fun b => (m &&& b.1 == b.1) && (g &&& b.1 == b.2.2.2) && (b.2.2.2 != 0) && (b.2.2.2 != b.1)) = true) :
    ∀ b ∈ bs, m &&& b.1 = b.1 ∧ g &&& b.1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 ∧ b.2.2.2 ≠ b.1 := by
  intro b hb
  have h1 := List.all_eq_true.mp h b hb
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
theorem q5t {st : List Nat} {bs : List qw4}
    (h : bs.all (fun b => st.all (fun w => qcf b.1 b.2.1 (w &&& b.1))) = true) :
    ∀ b ∈ bs, ∀ w ∈ st, q55 b.1 b.2.1 (w &&& b.1) := by
  intro b hb w hw
  exact q2a.mp (List.all_eq_true.mp (List.all_eq_true.mp h b hb) w hw)
theorem q60 {bs : List qw4} {packed nodeW entryBits maxK : Nat} :
    ∀ i, ∀ b ∈ q3k bs.toArray packed nodeW entryBits maxK i, b ∈ bs := by
  intro i b hb
  simpa using qr hb
theorem qy {stock : List Nat} (h : (stock.dedup.length == stock.length) = true) : stock.Nodup :=
  List.nodup_iff_length_dedup_eq.mpr (beq_iff_eq.mp h)
def qcd {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def qmf {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [qcd bank g]
theorem qa9 {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem qf1 {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem qkz {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem qct {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (qcd bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [qcd, PEqualNP.CircuitLowerBounds.GateOp.eval, qf1, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qa9 bank i.val k
  · simp only [qcd, PEqualNP.CircuitLowerBounds.GateOp.eval, qkz, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qa9 bank i.val k
  · simp only [qcd, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, qa9]
theorem q8g {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl qmf bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (qmf bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [qmf, List.map_append, List.map_cons, List.map_nil,
        qct bank i g (hfan g List.mem_cons_self).1]
    rw [ih (qmf bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
theorem q8x {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    qgq (qjf rows) (bank.map BitVec.toNat) (qcd bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : q55 (qjf rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : q55 (qjf rows) (bank.map BitVec.toNat) (qjf rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact q25 (by simpa [qcd, qjf] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact q25 (by simpa [qcd] using q2l bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, q2l bank a, q2l bank b,
            Or.inl (by simp [qcd, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact q25 (by simpa [qcd] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact q25 (by simpa [qcd] using q2l bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, q2l bank a, q2l bank b,
            Or.inr (by simp [qcd, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [qcd] using quy (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, q2l bank a, by simpa [qcd] using quy (bank.getD a 0)⟩
theorem qdj {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ qb8 (qjf rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl qmf bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := qcd bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (qmf bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (qmf bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [qmf, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨q8x bank g hg.1 hg.2, q74 ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem qcw {m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : qvt m1 b1 g1 min) : qvt m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h
theorem q9v {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl qmf raw).getD C.output 0 = goal := by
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
  have hbits := q8g raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← qa9]
theorem q70 {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : qvt (qjf (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := qdj raw C.gates hfan
  let eb := C.gates.foldl qmf raw
  have same : eb.getD C.output 0 = goal := q9v raw goal A hRaw hGoal C hfan hrep
  have av : q55 (qjf (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega
theorem qz {mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : qvt mask stock goal min) : qvt mask raw goal min := by
  have hs : ∀ w ∈ raw, q55 mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  intro values built available
  exact bound values (q74 hs built) (q1k (by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact Or.inr (Or.inr (List.mem_append_left _ h))
    · exact q1k (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (hs w h)
  ) available)
theorem q8i {m g w : Nat} : qab m g w #[] := fun _ _ h => by simp at h
theorem qlc : qvw [] := fun _ h => False.elim (List.not_mem_nil h)
theorem qeb {m t : Nat} (h : (!(t == 0) && !(t == m)) = true) : qan m t := by
  have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨fun e => by simp [e] at h1, fun e => by simp [e] at h2⟩
theorem qvk {r om nm src dst min : Nat} {bank roots : List Nat}
    (f : Fin r → Fin r) (o : qvt om bank src min)
    (h : ((qq5 f nm == om) && (qq5 f dst == src) && roots.all (fun w => qcf om bank (qq5 f w))) = true := by decide +kernel) :
    qvt nm roots dst min := by
  have ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h0, h2⟩ := (Bool.and_eq_true _ _).mp h1
  exact qh f o (beq_iff_eq.mp h0) (beq_iff_eq.mp h2) (q1l h3)
theorem qqa {m t min cut cg prior : Nat} {st cs : List Nat} (w : List (Nat × Nat × Nat))
    (kn : qvt cut cs cg prior)
    (h : ((!(t == 0) && !(t == m)) && st.all (fun x => x &&& m == x) && w.all (qb0 m t st) && (m &&& cut == cut) && (!((t &&& cut) == 0) && !((t &&& cut) == cut)) && st.all (fun x => qcf cut cs (x &&& cut)) && (t &&& cut == cg)) = true := by decide +kernel)
    (hb : min ≤ prior + (qmo cut (w.map q8p).toFinset).card := by decide +kernel) :
    qvt m st t min := by
  have ⟨h0, hcg⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h1, h6⟩ := (Bool.and_eq_true _ _).mp h0
  have ⟨h2, h5⟩ := (Bool.and_eq_true _ _).mp h1
  have ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h2
  have ⟨h7, h8⟩ := (Bool.and_eq_true _ _).mp h3
  have ⟨h9, h10⟩ := (Bool.and_eq_true _ _).mp h7
  have e : cg = t &&& cut := (beq_iff_eq.mp hcg).symm
  exact q4g (witnesses := w) (cut := cut) (qeb h9) (qi h10) h8 (beq_iff_eq.mp h4) (qeb h5) (q1l (old := cs) h6) (e ▸ kn) hb
theorem qut {m g width fuel count : Nat} {st : List Nat}
    {chart : Option qw3}
    {nodeCuts : Nat → List qw4}
    {extBits extMask : Nat} {streams : Array Nat}
    {forest : Nat → Nat × Nat} {moves : Array qwa}
    {buckets : Nat → List (Nat × Nat × Nat)} {sample : Nat × Nat}
    {tags : Nat → List (Nat × Nat)}
    {bs : List qw4} {w : List (Nat × Nat × Nat)}
    (autos : qab m g width moves) (kn : qvw bs)
    (hSub : ∀ i, ∀ b ∈ nodeCuts i, b ∈ bs)
    (rc : qw m g chart bs w (fun t s => q5g count (qis m st fuel forest) moves (buckets 0) t s.1 s.2.1) st fuel = true)
    (nc : qgc 0 count (q1a m g chart nodeCuts extBits extMask streams count (qis m st fuel forest) moves buckets sample tags) = true)
    (h : ((m &&& qjf width == m) && (g &&& m == g) && (!(g == 0) && !(g == m)) && qc6 m g chart && q7u m g sample && st.all (fun x => x &&& m == x) && (st.dedup.length == st.length) && decide (st.length ≤ 12) && w.all (qb0 m g st) && bs.all (fun b => (m &&& b.1 == b.1) && (g &&& b.1 == b.2.2.2) && (b.2.2.2 != 0) && (b.2.2.2 != b.1)) && bs.all (fun b => st.all (fun x => qcf b.1 b.2.1 (x &&& b.1)))) = true := by decide +kernel) :
    qvt m st g (fuel + 1) := by
  have ⟨ha0, hAv⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h1, h8⟩ := (Bool.and_eq_true _ _).mp ha0
  have ⟨h2, h7⟩ := (Bool.and_eq_true _ _).mp h1
  have ⟨hl0, hLen⟩ := (Bool.and_eq_true _ _).mp h2
  have ⟨h3, h6⟩ := (Bool.and_eq_true _ _).mp hl0
  have ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h3
  have ⟨h9, h10⟩ := (Bool.and_eq_true _ _).mp h4
  have ⟨h11, h12⟩ := (Bool.and_eq_true _ _).mp h9
  have ⟨h13, h14⟩ := (Bool.and_eq_true _ _).mp h11
  have ⟨h15, h16⟩ := (Bool.and_eq_true _ _).mp h13
  exact q7o (beq_iff_eq.mp h15) (beq_iff_eq.mp h16) (qeb h14) (q7l h12) h10 autos (qi h5) (qy h6) (of_decide_eq_true hLen) h7 kn (q5z h8) (q5t hAv) hSub rc nc
def qvr := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
def qvp := 0x25935998f
def qv5 := 0xa69
abbrev qvd := qvp &&& qv5
abbrev q7f := q1w qv5 qvr [0,6,9,11,1]
def qus := (qv5,q7f,4,qvd)
def quz : List qw4 := []
def qq3 : Option qw3 := some ⟨[0,3,11,0,0,0,0,0,0,0,0,0,5,6,9,5,5,5,5,5,5,5,5,5],rfl⟩
def qgr := (0x482c0a0b0480c0a03,4)
def q89 := q1v q7f []
def qg4 := qx 0x2 0x1c09 4 2 5 1 1
def qum := qag 2 7 0x3024
def qv4 := q6p qv5 4 (q9i q7f 0xcc303 0xa5a05 4) 3 qum
def qjt := qis qv5 q7f 3 qum
def qqp := q1a qv5 qvd qq3 (fun _ => []) 0 0 #[] 2 qjt #[] qg4 qgr qv4
set_option maxHeartbeats 0 in
theorem qqb : qw qv5 qvd qq3 quz q89 (fun t s => q5g 2 qjt #[] (qg4 0) t s.1 s.2.1) q7f 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qh2 : qgc 0 2 qqp = true := by decide +kernel
theorem qld : qgc 0 2 qqp = true := qh2
theorem qs7 : qvw quz := qlc
set_option maxHeartbeats 0 in
theorem qod : qvt qv5 q7f qvd 4 := qut (q8i (m:=qv5) (g:=qvd) (w:=36)) qs7 (fun _ _ h => False.elim (List.not_mem_nil h)) qqb qld
def qu8 := 0x71c0
abbrev qvj := qvp &&& qu8
abbrev q77 := q1w qu8 qvr [1,6,7,8,2]
def qvh := (qu8,q77,4,qvj)
def qvi (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d24503cb2893053840cd182201007 6 i.val)
theorem qrz : qvt qu8 q77 qvj 4 := qvk qvi qod
def qvf := 0x134c0
abbrev quh := qvp &&& qvf
abbrev q5x := q1w qvf qvr [1,6,7,10,2]
def qv8 := (qvf,q5x,4,quh)
def qv7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d244f38b2481c52840c634240100c 6 i.val)
theorem qt8 : qvt qvf q5x quh 4 := qvk qv7 qod
def qvo := 0x16016
abbrev qv0 := qvp &&& qvo
abbrev q5p := q1w qvo qvr [0,7,8,10,2]
def qvm := (qvo,q5p,4,qv0)
def qul (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d244f30b28940838718d105083001 6 i.val)
theorem qrb : qvt qvo q5p qv0 4 := qvk qul qod
def qv2 := 0x29a40
abbrev quu := qvp &&& qv2
abbrev q7e := q1w qv2 qvr [1,6,9,11,2]
def qu7 := (qv2,q7e,4,quu)
def quk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d240e34a2072c52440c64423c100c 6 i.val)
theorem qsb : qvt qv2 q7e quu 4 := qvk quk qod
def qu4 := 0x32c80
abbrev qud := qvp &&& qu4
abbrev q7b := q1w qu4 qvr [1,7,10,11,2]
def qv1 := (qu4,q7b,4,qud)
def qua (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d23ce3092064054440cd2822c1007 6 i.val)
theorem qrj : qvt qu4 q7b qud 4 := qvk qua qod
def qug := 0x8c08c0
abbrev qu3 := qvp &&& qug
abbrev q6v := q1w qug qvr [1,6,7,11,3]
def qui := (qug,q6v,4,qu3)
def qu9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da65859551140f38d30a2484855c40d31822c1007 6 i.val)
theorem qtv : qvt qug q6v qu3 4 := qvk qu9 qod
def qv6 := 0xa40a40
abbrev qvc := qvp &&& qv6
abbrev q76 := q1w qv6 qvr [1,6,9,11,3]
def qvl := (qv6,q76,4,qvc)
def qve (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585944d140f38d30a2072c52440c65c2541012 6 i.val)
theorem qsj : qvt qv6 q76 qvc 4 := qvk qve qod
def qu2 := 0x12012012
abbrev que := qvp &&& qu2
abbrev q68 := q1w qu2 qvr [0,2,7,10,4]
def quf := (qu2,q68,4,que)
def quq (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75b6985d65544d244f38c2ca24804764614d103702010 6 i.val)
theorem qou : qvt qu2 q68 que 4 := qvk quq qod
def qub := 0xf3c0
abbrev qux := qvp &&& qub
abbrev q6d := q1w qub qvr [1,6,7,8,9,2]
def qvb := (qub,q6d,5,qux)
def qun : List qw4 := [qvh]
def qce := q3k qun.toArray 0x55 2 2 1
def qer : Array Nat := #[0x1fe,0,0xff,0]
def qql : Option qw3 := some ⟨[7,8,12,15,7,7,7,7,7,7,7,7,6,9,13,14,6,6,6,6,6,6,6,6],rfl⟩
def qhy := (0x1c0f0683c120f0702012080681c1207,7)
def q8f := q1v q6d []
def qea := qx 0x68122 0x6081c7105800d 5 2 10 2 1
def quv := qag 3 13 0x4185831c2068
def qu5 := q6p qub 7 (q9i q6d 0x3870180c00f 0x35159088015 7) 4 quv
def qho := qis qub q6d 4 quv
def qrx := q1a qub qux qql qce 0 0 qer 4 qho #[] qea qhy qu5
set_option maxHeartbeats 0 in
theorem qtn : qw qub qux qql qun q8f (fun t s => q5g 4 qho #[] (qea 0) t s.1 s.2.1) q6d 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qio : qgc 0 4 qrx = true := by decide +kernel
theorem qko : qgc 0 4 qrx = true := qio
theorem qn6 : qvw qun := q95 (qlc) qrz
set_option maxHeartbeats 0 in
theorem qpk : qvt qub q6d qux 5 := qut (q8i (m:=qub) (g:=qux) (w:=36)) qn6 q60 qtn qko
def qoz := 0x14514014
abbrev qpv := qvp &&& qoz
abbrev q44 := q1w qoz qvr [0,2,3,8,10,4]
def qrt := (qoz,q44,5,qpv)
def qme (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75b6585d54d244f34c2ca71611024869408e1c6143040 6 i.val)
theorem qi2 : qvt qoz q44 qpv 5 := qvk qme qpk
def qqo := 0x71c7
abbrev qn0 := qvp &&& qqo
abbrev q3w := q1w qqo qvr [0,1,6,7,8,2]
def qt9 := (qqo,q3w,5,qn0)
def qna : List qw4 := [qvh]
def q93 := q3k qna.toArray 0x1 2 2 1
def qb5 : Array Nat := #[0x18,0,0]
def qkq : Option qw3 := some ⟨[0,1,7,2,8,12,0,0,0,0,0,0,6,13,14,6,6,6,6,6,6,6,6,6],rfl⟩
def qdd := (0x1c0c030300c08070080c00,5)
def q66 := q1v q3w []
def qbz := qx 0x61 0x2c7481c026 4 2 10 2 1
def qq4 := qag 2 12 0xc75039098
def qso := q6p qqo 5 (q9i q3w 0x30606483 0x252035a0 5) 4 qq4
def qeg := qis qqo q3w 4 qq4
def qic := q1a qqo qn0 qkq q93 0 0 qb5 3 qeg #[] qbz qdd qso
set_option maxHeartbeats 0 in
theorem qgn : qw qqo qn0 qkq qna q66 (fun t s => q5g 3 qeg #[] (qbz 0) t s.1 s.2.1) q3w 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qdf : qgc 0 3 qic = true := by decide +kernel
theorem qe4 : qgc 0 3 qic = true := qdf
theorem qiq : qvw qna := q95 (qlc) qrz
set_option maxHeartbeats 0 in
theorem qla : qvt qqo q3w qn0 5 := qut (q8i (m:=qqo) (g:=qn0) (w:=36)) qiq q60 qgn qe4
def qog := 0x134d3
abbrev qrr := qvp &&& qog
abbrev q3q := q1w qog qvr [0,1,6,7,10,2]
def qst := (qog,q3q,6,qrr)
def qsk : List qw4 := [qv8]
def q99 := q3k qsk.toArray 0x15555 2 2 1
def qbt : Array Nat := #[0x3ff6c,0xff6c,0x1e,0x1ff8c,0x7ffb0,0xfffcff,0x7bf,0x3ffcff,0x1bf]
def qki : Option qw3 := some ⟨[0,1,7,12,16,0,0,0,0,0,0,0,6,4,10,13,6,6,6,6,6,6,6,6],rfl⟩
def qdk := (0x68401410020401a0c030301a070501c0c07068040801030000800,12)
def q79 := q1v q3q []
def qah := qx 0xb100a1000000910009 0x40386ca040e1c3aa87330da01a942e205a306c20b800f 8 4 10 4 1
def qoq := qag 4 14 0x1c80e832860b802d006c01c205c00f0
def qn5 := q6p qog 12 (q9i q3q 0xf80e0007c18307000f 0x9486259480924b2205 12) 5 qoq
def qeh := qis qog q3q 5 qoq
def q91 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d24473ce3412ca2484041460c2300 6 i.val)
def q28 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d24473ce3412ca2484041460c2300 6 i.val)
def q8z : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffeef2d, 0), (0x10, 2), (0x80, 9), (0x2, 11)], [(0x40, 2), (0x10000, 9), (0x1000, 11)])],q91,q28)]
def qih := ql4 q8z
set_option maxHeartbeats 0 in
theorem qii : qab qog qrr 36 qih := q1x (by decide +kernel)
def qim := q1a qog qrr qki q99 0 0 qbt 9 qeh qih qah qdk qn5
set_option maxHeartbeats 0 in
theorem ql3 : qw qog qrr qki qsk q79 (fun t s => q5g 9 qeh qih (qah 0) t s.1 s.2.1) q3q 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfu : qgc 0 9 qim = true := by decide +kernel
theorem qed : qgc 0 9 qim = true := qfu
theorem qgt : qvw qsk := q95 (qlc) qt8
set_option maxHeartbeats 0 in
theorem ql1 : qvt qog q3q qrr 6 := qut qii qgt q60 ql3 qed
def qqt := 0x15555
abbrev qn2 := qvp &&& qqt
abbrev q56 := q1w qqt qvr [0,1,6,8,10,2]
def qo5 := (qqt,q56,6,qn2)
def qtt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d24503cd38c2ca2472061440c1080 6 i.val)
theorem qik : qvt qqt q56 qn2 6 := qvk qtt ql1
def qp6 := 0x238e3
abbrev qpj := qvp &&& qp6
abbrev q50 := q1w qp6 qvr [0,1,6,7,11,2]
def qre := (qp6,q50,6,qpj)
def qqk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d240b3ce18729124830d1050c2001 6 i.val)
theorem qin : qvt qp6 q50 qpj 6 := qvk qqk ql1
def qsi := 0x31c71
abbrev qlw := qvp &&& qsi
abbrev q4p := q1w qsi qvr [0,1,6,10,11,2]
def qta := (qsi,q4p,6,qlw)
def qmk : List qw4 := []
def qhg : Option qw3 := some ⟨[0,11,12,16,0,0,0,0,0,0,0,0,6,4,10,5,17,6,6,6,6,6,6,6],rfl⟩
def qfq := (0x8840141002040220c03030220b0502c0c0b0282c0c00028000800,12)
def q7h := q1v q4p []
def qcc := qx 0xe10000d100b2a100910009 0xaca0e0e541c28204060414443a807290db01aa02e305a306c20b800f 8 4 10 4 1
def qoi := qag 4 14 0x328a0d802e0071c2d0041418406c028205c00f0
def qtf := q6p qsi 12 (q9i q4p 0xf80078e00187078007 0x94094a6210944b420b 12) 5 qoi
def qg1 := qis qsi q4p 5 qoi
def q9e (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d21803ce34c2c52481d12840c2050 6 i.val)
def q1t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d21803ce34c2c52481d12840c2050 6 i.val)
def q8r : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffcfb9e, 0), (0x20, 5), (0x40, 11), (0x1, 16)], [(0x400, 5), (0x20000, 11), (0x10000, 16)])],q9e,q1t)]
def qhd := ql4 q8r
set_option maxHeartbeats 0 in
theorem qkn : qab qsi qlw 36 qhd := q1x (by decide +kernel)
def qh8 := q1a qsi qlw qhg (fun _ => []) 0 0 #[] 11 qg1 qhd qcc qfq qtf
set_option maxHeartbeats 0 in
theorem qjj : qw qsi qlw qhg qmk q7h (fun t s => q5g 11 qg1 qhd (qcc 0) t s.1 s.2.1) q4p 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qe2 : qgc 0 11 qh8 = true := by decide +kernel
theorem qdv : qgc 0 11 qh8 = true := qe2
theorem qhu : qvw qmk := qlc
set_option maxHeartbeats 0 in
theorem qiz : qvt qsi q4p qlw 6 := qut qkn qhu (fun _ _ h => False.elim (List.not_mem_nil h)) qjj qdv
def qoy := 0x32cb2
abbrev qrk := qvp &&& qoy
abbrev q4n := q1w qoy qvr [0,1,7,10,11,2]
def qsg := (qoy,q4n,6,qrk)
def qom (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d228b3ce30741124818d1050c2001 6 i.val)
theorem qhn : qvt qoy q4n qrk 6 := qvk qom qiz
def qr2 := 0x1c71c0
abbrev qm3 := qvp &&& qr2
abbrev q3v := q1w qr2 qvr [1,2,6,7,8,3]
def qns := (qr2,q3v,6,qm3)
def qng (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d655140f2cc28919214d1031d308e040214 6 i.val)
theorem qj2 : qvt qr2 q3v qm3 6 := qvk qng ql1
def qqm := 0x4d34c0
abbrev qm0 := qvp &&& qqm
abbrev q4a := q1w qqm qvr [1,2,6,7,10,3]
def qpg := (qqm,q4a,6,qm0)
def qnk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d55113ce3502c920c1ca1440c64d6081012 6 i.val)
theorem qiv : qvt qqm q4a qm0 6 := qvk qnk qiz
def qq2 := 0x596016
abbrev qqs := qvp &&& qq2
abbrev q4j := q1w qq2 qvr [0,2,7,8,10,3]
def qmj := (qq2,q4j,6,qqs)
def qu1 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d54913cc3942ca242416207184353143001 6 i.val)
theorem qhv : qvt qq2 q4j qqs 6 := qvk qu1 qiz
def qls := 0x8c08e3
abbrev qlz := qvp &&& qls
abbrev q4i := q1w qls qvr [0,1,6,7,11,3]
def qti := (qls,q4i,6,qlz)
def qrf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da65859551140f38b34c1872972484931050c2001 6 i.val)
theorem qlb : qvt qls q4i qlz 6 := qvk qrf ql1
def qm7 := 0xc71c40
abbrev qmh := qvp &&& qm7
abbrev q5h := q1w qm7 qvr [1,2,6,10,11,3]
def qlo := (qm7,q5h,6,qmh)
def qsl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585544cf38d4502481cc2ca1440c65d6081012 6 i.val)
theorem qk8 : qvt qm7 q5h qmh 6 := qvk qsl qiz
def qr9 := 0x13013013
abbrev qrl := qvp &&& qr9
abbrev q4o := q1w qr9 qvr [0,2,6,7,10,4]
def qs6 := (qr9,q4o,5,qrl)
def qpb (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75b6975955134913ce2ca25934120719c404143098300 6 i.val)
theorem qjm : qvt qr9 q4o qrl 5 := qvk qpb qla
def qln := 0x15555000
abbrev qp0 := qvp &&& qln
abbrev q3g := q1w qln qvr [2,3,6,8,10,4]
def qoe := (qln,q3g,5,qp0)
def qn8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75b65755344f34b28920719a3941440dc416081018312 6 i.val)
theorem qh6 : qvt qln q3g qp0 5 := qvk qn8 qla
def qox := 0x175d7
abbrev qp9 := qvp &&& qox
abbrev q3l := q1w qox qvr [0,1,6,7,8,10,2]
def qoa := (qox,q3l,7,qp9)
def qmn : List qw4 := [qst,qo5,qt9,qvh,qvm]
def q9w := q3k qmn.toArray 0x160b23b0d0e8b0582c 9 3 3
def qa2 : Array Nat := #[0x2a28108,0x514,0x1a2400,0x102,0x2c70,0x2a821c40,0x29414844,0xa42]
def qhr : Option qw3 := some ⟨[0,1,7,2,8,12,16,0,0,0,0,0,6,4,10,13,14,6,6,6,6,6,6,6],rfl⟩
def qfk := (0x70401410020401c0c030301c08050200c08070080802030000800,12)
def q5n := q1v q3l []
def qav := qx 0x72000005401084 0x707131d3c5041c619d4662194027 7 3 10 3 1
def qtj := qag 4 14 0x71c67019831d3c50c6500704270
def qo2 := q6p qox 12 (q9i q3l 0xf80e0007c00018307000f 0x9486259480000924b2205 12) 6 qtj
def qew := qis qox q3l 6 qtj
def qi5 := q1a qox qp9 qhr q9w 1 1 qa2 8 qew #[] qav qfk qo2
set_option maxHeartbeats 0 in
theorem qgu : qw qox qp9 qhr qmn q5n (fun t s => q5g 8 qew #[] (qav 0) t s.1 s.2.1) q3l 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qg0 : qgc 0 8 qi5 = true := by decide +kernel
theorem qfc : qgc 0 8 qi5 = true := qg0
theorem qgo : qvw qmn := q95 (q95 (q95 (q95 (q95 (qlc) qrb) qrz) qla) qik) ql1
set_option maxHeartbeats 0 in
theorem qkd : qvt qox q3l qp9 7 := qut (q8i (m:=qox) (g:=qp9) (w:=36)) qgo q60 qgu qfc
def qll := 0x33cf3
abbrev qnw := qvp &&& qll
abbrev q5e := q1w qll qvr [0,1,6,7,10,11,2]
def qol := (qll,q5e,8,qnw)
def qp8 : List qw4 := [qst,qre,qta,qsg,qv8,qv1]
def q82 := q3k qp8.toArray 0x2311901a0110990211198d1023acc011b118d1a62a621aab8ab111a2c62c62194111ae2ae215c5a3d131a2194ce2ce211aae2c996a1099015a990ca0d5ad10540b519508e032195b8a111195156aa111915e11d02bd630cc19dacc0d409e01ece211303309e0d6ca3 12 3 4
def qch : Array Nat := #[0x3b9c2e8abb8a6ee153b,0x4bb9386,0xeeae44e4,0x3229,0x145cee7233,0x196d7,0x692190c,0x3aeae40,0xa68466e333,0x557772385770d57703b,0x283aee6,0x15dd388733,0xe715dc6d371b3,0x64663,0x42ee6,0x3a88641cc,0x29326337333,0x77715d51dd4c1dd53b,0x7751c86,0x14ebb84,0x53aee38d3,0x1690aee776c373,0x147,0x62633,0xaee6,0xa2e60e8c,0xee5d44,0x6a4466e3333,0x2a3abbb8aee615773b,0xa3aee6,0x145cee8373,0x32ab7,0x291988c,0x1952673333,0x3badeecbb6a6373b34c6373b4d333,0x1dcbaaececcccd33,0x33b59ddb2ea66333,0x1828abbb8eaeee615773,0x6076e0d5155,0x76e25,0x35d320cd43,0x6614a6ee663,0x6a988eeb9deed46773334d077333,0x3b331ca5773b1973,0xccc3a63,0xcb71a54cc637753,0x1896dc9bb8d333,0x181455ddc75777315773,0x6e6e6a219a3,0x60a8a9db853,0x28db7,0x33054ae663,0x6614aee75deec657733305737333,0x336d10dd71bba673,0x35306e3,0x1db985299bb933,0xc4b6e4cddc4d333,0x660d29b9d773bb5b6f766664d7373b3,0x33065b3299b9d777,0x3065353,0x335b4cd77773119c,0x3330a65,0xc3537773bb3134decec64d373b,0xcd4dcc7,0x19,0x19cd46333,0x1a333,0x133,0x186ae37,0x1]
def qhi : Option qw3 := some ⟨[0,1,7,11,12,16,0,0,0,0,0,0,6,4,10,5,13,17,6,6,6,6,6,6],rfl⟩
def qdl := (0x2210068401410030400a1002040220c06830140c030300a0c0882c1a0b0502c0c0b0282c080b0881c1a070501c0c070201c2201068041401028040801050000c00028000800,31)
def q6t := q1v q5e []
def qbu := qx 0xd82000000d23000d01c46000c21000c01b84000b61000b41ae3000000aa20009c79a10000009819230000000008e28070000007c27a17810007610006a66816610000000000006030000000005275010000000004a30000003c73a1000381000361000341000286014 0x45c40c364043c4042640c003440640c4f4cc194c443344131cbf0403f0343d9343b034bcc40ba3403c0283a01c360103602838c40373343501c3292c9f00814c3833936319349d03612035300299e0082c0282c6342e9402d3282b0340592c2731404c38296368a036010352801d2601c8b008240402301c1f010960101f02821329933142001d1e0129a0111d0081701c160101831417029160081b3351a3141901d1501c1401213011120080d0340e92c0d011830081031d823140f0350c0340b012870110a008050100301005028030340832907314060350401202011010083e07f3907ea207db407baf07a91079340772f0769c075aa06fa506e8006d2a05f2505e8905d2203f1c03b110370902f0001f 12 5 12 7 1
def qm8 := qag 7 19 0x3102299a3fc4084c8108c71fb20400347e0fe024d1e8143a03476038e81f80620353346a050d8071a83b8093661258ca4d18014b007601280acca15b1a2c034560be018d9300ea63144e0389817800202301c4607e00ca4e80e9d0283e02474020e81d803352462848074918a160292c0105807090091201124010480dc018e8a0351525834044681a0a01214010280bc0194813140206a040a02809010340602204020080f80
def qph := q6p qll 31 (q9i q5e 0x1ffc00000007e0007e00000000007fe007c0003c007ff00000001ff 0x18630c60228c509112424a594108210020841010c3186260610c233 31) 7 qm8
def qfr := qis qll q5e 7 qm8
def q9s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d228b3ce18741124830d1050c2001 6 i.val)
def q20 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d228b3ce18741124830d1050c2001 6 i.val)
def q81 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffcc30c, 0), (0x11, 1), (0x880, 5), (0x440, 7)], [(0x22, 1), (0x11000, 5), (0x22000, 7)])],q9s,q20)]
def qks := ql4 q81
set_option maxHeartbeats 0 in
theorem qip : qab qll qnw 36 qks := q1x (by decide +kernel)
def qgd := q1a qll qnw qhi q82 2 3 qch 70 qfr qks qbu qdl qph
set_option maxHeartbeats 0 in
theorem qgp : qw qll qnw qhi qp8 q6t (fun t s => q5g 70 qfr qks (qbu 0) t s.1 s.2.1) q5e 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfd : qgc 0 16 qgd = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qau : qgc 16 16 qgd = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qa6 : qgc 32 16 qgd = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qb4 : qgc 48 16 qgd = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qda : qgc 64 6 qgd = true := by decide +kernel
theorem q8l : qgc 0 70 qgd = true := (@q21 0 32 38 qgd (@q21 0 16 16 qgd qfd qau) (@q21 32 16 22 qgd qa6 (@q21 48 16 6 qgd qb4 qda)))
theorem qf0 : qgc 0 70 qgd = true := q8l
theorem qi4 : qvw qp8 := q95 (q95 (q95 (q95 (q95 (q95 (qlc) qrj) qt8) qhn) qiz) qin) ql1
set_option maxHeartbeats 0 in
theorem qi8 : qvt qll q5e qnw 8 := qut qip qi4 q60 qgp qf0
def qmb := 0x1c71c7
abbrev qos := qvp &&& qmb
abbrev q3f := q1w qmb qvr [0,1,2,6,7,8,3]
def qs4 := (qmb,q3f,7,qos)
def qo1 : List qw4 := [qns,qt9]
def q8n := q3k qo1.toArray 0x88228a002a 2 2 1
def qb6 : Array Nat := #[0x1bf7efff,0xf,0x36ff,0,0,0,0,0,0xf,0x1bffff,0,0xf,0x6ff7efff,0,0x1feff,0,0,0x1efdefff,0,0x1bff]
def qjh : Option qw3 := some ⟨[0,12,1,7,2,8,18,20,0,0,0,0,6,13,14,19,6,6,6,6,6,6,6,6],rfl⟩
def qec := (0x2614070502612030481c0c068300c0c030200c07070082601068040c00,13)
def q7d := q1v q3f []
def qd9 := qx 0xb1000000009489817200006900005a4a002504 0x12934418d4f31e380a0d01a180a0401028ca8301c1d890531a1007863290cca0b635258d0831e080a0101a4c1f91076301b8005e 8 3 12 5 1
def qnm := qag 5 17 0x7e049a481d80c6ad31e681434069a0dc06350995298d0263c162439948cc68803c432818140406820bc0
def qrw := q6p qmb 13 (q9i q3f 0x78030500163e0870006000f 0x5011211486138a6284e2000 13) 6 qnm
def qfo := qis qmb q3f 6 qnm
def qhj := q1a qmb qos qjh q8n 0 0 qb6 20 qfo #[] qd9 qec qrw
set_option maxHeartbeats 0 in
theorem qib : qw qmb qos qjh qo1 q7d (fun t s => q5g 20 qfo #[] (qd9 0) t s.1 s.2.1) q3f 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfj : qgc 0 16 qhj = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qcp : qgc 16 4 qhj = true := by decide +kernel
theorem q9r : qgc 0 20 qhj = true := (@q21 0 16 4 qhj qfj qcp)
theorem qds : qgc 0 20 qhj = true := q9r
theorem qid : qvw qo1 := q95 (q95 (qlc) qla) qj2
set_option maxHeartbeats 0 in
theorem qkv : qvt qmb q3f qos 7 := qut (q8i (m:=qmb) (g:=qos) (w:=36)) qid q60 qib qds
def qrs := 0x3cf3c0
abbrev qpo := qvp &&& qrs
abbrev q3a := q1w qrs qvr [1,2,6,7,8,9,3]
def qnn := (qrs,q3a,7,qpo)
def qtg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d64502ca1471091880cd08f30e053015494 6 i.val)
theorem qke : qvt qrs q3a qpo 7 := qvk qtg qkd
def qt5 := 0x5d7017
abbrev qlu := qvp &&& qt5
abbrev q3u := q1w qt5 qvr [0,2,6,7,8,10,3]
def qmp := (qt5,q3u,7,qlu)
def qpr : List qw4 := [qmj]
def qiy : Option qw3 := some ⟨[0,12,1,2,16,18,20,0,0,0,0,0,13,14,4,19,22,13,13,13,13,13,13,13],rfl⟩
def qeu := (0x2c14098501c140b04826120b0401c10068400810070301a0c070082601068040800,15)
def q7c := q1v q3u []
def qaj := qx 0x82000007201184 0x3e341b28233513250828407b307a2879003b 7 3 11 4 1
def qsx := qag 4 15 0x7b0c68e1e803c833516506c94414083b0
def qry := q6p qt5 15 (q9i q3u 0x1f0001e07008000c30c41f8000f 0x1b8125209128492c00008dd0041 15) 6 qsx
def qel := qis qt5 q3u 6 qsx
def qgi := q1a qt5 qlu qiy (fun _ => []) 0 0 #[] 9 qel #[] qaj qeu qry
set_option maxHeartbeats 0 in
theorem qjb : qw qt5 qlu qiy qpr q7c (fun t s => q5g 9 qel #[] (qaj 0) t s.1 s.2.1) q3u 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qf5 : qgc 0 9 qgi = true := by decide +kernel
theorem qde : qgc 0 9 qgi = true := qf5
theorem qk4 : qvw qpr := q95 (qlc) qhv
set_option maxHeartbeats 0 in
theorem qhm : qvt qt5 q3u qlu 7 := qut (q8i (m:=qt5) (g:=qlu) (w:=36)) qk4 (fun _ _ h => False.elim (List.not_mem_nil h)) qjb qde
def qmt := 0x5d75c0
abbrev qt7 := qvp &&& qmt
abbrev q5b := q1w qmt qvr [1,2,6,7,8,10,3]
def qrh := (qmt,q5b,8,qt7)
def qps (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d544f2c935014438c1ca0c22064d6040512 6 i.val)
theorem qjp : qvt qmt q5b qt7 8 := qvk qps qi8
def qmz := 0xac0aeb
abbrev qp7 := qvp &&& qmz
abbrev q3h := q1w qmz qvr [0,1,6,7,9,11,3]
def qo7 := (qmz,q3h,7,qp7)
def qqd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585944503ce34b309187297215493105083001 6 i.val)
theorem qh1 : qvt qmz q3h qp7 7 := qvk qqd qkd
def qma := 0xb6db40
abbrev qtu := qvp &&& qma
abbrev q5l := q1w qma qvr [1,2,6,8,9,11,3]
def qqu := (qma,q5l,7,qtu)
def qlg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da65859340d28714b1091880d108f30e057015494 6 i.val)
theorem qif : qvt qma q5l qtu 7 := qvk qlg qkd
def qqn := 0xcf3cc0
abbrev qly := qvp &&& qqn
abbrev q3z := q1w qqn qvr [1,2,6,7,10,11,3]
def qlf := (qqn,q3z,7,qly)
def qrv : List qw4 := [qpg,qlo,qv1,qui]
def q7q := q3k qrv.toArray 0x1188c46230e330466311c2c461c 9 3 3
def qc2 : Array Nat := #[0x200344,0x5226,0x78,0x248,0xe498,0x1002d0,0x7406,0x28,0x2508150,0x5050,0x910a82a0,0x88a0]
def qgs : Option qw3 := some ⟨[12,7,16,11,18,12,12,12,12,12,12,12,6,13,10,17,19,22,23,6,6,6,6,6],rfl⟩
def qdc := (0xb8482c12030482c10088401410068300c0c0b82c220b0302c1407,12)
def q6w := q1v q3z []
def qc9 := qx 0xc202c80012a08000e5184 0xb9344b141d880c63c231c1194118a46c40131e502ba0158a0aa0017 7 3 12 4 1
def qn1 := qag 4 16 0x934b057062890560620631e6055062916201328231e10170
def qpu := q6p qqn 12 (q9i q3z 0xe0000e1c0001e301f000f 0xd0888c5410202120a4253 12) 6 qn1
def qdz := qis qqn q3z 6 qn1
def ql6 := q1a qqn qly qgs q7q 1 1 qc2 12 qdz #[] qc9 qdc qpu
set_option maxHeartbeats 0 in
theorem qhz : qw qqn qly qgs qrv q6w (fun t s => q5g 12 qdz #[] (qc9 0) t s.1 s.2.1) q3z 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfp : qgc 0 12 ql6 = true := by decide +kernel
theorem qeq : qgc 0 12 ql6 = true := qfp
theorem qkw : qvw qrv := q95 (q95 (q95 (q95 (qlc) qtv) qrj) qk8) qiv
set_option maxHeartbeats 0 in
theorem qjw : qvt qqn q3z qly 7 := qut (q8i (m:=qqn) (g:=qly) (w:=36)) qkw q60 qhz qeq
def qp2 := 0x130134d3
abbrev qm5 := qvp &&& qp2
abbrev q4t := q1w qp2 qvr [0,1,2,6,7,10,4]
def qm9 := (qp2,q4t,7,qm5)
def qmw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75b6975955134913ce2c725934120a15c4040c6098300 6 i.val)
theorem qi1 : qvt qp2 q4t qm5 7 := qvk qmw qkd
def qth := 0x15015555
abbrev qqq := qvp &&& qth
abbrev q3x := q1w qth qvr [0,1,2,6,8,10,4]
def qq0 := (qth,q3x,7,qqq)
def qq6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75b6575955134913cd2c825a3821ca15c4040c6058300 6 i.val)
theorem qju : qvt qth q3x qqq 7 := qvk qq6 qkd
def qnh := 0x16596016
abbrev qss := qvp &&& qnh
abbrev q5k := q1w qnh qvr [0,2,3,7,8,10,4]
def qp5 := (qnh,q5k,7,qss)
def qlk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75b61755265344f34169430b3827162894042071850c0 6 i.val)
theorem qkl : qvt qnh q5k qss 7 := qvk qlk qjw
def qs9 := 0x16596580
abbrev qs1 := qvp &&& qs9
abbrev q52 := q1w qs9 qvr [1,2,3,7,8,10,4]
def qml := (qs9,q52,7,qs1)
def qqx (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75b61755265344f34769430b38871624640a1440c2040 6 i.val)
theorem qk9 : qvt qs9 q52 qs1 7 := qvk qqx qjw
def qrd := 0x175c05c0
abbrev qse := qvp &&& qrd
abbrev q3r := q1w qrd qvr [1,3,6,7,8,10,4]
def qs5 := (qrd,q3r,8,qse)
def qm4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75b5d54503ce34c2c965c1446981ca0c22064d6040512 6 i.val)
theorem qk3 : qvt qrd q3r qse 8 := qvk qm4 qi8
def qlt := 0x34d34d00
abbrev qmu := qvp &&& qlt
abbrev q38 := q1w qlt qvr [1,2,3,8,10,11,4]
def qpi := (qlt,q38,7,qmu)
def qpa (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de6d96154d27573cd44b6943093887161c640a1440c2040 6 i.val)
theorem ql2 : qvt qlt q38 qmu 7 := qvk qpa qjw
def qt0 := 0x37df7
abbrev qnq := qvp &&& qt0
abbrev q48 := q1w qt0 qvr [0,1,6,7,8,10,11,2]
def q6b := q1v q48 []
theorem qgl : qvt qt0 q48 qnq 8 := qqa q6b qi8
def qlh := 0x3df7d
abbrev qnf := qvp &&& qlh
abbrev q54 := q1w qlh qvr [0,1,6,8,9,10,11,2]
def qq1 := (qlh,q54,8,qnf)
def qpw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d65544d228b3491884111cf30e105043002 6 i.val)
theorem qit : qvt qlh q54 qnf 8 := qvk qpw qgl
def qnj := 0x5d75d7
abbrev qny := qvp &&& qnj
abbrev q45 := q1w qnj qvr [0,1,2,6,7,8,10,3]
def qqw := (qnj,q45,9,qny)
def qnb : List qw4 := [qrh,qoa,qs4,qmp,qst,qo5,qmj,qvh,qv8,qvm]
def q7y := q3k qnb.toArray 0x56745367063750008500082a8654a637509a6509675007368637508a7508a35000a50073583567463750453641536094560946505463046350016509365941560936594365009680096800689046350285708a7503a750135700087085370005a0035a0017308327081370083a083570a8790087900978003750063a0036a0a376013670a84318637083670063a0063a083270083a008a30003a086a3068370083a0083a0837600768007680067802376015679175600765005670965a0a6750065a007690067900675 20 4 5
def qck : Array Nat := #[0xeee42baa0eea9885d5555,0x3ba5d40866,0x14ebb8,0x28bb84e0b8,0x162c2c3bb91dcd295d555,0x145dc35ae,0x3baea98e8,0x14c98c533977377,0x1d481dbaf77,0xeeba9c88ceedd0c,0x39dc2ce04ba2a3b8a98ae89555,0x7725d404866,0x253aee0,0xc15c06,0x73b8774c4baaa3b9d953,0x15c984,0x29d3,0x5b4c86ee3,0x443513343b73,0x9993,0x1a8373,0xa6e0,0x4ce74e2763,0x570bb84e0b8,0x53aee5c,0x2eeab9a709b8d39dd8c,0x2bbb991e4eec,0x19631a37735,0xeeaba9c898eedd0c,0x5bb9dc1c1aee1aaba255,0xea75074,0x2bb981718,0x1cee0704ba2a3b8a98ae89555,0x1c774ba80866,0x738e94,0x384a2c6,0xaaebbabb8c1c0aee7683,0x5734c4,0x574c963,0x14b9ce2763,0x30695cd3,0x3ba9d4720e8,0x1928868,0xeea6e990e68dc9dd8c,0x1a60c6668c,0xeeaea7218eedd0c,0xc050ba762b9ae27755d,0xcce7396ccd3,0x1431af651dc,0x94080ae3bb8a3b996b68777bbbb,0xa2173b80066,0x3b9750,0xe1406,0x3981605b150fdc53,0xeb33025,0x16e6a89e3,0xe04a3b3,0xcc25733,0x5442e775b67b,0x1682d9d7,0x3302519339dd9377,0x1311a76377,0xb575dc9c31ddbee3fb,0x1ddd2843ba86eeeb68bbbb,0x39c380f6bb274da8cdd69a65d4ad55f35,0xb76bb6eeb6731ab382666fe33,0xa20b8cc6633,0x61a33333,0x6a6747346e66666b3,0x338dc66974ced33,0xee374c1ecedb2eada8cfced33,0x51ae62306663,0x330874ee5352ea3b334d3,0x19b998e2533b333,0x3fb8e0f6bb19baccba9b55,0x6a7ebb9b9993ac,0x198ccccd,0x198ccd3,0x6e731c1ed76666633574ad35,0xb75d575b2e433318ece43cc,0x375cd5d4b90ccd1999c90c]
def qkh : Option qw3 := some ⟨[0,12,1,7,2,8,16,18,20,0,0,0,6,13,14,4,10,19,22,6,6,6,6,6],rfl⟩
def qdp := (0xb0502614070501414030502c12098481c12030482c10070401a10050400c1002040260c070301a0c030302c08098201c08050200c080981c1a070501c0c07070082601068040801030000800,34)
def q65 := q1v q45 []
def qb9 := qx 0x391000e04000006f1d8600358800d43a4400000d0394ee4d93ae4002b0800a8400000000001410000009c52180000086b04800401000f8800000000001d2000000e0993311602a993980000094920a22422000000003a8000001c13080000016220c388000d1000000590000002842a805 0x4b31c45028490344401c4301c4bc40470284201c4934047010430104393445c40443404201050f4c4fc4c4e64c4d3354c3294a31c4804046034410283d3293b3143401237034330103d9403b63436028399353892c370353600834940330403f9403e3413c3353a314350343201230c382c3292a3142f0362301226028220102cc402a9342501c2863527620260352500823c40220402ec402d3412b32929314240282101215028130101fc381e3361b31d183141201c0d0121a328110280c0101b6401a34010010183340f01c143341592c143141302a10008100281662012334110350f0080d6400c0401d6401c34119329173140e0280b0120831c0201008340063350531402040093410731d0431c0331401012400fe310f6200ee0a0de000be 11 4 12 7 1
def qot := qag 7 19 0x7a641c4c82c9904cd60994c1c409663904d024820410108e0690710211a04293486021080a2087f0094064682ca501e99ab263476628ca4d5b496360356c010d80d194a03304066024c83d8061c2f0365f88084d050e202c32943268a8c510b1aa56204a06a94021281421c404408088049087700c383c66c7990059a08b6403468068ca4599a1831416c403e4b0998a1302a266683c0d47814100081e0502d90060200c012161bc00d0409a00831d0266a14c50298e013140208008048085f00
def qp3 := q6p qnj 34 (q9i q45 0xff800000001f80000f8001f080000003dc0781e000c01ff800000001ff000000003f 0xc64118842512848852120840810845231808842110884c31128188c2330800080005 34) 8 qot
def qfa := qis qnj q45 8 qot
def qh7 := q1a qnj qny qkh q7y 2 3 qck 81 qfa #[] qb9 qdp qp3
set_option maxHeartbeats 0 in
theorem ql8 : qw qnj qny qkh qnb q65 (fun t s => q5g 81 qfa #[] (qb9 0) t s.1 s.2.1) q45 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qe6 : qgc 0 16 qh7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qci : qgc 16 16 qh7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qac : qgc 32 16 qh7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qba : qgc 48 16 qh7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qa8 : qgc 64 16 qh7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qar : qgc 80 1 qh7 = true := by decide +kernel
theorem q97 : qgc 0 81 qh7 = true := (@q21 0 48 33 qh7 (@q21 0 16 32 qh7 qe6 (@q21 16 16 16 qh7 qci qac)) (@q21 48 16 17 qh7 qba (@q21 64 16 1 qh7 qa8 qar)))
theorem qf3 : qgc 0 81 qh7 = true := q97
theorem qix : qvw qnb := q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (qlc) qrb) qt8) qrz) qhv) qik) ql1) qhm) qkv) qkd) qjp
set_option maxHeartbeats 0 in
theorem qji : qvt qnj q45 qny 9 := qut (q8i (m:=qnj) (g:=qny) (w:=36)) qix q60 ql8 qf3
def qto := 0xaebaeb
abbrev qpe := qvp &&& qto
abbrev q4y := q1w qto qvr [0,1,2,6,7,9,11,3]
def q69 := q1v q4y []
theorem qgf : qvt qto q4y qpe 7 := qqa q69 qh1
def qtz := 0xcf3cf3
abbrev qtx := qvp &&& qtz
abbrev q5a := q1w qtz qvr [0,1,2,6,7,10,11,3]
def qn4 := (qtz,q5a,9,qtx)
def qo9 : List qw4 := [qol,qlf,qpg,qti,qlo,qv8,qv1,qui]
def q7p := q3k qo9.toArray 0x75430005300543063540654300073000450004308543000620000400000000350035400354006830685300543068430008386534003540054300453065380035408543005460053861435005460135400543075340073407543007430072400073007430001400734006240074305473007430073400647000780003800874087430873402734068430007408746000380084300714007460013400043074530057307435007530065306543064530015306453015430065304576005760645300153000730075300635063540035400635064570065700035004350007500537854730065300753065130075604513641350075600135004532734500745073540275400724000750074500754006420074543275027450075400547000780005800058000740075400078008740872400758000680087500008000580087400457000780005800854007540857405734008750087408624007380047500754007540057401754004570015400254 20 4 5
def qap : Array Nat := #[0x1514c1002998625575155,0x51a66462a6ee2633,0xeeae402,0x3198ddcc54d6,0x31999cc353,0x146a98d332318333773,0x54cc6e63733,0x138ccd3,0x473,0xb1a673,0x637319999333,0x1ccccd33,0x2a3b5318c3773,0xed8c353,0x5d4cc8c33773,0x3aaa6a9820194cc3,0x49a6646,0x23333,0xc91c06,0x1b99998d4c633,0xa533046,0x66333,0x1a719998cccd33,0x30cccd3,0x18663198dd333,0x26b3373,0x398cd33,0x6332,0x1374433773,0xd1998c63353,0x933230c6,0x251a6646018,0x2633306,0x2bba71203200c,0x63331bb986332a9935,0x1446698cd373347b318c,0x59e3334cc5ccc,0x17330c,0x2a66b9a18c,0x186306e999895555,0xa6b990c,0xcccd3330cc,0x337199335,0xa20ddcd2bd935,0x770cc630eeccaa6935,0x29a9bb9988c,0x770cd26a66d9997e68c,0x1514c2a6ee299998000,0x51319a33746eee3333,0x53aee0,0xa234f6f3,0x3b8dccce68eecd6cd,0x29d770,0x3b8ce6d5,0x518c69993333333773,0x1498c3733,0x7b876633353,0x74ccc3,0x6663353,0x5041aa0ddd43333,0x23319a333,0xe9006,0x2d20e,0x10d1b9a333,0x1390d3333,0xea65633,0x48cc33733,0x99933773,0x6633353,0x298d3326660dc,0xe2d9306,0x772ea00c10c,0x772ea2c12c,0x29326ee64ccc198c,0x49dd46e66660ec,0x2a3ab98a7666000,0x5263733,0x3896cc0c,0x1dce65d6d33068c,0x1498d3373330630c,0x14cc99bb9818c,0x5dd4cd333bb34318c,0x1c666a6618c,0xbba999a677666198c,0x1514c4aaa8a99a981020,0x144c668651bb8c33,0x29d770,0x18c668ce3,0x1741462775774573353,0x1488686,0xa2e586,0x188cd18633,0x53b99ccdb33,0x176d2106773,0x1451a633431ac6333773,0x28ecce8cd733,0xc633719a333,0xa44c6686430,0x4c31998c,0x1dd5c810ce40c,0x1863337718633346935,0x28d31a666b999d318c,0x161b99a64ccc,0x9ccccc,0xcdc66335,0x6060cdd0666a1555,0xcc3319a63,0x4d74c34c,0x63334cccccc,0xcdc68d35,0xa9535dcc3a8c,0x3b866535336cd6668c,0x4c1bb999935,0x770ccc31aeccd1935,0x151d5ddc2aaea8abba982020,0x1dc74ae273761a33,0x29d770,0x1343ee747b7,0x445cee8e40,0x29d7710c40c,0x63bbbba555754b25956,0x771baab82,0x57735ae20,0xca9dd715ccc638c,0x29d771a6e664aba9aa4d734ccc20188c,0x771d2ba4d4dc24c319a633,0x9aeee99f9ab38c,0x31998cd3,0x146e674dccd3b33,0x18ce38cce664ae9a98cccd333,0x6649cdd33333b3,0x698d4cc66666337333,0x77254a68d33704618c66333,0x3a699b9186333,0x4633333,0,0,0x1a666633,0x199ddc666e6655d354306b4,0x198ccc6669860c,0x333330698ccc60c,0x2666663,0x53aee4d5d334d3b31218c,0xee398373198cdc76666ea54d35,0xee37332e9a8d333068c,0xa34cc6660cc,0x1aa6eaee6a6e67699b99999018c]
def qkt : Option qw3 := some ⟨[0,12,1,7,16,11,18,0,0,0,0,0,6,13,4,10,5,17,19,22,23,6,6,6],rfl⟩
def qe1 := (0x2c12098480c12020482c10088401a10050400c10028400810088301a0c030300a0c0b82c220b0502c0c0b0282c080b0981c1a070501c0c07098042201068041401028040801088000c00028000800,35)
def q7k := q1v q5a []
def qd4 := qx 0xf91f81f62f33f21000000f11ee3000000ed1000ec1eb1000000e92e81000e71e52dabd91000000d72d61000000000d42cf5cd2cc1c93c81000c71000000bf8be1000bd1ba3b91b72000b52000000b32000000000000000ae5000000ac2a1b9f29e19b39a19829620000009249119018e28c20008a28910000000000000000000000007fa7e10007d10007a300000078200000076267f6346125d45b25a15825714f84c34b14924544324124013e23d13b23a10000000003373213020002f10000000002e124a2132011e21d11b21a100019117213400000000010305b005 0x1186688603448b1421410116668830344000e2080d0fe0208c340459941f8071106808631c4299820cca1046387f0283f80e200ca0fc0689264c4831e23d8d11cc508d34d451a0224cd50e64a8404c408201f40a0ea0207a92c3c8151d0040ea0687401c3d99a9e0cd0ee63a76314398091c24d0d0c8067634384a01b1900ccc506b63433b1a1b70e0d0c6a6c62935b10188c50d406c6001e2b80919d8a0cec68689403331a17c070b60505a0282b008188cd0b2038603402f98e175880b863c5b0352d008964020aec805601c38ca09be4d4dd2586964032b15190d04c663a613142f0151600a0aa024529341d0200e40d0a5280440401c01410c0d0840803701c208200d40709ac40463142600f0c8048800683f0401f0200d00407a080310102318e0f00d072c683a6352231490d8808463c4131d2018a0fc0747c0243d0111e0040e58a072c683a9401c31a0dcc706a65034010193140c4070a7282519352849613d8a89cc524b62825310124ca49063c4731d2298a0ec1006c0543301e180090b64d052c6824628070200958a01a0682d9401331a07410018050286280e01a0680a04ac500b0340c8140aa4b052c6a2662914310080c50300680a01e020090958d02e0680901c040140958a00e06826934123200581000c03813040018080481000402011028101940400d0366500d6340b994064c70372581a6200599485cc74326281502a08804020ca02ec50073340a80e0440703d8700e6350eb14871880306501631e0a01b04c0a4240221000806b1402cca00e6380831c06b1a024ca0106380b63404994020ca010638096280399a03a50018c680a3340318e0118d0060680201c174a08b24d4572582763411b15088cd44263a1f314078200140a8020247c07f3903b9501bc5e0be0003f 12 4 12 8 1
def qo8 := qag 8 20 0x64c7d6289163c7d6347d6287d34d7d3408b3288b3407d3357d340883257d31c863308504c7d3288231c820407d3287e01c7f0347e0287d07f003357392c7902a793347331d73314730347401c74012730770094155940709355592c55c386a6296a6206a0366a6405594066634676346662a553415531d5533462314553405f31c5f02a556205931e59035590115900859028556405601c560125506f0094130940529353092c3062a30629306204c01e4c62830620303293031e3031d3031c46314306293c6203c31e3c31d3c3143c01d3c0123c0113c0083c0403094037634396343731c3702a30328340103401e306283101c310123005f00941019402d9350192c0192c2863528620286340193424628256402462a013350131d013282031401c3810629106201092c196201931419328106281731e1001c1503610029100111001c110081004001940066340d634066340b334066280731c083340731c0602a01634020340201c020120103f00
def qms := q6p qtz 35 (q9i q5a 0xf000000000003f00003f800000000003ff0f01e0001e1ffc000000007fe000000003ff 0xc8010440008a7204aa64812428a104032802084208080c31046208611862208310c033 35) 8 qo8
def qff := qis qtz q5a 8 qo8
def qha := q1a qtz qtx qkt q7p 2 3 qap 147 qff #[] qd4 qe1 qms
set_option maxHeartbeats 0 in
theorem qhl : qw qtz qtx qkt qo9 q7k (fun t s => q5g 147 qff #[] (qd4 0) t s.1 s.2.1) q5a 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qes : qgc 0 16 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qbe : qgc 16 16 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qb7 : qgc 32 16 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qcy : qgc 48 16 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qbd : qgc 64 16 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qd7 : qgc 80 16 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qcn : qgc 96 16 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q9p : qgc 112 16 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q8b : qgc 128 16 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q9a : qgc 144 3 qha = true := by decide +kernel
theorem q92 : qgc 0 147 qha = true := (@q21 0 80 67 qha (@q21 0 32 48 qha (@q21 0 16 16 qha qes qbe) (@q21 32 16 32 qha qb7 (@q21 48 16 16 qha qcy qbd))) (@q21 80 32 35 qha (@q21 80 16 16 qha qd7 qcn) (@q21 112 16 19 qha q9p (@q21 128 16 3 qha q8b q9a))))
theorem qex : qgc 0 147 qha = true := q92
theorem qie : qvw qo9 := q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (qlc) qtv) qrj) qt8) qk8) qlb) qiv) qjw) qi8
set_option maxHeartbeats 0 in
theorem qjl : qvt qtz q5a qtx 9 := qut (q8i (m:=qtz) (g:=qtx) (w:=36)) qie q60 qhl qex
def qr1 := 0x175d7017
abbrev qo3 := qvp &&& qr1
abbrev q3c := q1w qr1 qvr [0,2,3,6,7,8,10,4]
def qts := (qr1,q3c,8,qo3)
def qmq : List qw4 := [qmp,qp5,qrt,qs6,qoe,quf]
def q9l := q3k qmq.toArray 0xce5ce50eece5 12 3 4
def q9y : Array Nat := #[0x1aeaac42aa14008,0x71ca5,0x6eb644999a89988c,0x6eda244]
def qj8 : Option qw3 := some ⟨[0,12,18,1,2,20,16,24,28,0,0,0,13,19,14,4,22,25,26,13,13,13,13,13],rfl⟩
def qdb := (0xd070321c0b070081c0d06032180d0502614070502c12098480810070301a0c0d0083201098040800,18)
def q6a := q1v q3c []
def qcg := qx 0x68122 0x668070e103b8075 5 2 12 2 1
def qn3 := qag 3 15 0x34060ee30e083a8
def qpf := q6p qr1 18 (q9i q3c 0xfc003c0400382000060c6c40f80001c0000f 0xce030c1418a8a11496000008582008c04041 18) 7 qn3
def qf7 := qis qr1 q3c 7 qn3
def qkj := q1a qr1 qo3 qj8 q9l 2 3 q9y 4 qf7 #[] qcg qdb qpf
set_option maxHeartbeats 0 in
theorem qku : qw qr1 qo3 qj8 qmq q6a (fun t s => q5g 4 qf7 #[] (qcg 0) t s.1 s.2.1) q3c 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qg8 : qgc 0 4 qkj = true := by decide +kernel
theorem qey : qgc 0 4 qkj = true := qg8
theorem qk5 : qvw qmq := q95 (q95 (q95 (q95 (q95 (q95 (qlc) qou) qh6) qjm) qi2) qkl) qhm
set_option maxHeartbeats 0 in
theorem qj4 : qvt qr1 q3c qo3 8 := qut (q8i (m:=qr1) (g:=qo3) (w:=36)) qk5 q60 qku qey
def qoc := 0x2b02baeb
abbrev qmd := qvp &&& qoc
abbrev q3i := q1w qoc qvr [0,1,2,6,7,9,11,4]
def qnp := (qoc,q3i,7,qmd)
def qm2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de71a5d65547536d26584503ce34c2ca2481c61440c2040 6 i.val)
theorem qia : qvt qoc q3i qmd 7 := qvk qm2 qgf
def qnt := 0x5c05d75c0
abbrev qmg := qvp &&& qnt
abbrev q3j := q1w qnt qvr [1,2,3,6,7,8,10,5]
def qon := (qnt,q3j,9,qmg)
def qmy (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e175c6da6585d544f7e22c981e35014438c1ca0c22064d6040512 6 i.val)
theorem qh0 : qvt qnt q3j qmg 9 := qvk qmy qjl
def qlq := 0xd40d75d40
abbrev qrp := qvp &&& qlq
abbrev q59 := q1w qlq qvr [1,2,3,6,8,10,11,5]
def qq9 := (qlq,q59,9,qrp)
def qlm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x85f75c6da6585533cd8e224781e45014438c2ca0c22065d6040512 6 i.val)
theorem qhq : qvt qlq q59 qrp 9 := qvk qlm qjl
def qow := 0xbefbef
abbrev qt1 := qvp &&& qow
abbrev q58 := q1w qow qvr [0,1,2,6,7,8,9,11,3]
def qmv := (qow,q58,9,qt1)
def qq7 : List qw4 := [qs4,qnn,qo7,qqu]
def qhk : Option qw3 := some ⟨[0,12,1,7,2,8,3,15,11,18,20,21,6,13,14,9,5,17,19,23,6,6,6,6],rfl⟩
def qdw := (0x0,0)
def q7j := q1v q58 []
def qd6 := qx 0x0 0x0 2 1 1 1 1
def qsw : Nat → Nat × Nat := fun _ => (0,0)
def qsh := q6p qow 0 (q9i q58 0x0 0x0 0) 8 qsw
def qek := qis qow q58 8 qsw
def qjs := q1a qow qt1 qhk (fun _ => []) 0 0 #[] 0 qek #[] qd6 qdw qsh
set_option maxHeartbeats 0 in
theorem qhh : qw qow qt1 qhk qq7 q7j (fun t s => q5g 0 qek #[] (qd6 0) t s.1 s.2.1) q58 8 = true := by decide +kernel
theorem qf4 : qgc 0 0 qjs = true := rfl
theorem qgm : qvw qq7 := q95 (q95 (q95 (q95 (qlc) qif) qh1) qke) qkv
set_option maxHeartbeats 0 in
theorem qj1 : qvt qow q58 qt1 9 := qut (q8i (m:=qow) (g:=qt1) (w:=36)) qgm (fun _ _ h => False.elim (List.not_mem_nil h)) qhh qf4
def qn9 := 0xdf7df7
abbrev qnr := qvp &&& qn9
abbrev q37 := q1w qn9 qvr [0,1,2,6,7,8,10,11,3]
def qoh := (qn9,q37,10,qnr)
def qpp : List qw4 := [qqw,qn4]
def qjy : Option qw3 := some ⟨[0,12,1,7,2,8,16,11,18,20,0,0,6,13,14,4,10,5,17,19,22,23,6,6],rfl⟩
def qez := (0x0,0)
def q5s := q1v q37 []
def qal := qx 0x0 0x0 2 1 1 1 1
def qo6 : Nat → Nat × Nat := fun _ => (0,0)
def qqv := q6p qn9 0 (q9i q37 0x0 0x0 0) 9 qo6
def qe8 := qis qn9 q37 9 qo6
def qjz := q1a qn9 qnr qjy (fun _ => []) 0 0 #[] 0 qe8 #[] qal qez qqv
set_option maxHeartbeats 0 in
theorem qja : qw qn9 qnr qjy qpp q5s (fun t s => q5g 0 qe8 #[] (qal 0) t s.1 s.2.1) q37 9 = true := by decide +kernel
theorem qdo : qgc 0 0 qjz = true := rfl
theorem qj6 : qvw qpp := q95 (q95 (qlc) qjl) qji
set_option maxHeartbeats 0 in
theorem qh9 : qvt qn9 q37 qnr 10 := qut (q8i (m:=qn9) (g:=qnr) (w:=36)) qj6 (fun _ _ h => False.elim (List.not_mem_nil h)) qja qdo
def qr5 := 0xefbefb
abbrev qtb := qvp &&& qr5
abbrev q39 := q1w qr5 qvr [0,1,2,6,7,9,10,11,3]
def qsr := (qr5,q39,9,qtb)
def q5y := q1v q39 []
theorem qky : qvt qr5 q39 qtb 9 := qqa q5y qjl
def qov := 0xfbefbe
abbrev qp1 := qvp &&& qov
abbrev q3o := q1w qov qvr [0,1,2,7,8,9,10,11,3]
def qr6 := (qov,q3o,10,qp1)
def qsc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c6da6585d64944d545030e34f2ca1881c9144002043 6 i.val)
theorem qhs : qvt qov q3o qp1 10 := qvk qsc qh9
def qte := 0x175d75d7
abbrev qu0 := qvp &&& qte
abbrev q47 := q1w qte qvr [0,1,2,3,6,7,8,10,4]
def qt6 := (qte,q47,10,qu0)
def qmm : List qw4 := [qqw,qrh,qs5,qts,qs4,qm9,qq0,qml,qmj,qrt,quf]
def q96 := q3k qmm.toArray 0x5a2b65ab487000002b005a274a56478b0000a2b000072b000072b000097b000a97ba56478b0000a8b000008b65a748b56a478bba564786a4527b000526a0000a2b000052b0056427000052b000526a000b62a07546b8000008b000b68a005468b000546800b752a000052b000002b06a45870005b2a000002b005748b000078b000002b000002b00547b8000097b098574b000087b009547b0059487000b78a000008b0054a870005478006478b0006487 28 4 7
def qai : Array Nat := #[0x2d658568a8041ce27439cea2a29d5,0x3ce39cf4e887162de39d4ad5,0x5aa842aa894e74e8a739c00438,0x7872aaa07291673acea2ceb,0xaa010000,0x1494eb0539670038,0x3c00758e3ab3a92a9d5,0x2c28d6a8de3248e4e39c387,0x103a70,0x1d601deb3cd55,0x4e00,0x1277a9cea9ceab4eb55a0058,0x515,0x25,0xe07031c002a45,0xb7805acb0ce39ce7551a75,0xa215,0xb381c00a4a15,0x39d399ce781ce3c2de759deb78b7ad55552ad5,0x5115,0xe00000001ce2115,0x39c059eb005839c84ad15,0x16aa10aaa14e74e8a739c00438,0x79ce3aa94e70750eb1643acb,0x1542ce75a9670038,0x525008000,0xe77bcf39bde74e75ea9d3ad7ad56a75ab001c58,0x75ace01c0a9d15,0x1602a8500405ac394e1ce7,0x1ce42115,0xf5ad6b0b0001ce739c0e73aaa429d5,0xe0000000e72115,0x39c115,0xb00a140202d6394e1ce7,0x2d5dbb3562515ac4c5e7ad67393cd4e779ce7,0x3d735ad6dd56a858855555544539ce739ce74ea38a739c0000438,0x5def7a60f33bceaa955539c38e739c53875ac59ef58ac3acb,0x137bdeb8596b5aaa57a9ce1c739387,0xaa0,0x1ca4e838800,0x137dde783bce738c0e7385ac59e758b16aa9554ad5,0x2c08632718000,0x2003270,0x1c00e00525,0x380e031c02925,0x703802925,0x26fbbcf038e73a9e9d1cad6163ac58b557a3a754ad5,0x5eb56b5aa80e738e7,0x5525,0x1379ef796b5ad770058e739de758e7555275,0xe0e01c0000b527225]
def qht : Option qw3 := some ⟨[0,12,18,1,7,2,8,20,16,24,28,0,6,13,19,14,4,10,22,25,26,6,6,6],rfl⟩
def qem := (0x2c1c05070081c0d06032180d0502c14098502c12098480c12030303408050200c080c81c14070301c1c02020082601068040801030000800,25)
def q67 := q1v q47 []
def qc3 := qx 0x8ae218640080c007e400001f1751c9001c16c98d001810017958d59528005040000132451023ac00384d2000c930400000b2000000009b1b8000005a0d4000a405 0x606345a6284e0285e6284c01c60f445e6424a01c5401c543345af4458635566205201e4c3284cc384ef444a328652506294e5c6345062848028409344093444f4442c423e9423202836934300283693432c38309363af4438c42349422e028226280a028269342062808028269341a6201401e1201c1001c1a92c1863414c38123361031422c38209361e6371c621166200e01e0ac38089362af4428c42249420c6280602802634460fb3c0eb2c0db040bb0007b 10 3 13 6 1
def qnz := qag 6 19 0x12509129d23d12f3215e63491e89498d6931052334a803d498a247a24ac3898651280a2407d80f447d884fa4d204a13e0eb01e88bb109749a369425d870c24d980142e0db01e881b108349a269420d8703a4d8731b8e6211d258618d0c3100ec382066c40c50800f0e6280d870224d84014060bb00c68081ec0
def qlj := q6p qte 25 (q9i q47 0x1f00000e00000038718000073831e00307e0000008000003f0000007f 0x381200e284928a0410025043000648283c008000012100db04400025 25) 9 qnz
def qfi := qis qte q47 9 qnz
def qig := q1a qte qu0 qht q96 3 7 qai 51 qfi #[] qc3 qem qlj
set_option maxHeartbeats 0 in
theorem qgx : qw qte qu0 qht qmm q67 (fun t s => q5g 51 qfi #[] (qc3 0) t s.1 s.2.1) q47 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qg7 : qgc 0 16 qig = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qaa : qgc 16 16 qig = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qd8 : qgc 32 16 qig = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qcl : qgc 48 3 qig = true := by decide +kernel
theorem q7z : qgc 0 51 qig = true := (@q21 0 32 19 qig (@q21 0 16 16 qig qg7 qaa) (@q21 32 16 3 qig qd8 qcl))
theorem qfe : qgc 0 51 qig = true := q7z
theorem qhf : qvw qmm := q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (qlc) qou) qi2) qhv) qk9) qju) qi1) qkv) qj4) qk3) qjp) qji
set_option maxHeartbeats 0 in
theorem qjr : qvt qte q47 qu0 10 := qut (q8i (m:=qte) (g:=qu0) (w:=36)) qhf q60 qgx qfe
def qtp := 0x1e79e79e
abbrev qo0 := qvp &&& qtp
abbrev q51 := q1w qtp qvr [0,1,2,3,7,8,9,10,4]
def qle := (qtp,q51,10,qo0)
def qsm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c61a65b5d64944d545030e34f2ca1881c9144002043 6 i.val)
theorem qkp : qvt qtp q51 qo0 10 := qvk qsm qjr
def qnx := 0x33cf3cf3
abbrev qs0 := qvp &&& qnx
abbrev q4m := q1w qnx qvr [0,1,2,3,6,7,10,11,4]
def qtq := (qnx,q4m,9,qs0)
def q7a := q1v q4m []
theorem qk0 : qvt qnx q4m qs0 9 := qqa q7a qjl
def qmx := 0x37dc0df7
abbrev qni := qvp &&& qmx
abbrev q4c := q1w qmx qvr [0,1,3,6,7,8,10,11,4]
def qsq := (qmx,q4c,10,qni)
def qli (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de6d54503ce5d63544d275c31a6582ca2481c61440c2040 6 i.val)
theorem ql7 : qvt qmx q4c qni 10 := qvk qli qh9
def qlr := 0x3aebaeba
abbrev qr3 := qvp &&& qlr
abbrev q5c := q1w qlr qvr [0,1,2,3,7,9,10,11,4]
def qnd := (qlr,q5c,9,qr3)
def qsy (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de75c69865b5d65124d545038c34f2ca2061c9144080043 6 i.val)
theorem qjk : qvt qlr q5c qr3 9 := qvk qsy qk0
def qs8 := 0x3bec0efb
abbrev qqi := qvp &&& qs8
abbrev q4d := q1w qs8 qvr [0,1,3,6,7,9,10,11,4]
def qmr := (qs8,q4d,9,qqi)
def qnl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de6944503ce5d654d4d275c6cc6582ca2481c61440c2040 6 i.val)
theorem qjo : qvt qs8 q4d qqi 9 := qvk qnl qky
def qri := 0xbc0bc0bef
abbrev qqg := qvp &&& qri
abbrev q3d := q1w qri qvr [0,1,3,6,7,8,9,11,5]
def qtw := (qri,q3d,9,qqg)
def qqy (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x89d71b6996164503ce5cd5544d28cc8607de2ca2481c61440c2040 6 i.val)
theorem qgk : qvt qri q3d qqg 9 := qvk qqy qj1
def qne := 0xec003befb
abbrev qsf := qvp &&& qne
abbrev q57 := q1w qne qvr [0,1,2,6,7,9,10,11,5]
def qrq := (qne,q57,9,qsf)
def qq8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x81d71b6996175955138e28527de4503ce34c2ca2481c61440c2040 6 i.val)
theorem qhc : qvt qne q57 qsf 9 := qvk qq8 qky
def qpd := 0xffffff
abbrev qpn := qvp &&& qpd
abbrev q3y := q1w qpd qvr [0,1,2,6,7,8,9,10,11,3]
def qtd := (qpd,q3y,11,qpn)
def qtk : List qw4 := [qoh,qr6,qqw,qol,qrh,qq1,qmp,qo7,qqu,qns,qus,qu7,qvl]
def q9x := q3k qtk.toArray 0x7cb456807d48c65bc7bda43890074cb68500cbd478900000db3c00db74389000000b3d00000003c00000003c000000b7c00000cb5d000000c3d00000bc3d00000cb3d000000d3c00000cb3d7ca48b93d00ac4d87900000003c000000c5b0d7cb8549b87ac934d00098dc7400000003c000000c5b0d7c6b8590dcb7834900007436800000007d00000007d00000cd3b000000c3b0000468b700000007d00009b68700000003d000007d3b00000003b00097b36800000007c00000007c00000007c00000003b00000007b0000073680000c4568000000c3d000000c3b000000c3d0000c85490000658b900000439800000007d00000db3c00000007d00000c47900000007c00000007b00000007b00000007b00000734900000cb3d000000a7b000000879000007b3d00000003d000000a3b00000738900000007c00000007d000000c3d000000c3d000000c3d000000c3d000000c7d0000da879000000c7b0000dc75b000000d3b000000b3d00000007c00000003d0000d785900000007b00000007c00000007b000007389 36 4 9
def qc0 : Array Nat := #[0x738e13a2a38109d250a73854558e04020,0x2904020020000000a2004,0x148201000001400,0x1542010010000000,0x290a0f200a8e39c1cea0e1ceb,0x154080400800800,0x148201000001480,0xa41ce00040008000,0x520e70000800,0x508440f10147016,0x510390a40e,0x16aac6a19de400e9ce71ce0e755a73839d5,0x14919090e,0x288410e,0x2a20820e,0x29040201000a001c,0x50402004001401c,0x15408040080080020000,0x290402000001480200008,0x2ce75a75551c109d52851c1008,0x7409c20020004000,0x1541010010004000,0x56a880802009c700,0xaa8d4e73a73901c2a738e7073aaa7504ea90380388,0x11208082702,0x290810502c4038e,0x153a73838553a2a070214e714590e000,0x942010010000002a200,0x4a280800800000,0x15420200200000,0x292808010004000800,0x167554e546b3ad4e73ab3820384eaa9d0a388008,0x14502002000800,0x544102d620438e,0x2840400400a20008008,0x16b39ce70382c1c054e88a96000ad5025515,0x2f5ab582c2f3ab59c3a700382f3ad1ca27,0x5539c0e15383c1c00ab39cb2d16b,0xe75040400200e000,0x1cea0100100000,0x1cea041002000000,0x5ad69ce070a9d15000b59c77853a1de7,0x54e9ce07041c0553a22a43800a7380a8b,0x2928020010002000400,0x5250040080100,0x12820080080000005480,0x2a840400800000,0x9410100000520,0x2d4eb79d1de41c05ae69d558ad21c00,0x25500400400080,0xab473941008008,0x5501001000400,0x16701d034ea2a55ade1ce729d674e8555547010708,0x28501001000400,0x1788f40d45ad6ab53939d54e505a738,0x548410e,0x2a104021ce2816,0x510404502,0x5040200200040051004,0x16b59d39c0e153a2a0e00b58e70a8f,0xa9d4e701c2aa9d1501c08559ce738b15416b5d9ce7382a82d77790e01002c98,0x2deaa8216f3ad4e1d67040705bcea872ceb0b3bdfb55039d6b09ce77,0xaa0404021c20,0x1508208,0x1568c42d4e67a739c77ad6b4739d,0x3d4ef99fe39cdbd49d22b2ce0ac5839e6f78a5ad7,0xa9d4e701c2a9ce1301c00ab39ce2cb50b5aece739c1ef505ae77,0xa90101c8083820,0x5410420,0x3dbab2378ce8c418f3b33cce3ad6b4e3cd,0x5cd577563d1fb9940e71d38e1c385bbf62d639df,0xa4420ac1ce,0x12410390,0xa12100ac39c,0x4e88204390050c16b0e,0x4e42020710050c0e,0x2a08820040050c39c16,0x54808040100751c01001c,0x5410408040,0x2a10810,0x2a8102040e200,0x1359cef7bcf7b873bc6ad54eaaa03810ad4ea8a852c38984008,0xb12820407080e401c,0x2ce73bc71ad4ea871169dbb728bcef39d44e758e99023a6,0x4c0ce39ce9ebcea3afbcc8b4e5a5ad6,0x1759cef79d13aaad53aaa81c089ce673bdf8a8d961c080b8,0x9a947a3c729c70f7b955ac39db5cd2ade2ce82d,0xb5ace9ce070aa74540e0216b0e739c1549dd6b3873cce0a750ef7be67]
def qi6 : Option qw3 := some ⟨[0,12,1,7,2,8,3,15,16,11,18,20,6,13,14,9,4,10,5,17,19,22,23,6],rfl⟩
def qdu := (0x2e150b05426150b8502c14098501c140b0402210068401410020401c0f088301a0c0b82c220b0482c0a0b0b0201c080302008080981c1a070481c08070480c2602070082601068040a01028000800,35)
def q62 := q1v q3y []
def qcr := qx 0x3dbf47b40039b00391e2400dcf54d2741ce40000000c700000311b9ad900000b46bba1e6b9680094400924008b0000000084c0000202001f97380000000001b30019b62800001730000000162511390011c00000001033c8e9384cb00000000b3000a9000a1000001bc000005a0b805 0x5663454335503144f3145694c4e314460284101c54c58450344002852c384f3284f6404401c3f0105094c4e334430283e01c49334483284733449641486204731e44008440284c94d4b92c4a62a4633445035430083f0083f02841334400353e00857c585564053341513404d314420343d028360292f0112c008350342e0103794c3792c39c4d38c383694c3504c339413292d3192c2f94c2e04c2c6403b94c3a04d34035300342d0112b00828641276202631e2994c250282401c203341d01021c382034c1c0101d04c1c0342234d1f3351e3141b0120e03419f44180420b0340301016c3915c38140360603402010050280d0290c0350a01d0801c0ec380d92c0c62a0a6280831c1092c0f62a0b0350902b0702a0601105008030400201c17341133401231d1131404034010123c3b72a3b6233b51a3b3001b7 10 3 12 7 1
def qsu := qag 7 19 0xc587b29959901ee2c543417b87148d01eca64e6409e66938c51eca6c392c86c550d9063b104731e8e6690c0d618144400886068f4cd1f01abe0287e010f80a1e9db8094c5609aaf135ae1c3592c6f298d4131a81aab9416325ac64b1881a2b94c5c098b80455b202c0085676c025312320a66204c63c980a1200e243b50069a6f0e101a620335366286c130e01a1c0123676603d10c0211834103872530e0a01b143400263a04c500c960562a0b870324b063150c0350ac50280ac298e0802a0a02214020281a01040040380804808db80
def qqr := q6p qpd 35 (q9i q3y 0x3f80000000000f000001f000001c0100020078007830000000f1c00060000603fc000000007ff800000000ff 0x3f40444284842d0006493012202000080a0008202010122100c58000004000059d110a000811140000811107 35) 10 qsu
def qfm := qis qpd q3y 10 qsu
def ql9 := q1a qpd qpn qi6 q9x 3 7 qc0 88 qfm #[] qcr qdu qqr
set_option maxHeartbeats 0 in
theorem qjx : qw qpd qpn qi6 qtk q62 (fun t s => q5g 88 qfm #[] (qcr 0) t s.1 s.2.1) q3y 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qg9 : qgc 0 16 ql9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qb2 : qgc 16 16 ql9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qa1 : qgc 32 16 ql9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qao : qgc 48 16 ql9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qc8 : qgc 64 16 ql9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qbg : qgc 80 8 ql9 = true := by decide +kernel
theorem q9g : qgc 0 88 ql9 = true := (@q21 0 48 40 ql9 (@q21 0 16 32 ql9 qg9 (@q21 16 16 16 ql9 qb2 qa1)) (@q21 48 16 24 ql9 qao (@q21 64 16 8 ql9 qc8 qbg)))
theorem qe5 : qgc 0 88 ql9 = true := q9g
theorem qgw : qvw qtk := q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (qlc) qsj) qsb) qod) qj2) qif) qh1) qhm) qit) qjp) qi8) qji) qhs) qh9
set_option maxHeartbeats 0 in
theorem qhw : qvt qpd q3y qpn 11 := qut (q8i (m:=qpd) (g:=qpn) (w:=36)) qgw q60 qjx qe5
def qpl := 0x3ffc0fff
abbrev qnu := qvp &&& qpl
abbrev q5d := q1w qpl qvr [0,1,3,6,7,8,9,10,11,4]
def qof := (qpl,q5d,11,qnu)
def qtl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e28607de4503ce34c5d65544d275c6da6582ca2481c61440c2040 6 i.val)
theorem qj5 : qvt qpl q5d qnu 11 := qvk qtl qhw
def qpy := 0x37df7df7
abbrev qqz := qvp &&& qpy
abbrev q3m := q1w qpy qvr [0,1,2,3,6,7,8,10,11,4]
def qr8 := (qpy,q3m,11,qqz)
def qtr : List qw4 := [qoh,qt6,qsq,qtq,qol,qrh,qm9,qq0,qp5,qpi,qre,qrt,qui,quf]
def q9j := q3k qtr.toArray 0xcab0000abc0000bae0000bae0007abc00008ae00897ab00d8cab0008abc0000bae00008ae00000ae00dba8c00b4ea800b87ac0000dac000da8b0d798ab0c984ea0098b5a07ce9ba07dba9c0dce9ba00cea9b000bace0000cae0000cae07ce9ba000dbae0000dae0000cae07dba9c00d8cea08bc9ea0007bea00000a70000eba000e9ab0bec5a9000dcae000e5ac0000cae8deac9b000e4ac007da5c00dacb9000dcae000dcae0000cae07dabec0000eac0bc5ea90bc95ea0000cde07cae9d0000c9d007aecd00eca9d0000ecd00000cd000dcae00a7ced0000e9d06c9ade0000ade0000ade6ce5ad90000aced79ecab00000ae0000cae00da7cb08bc4ea0bc5ea90000bce07ec9ab0000dbe0000c5e007d9cb0d8c5ea8bc95ae0c6e95a007aecb00007bc000ecba00eca9b0000bce00005ce000c65e007caeb00000be000005e0000c5e00007bc085cbae000ce5a0bca95e000d5ce000ea5c0000cae0a7decb000ea5c00ecda500bce5a00000dc007caed0000c9d6cad95e0bc9e5a000b95a 28 4 7
def qcq : Array Nat := #[0x2d5420202aa20a7505380020,0x4def79d1c4040539ce2074734e02aace7567160eaceb,0x5ae73215f379ce4e779c7585bd6171ad3e6f3965,0x110e809c,0x1e58594a39c0e,0x440a9,0x3d6b59d39cea75840a739d40e8de9c055,0x358f0c634a543273a,0xd640c80e71,0x3caa8e738631ad6986,0x3830020d,0xb0c109c8d,0x204b1067,0x9bde05acf59ce1d671d42b4388e696f59ce55,0x1ac6738c1821181,0x1d6b00d3514467435a9e7,0xe818d,0x7061,0xc1,0x1,0x1e5ad635546739c386,0x586003a0d,0x6421067,0x2421067,0x65ad6b59ef7bde39c93a87238e86,0xd39ce73ab58d209,0x38c08d,0x78d551ce739cb5ac586,0x7355ad06410f1a08d38e7,0x4def78e0eba8ea88e670d51ceb0eb2d60b,0xd6b3a71aa75e31c49ac7,0x3caa861c71ad67,0xe060418,0x818e,0x4cb5ad6b3d7af2a21871d38e7,0x108420ce10,0x261ef79d60e73ab5e816216b39ceab383ad54ebd0ad5,0x25ef53ad6b4e8a9d9a89c2812c4,0xe1553c6b,0xe0609,0x9,0x4de79ce739cf5ad6b5952e5,0x10841d0e7,0x166b56f7bd6b3cce161c2aa75e1b858013aa7509c3a7,0x40720e12810,0x102384a0,0x2f780e79d6b16759684e8b269d38eab593a7,0x27383a008,0xb0e72946f00,0xe1802b45,0x4a55008,0x755008,0x165879e39c93a8008,0xf248e7396b00,0x883a047380088,0x99e1e39c7396b02504,0x3838900a25,0x4def7a754e75e0e01cea9ce09d6a75a13ad58001c58,0x4def1ce727800b59ce75ace0eb553af0ad5,0x19c830151,0x4ce035518def39d6b,0x3830045,0x6072c45,0x72c45,0x69ce739d118c90a37bcad656b,0x1e3028c635ad4e7,0x358e06380670a85,0x2e39ce739ef7bc318e730c92acb56b,0x381800e180a25,0x16181c1c638a3a5,0x1c0396004e25,0x135acf7bdea5a020e739ce74e70738403859a756839d15,0x606b5acb1a9c73a7388e54e5,0x6a8ce71900,0x318d,0x2c6355460e71c,0x3d6b5546cc48a3a73a94e3c96238,0x19c6a355eac6081c,0x13580c635a37bd4e7,0x38300c45,0x180631c45,0x1961c5,0x9af5ef1ad6ad630a34e3a7391c,0x38600182a25,0xc70700ce04e25,0x221040b438e7,0x679e0b5ad2c73a927507204ea538e7474e7,0x1af5eaab5ac6242a71ce6381c,0x99c6058d5a37bd4e7,0x4c37af5ead6b5ad0a74e3a7391c,0xeaaaac201d43c000,0x39ccea746a9d58c70433bd69e0b3c,0x670701e038d6039ab50555,0x942c6318ce7,0x385,0xef58002a15,0x3c5aceb0a75a740ce739ce7154ea755,0x8563c0e7,0x45,0x73815,0x3801c000a745,0xab04000014e01ce7,0x58a8e80de739ce04ea755,0x3387809d1150080d60a2d415155,0x700000014115,0x2c051280101ce14e1ce7,0x38038000000002a0115,0x1c0000001ce0115,0x100801441400205014e1ce7,0x2744ea7404200e739c3813aa7155]
def qhp : Option qw3 := some ⟨[0,12,18,1,7,2,8,20,16,11,24,28,6,13,19,14,4,10,22,5,17,23,25,26],rfl⟩
def qep := (0xe870341c0c870141c020703a180d06032180306034140b8502c14098502e120b0480c120b040140b0302c0a0b0702014080b01c26070681c14070d0080a02020083201098040a01020040c00028000800,36)
def q6x := q1v q3m []
def qaw := qx 0xe86e53000e32e21000d99d54d32000000000d21cc6cb1000ca1c46c22b6cb15af2ac3a66a249e49c29759619519419220008a88910008818627d97b27a17827537320007210000000000000006c66396125e35c20005b10000000000000005560005414d74c14b10000000004834534143c53b13a13820003172f22e10002d12b22a12910002810000000000002440001e60000000000000000001770000000001430c801b001 0x198c68aa3414619a9c0c74a8628460126b62034a50194c68d6c40684a02f98a1a5880d09405c3142c8d054866a863293718e948c5088024c492c5119a940c5084024c292c5f31a2f18a189870c29365d31b278ca49c628400125e3102f18a17d268ba6205819aa70ca4986283e0124d1a00f004199e88cac42644a1b1a50581258b8642571a1a60cd56c6566c3292518a0e804960c5096334411941a8c706c020943281a0082c19012466832010594a62b98d120680803343418e0c004144c687e3343318e0b804140c687c3343218e0b0040c46382a0104e314258d00f06506031c1400809804048020220104a19a08004145e88a0c384f496271909246849a32a2f19407804128638943344b320248ca1564a0a8f445362129253930c689034e3a19a170c70340207e3400c008058040f466814010411a01e0cd0240207634008008209900fde887cc383d4961e1908ec6545e3284692822b105118708694e4231b1b18d10069c7434006008198d00140206a3403019a020040bc668060103532019bd10c98706293630321178ca0b40245a040389281ba538d8c686834e2e1a016007808020503282618e1430e09cc404c3362a7a21499089465042634170200600d0140383e6281b0200a00d0240500801c1301a0880a06806820028217a21024b07cc84320420f01a0f00a80c0501c0400701a0d0c70686683664019194098ca0486502031c1361c0924b044c4020336177a20b30e05526c286420f19407004431e88169350a49604990820654063280700882bd1010c84063282392811253874c683831d18027068100180680401c6d928363d39a989cce94e5a31a2b0d3d1c682723352b18e920c5004024000fb 12 4 13 7 1
def qt2 := qag 7 20 0x928017a7016206b62701620684a0684a7017a25b6215b4a1db4a0db61c6149b614965b49a5d3145e3105d3215b195db31a014a6573205831a571a781928487a248621484a7487a24d61c4d4964d3214d1954d31a483204919a4a194491a7481a0819283a620ba61c3a4a73a31b3a320411a73a7a23b61c3b4963b3213b1953b1a03a19a819282c4a72c31a2c320351a72c7a22f61c2f49b2f3212f1942f1a02c0202d00f2c18e817a2253212561c263102619b261942518a01928024a7027a21e4961e3211e0151e31a0218e823201919a1a19419027027a20e61c0e49b0e3210e61c10496103101019b101940e0088e020027a20749a874960732107195070088701a027a203321031940300e020090107d80
def qqc := q6p qpy 36 (q9i q3m 0xff8000000000070000f8008000000780c380000003c78078700007007f0000000008000000007fc000000003ff 0xe740002408424101121812c6489424008200210801860008120004003e8302000000880010816440408001019b 36) 10 qt2
def qg2 := qis qpy q3m 10 qt2
def qgg := q1a qpy qqz qhp q9j 3 7 qcq 110 qg2 #[] qaw qep qqc
set_option maxHeartbeats 0 in
theorem qiu : qw qpy qqz qhp qtr q6x (fun t s => q5g 110 qg2 #[] (qaw 0) t s.1 s.2.1) q3m 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qdx : qgc 0 16 qgg = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qam : qgc 16 16 qgg = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qc1 : qgc 32 16 qgg = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qbi : qgc 48 16 qgg = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qbm : qgc 64 16 qgg = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qbw : qgc 80 16 qgg = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qd0 : qgc 96 14 qgg = true := by decide +kernel
theorem q8j : qgc 0 110 qgg = true := (@q21 0 48 62 qgg (@q21 0 16 32 qgg qdx (@q21 16 16 16 qgg qam qc1)) (@q21 48 32 30 qgg (@q21 48 16 16 qgg qbi qbm) (@q21 80 16 14 qgg qbw qd0)))
theorem qga : qgc 0 110 qgg = true := q8j
theorem qi3 : qvw qtr := q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (qlc) qou) qtv) qi2) qin) ql2) qkl) qju) qi1) qjp) qi8) qk0) ql7) qjr) qh9
set_option maxHeartbeats 0 in
theorem qh5 : qvt qpy q3m qqz 11 := qut (q8i (m:=qpy) (g:=qqz) (w:=36)) qi3 q60 qiu qga
def qro := 0x3befbefb
abbrev qpz := qvp &&& qro
abbrev q3e := q1w qro qvr [0,1,2,3,6,7,9,10,11,4]
def qsn := (qro,q3e,10,qpz)
def qt4 : List qw4 := [qsr,qnd,qmr,qo7,qm9,qnp,qre,qlo,qs6,qus,qu7,qvl,quf]
def q85 := q3k qt4.toArray 0xdb0000bd000cab0ca97b0000bd00008d00008d0cad5b0000bd0ca97b00008d00ca5b00cadbca7d9b00cabddca79b0cad9b000db9a7cd9b00ad9b0007cb00009b000c9b0adc9b00009c00009c00009b000c9b000c5b00049b00045b004a9b008c9a00009a00009a000c9b00009a00009a00009a00085a00b95a009a5b000c5b000c5b0096b5 24 4 6
def qad : Array Nat := #[0xe9c4e8001d458551,0xa10080400a01c,0x288421ce,0x2d2080400738070000,0xe904059c0000,0x520e70101c000,0xa41008000014404,0x52080a0000,0x2a840200000,0x28821407394827200,0x2882004a40,0x29080,0x288960e1481ce,0x148420eb2380,0xa410080e0500e1000,0x1484089c8c4,0x1482010028070800,0xa48439c8c4,0x15410100800800,0xa41000028808008,0x55080080800,0x28a5ac411c70482409e,0x1488471c20,0xa448,0xe0c90,0x51239c48896,0xf388e70cb2c920a6,0x187390000003541,0x2911c725e4896,0x1e60cbc96,0x16449d,0xb38e3860326609e,0x14834115908e,0x1482010142c040038,0x515,0x340019c3c0058,0x25,0x7480400e707808058,0x2004000005115,0x28115,0x145,0x34000006701e00058,0x3186038c6304,0xa5,0x5060a404]
def qh3 : Option qw3 := some ⟨[0,12,18,1,7,3,15,21,16,11,24,27,6,13,19,9,4,10,22,5,17,23,25,29],rfl⟩
def qfw := (0xe870321c0b070141c02070321b0486c3a150c8542e150b0542615048543a0b0b82c140b0302c0a0b0981c1a070501c0c070201c12030c8042601028040801028000800,30)
def q5u := q1v q3e []
def qbx := qx 0x251000905098004117e4f84003c2000e1000362000001a129b5029c4000004a488c00202000000e99c1326604000002e250c00000244000001020003c40f001 0x56c68918a15c9a28628598849e4d15321236283e66a68ca5431b2794044c5078ca5249b1d32946c80898d0e19a9931d3ac5060ca0eb201731c418707e504f4961c62a2c65450c7088148f01d1a022200401004183342e66861900b98e1a94c32c5058d00a19a070102266a3004828080b0101e66a2804820080b01c1606834d00601a0a028100681c07028140401c04052a6505349aa592c42c546ccd4a9959331d24628400a4700e890130c0240c0440804001ab 11 4 12 6 1
def qsz := qag 6 18 0x310aa934ad90aa941058da89409e4d4192c064da4640898d2262a070e1c941724b1c640758a9c33506531662859901731c5cd01632b04cd1431d04c501335440a413353c0741340280d0a0342c0a0a013040d0701c1c0481028100704011040a42008046ac0
def qrn := q6p qro 30 (q9i q3e 0xfe000000001f000f80000001fe004000003ef0000000301f8000000000000007fe00000007f 0xc5840082051900a38210a140820040449030c0000210020722040000040012098d00200108f 30) 9 qsz
def qfh := qis qro q3e 9 qsz
def qka := q1a qro qpz qh3 q85 3 7 qad 45 qfh #[] qbx qfw qrn
set_option maxHeartbeats 0 in
theorem qkr : qw qro qpz qh3 qt4 q5u (fun t s => q5g 45 qfh #[] (qbx 0) t s.1 s.2.1) q3e 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qgb : qgc 0 16 qka = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qcx : qgc 16 16 qka = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qd3 : qgc 32 13 qka = true := by decide +kernel
theorem q7s : qgc 0 45 qka = true := (@q21 0 16 29 qka qgb (@q21 16 16 13 qka qcx qd3))
theorem qe9 : qgc 0 45 qka = true := q7s
theorem qkk : qvw qt4 := q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (qlc) qou) qsj) qsb) qod) qjm) qk8) qin) qia) qi1) qh1) qjo) qjk) qky
set_option maxHeartbeats 0 in
theorem qh4 : qvt qro q3e qpz 10 := qut (q8i (m:=qro) (g:=qpz) (w:=36)) qkk q60 qkr qe9
def qp4 := 0xdc0df7df7
abbrev qpt := qvp &&& qp4
abbrev q3p := q1w qp4 qvr [0,1,2,3,6,7,8,10,11,5]
def qsd : List qw4 := [qoh,qon,qq9]
def qjq : Option qw3 := some ⟨[0,12,18,1,7,2,8,20,16,11,30,0,6,13,19,14,4,10,22,5,17,23,31,32],rfl⟩
def qf6 := (0x0,0)
def q6e := q1v q3p []
def qaq := qx 0x0 0x0 2 1 1 1 1
def qlx : Nat → Nat × Nat := fun _ => (0,0)
def qpc := q6p qp4 0 (q9i q3p 0x0 0x0 0) 10 qlx
def qe3 := qis qp4 q3p 10 qlx
def qj3 := q1a qp4 qpt qjq (fun _ => []) 0 0 #[] 0 qe3 #[] qaq qf6 qpc
set_option maxHeartbeats 0 in
theorem qkc : qw qp4 qpt qjq qsd q6e (fun t s => q5g 0 qe3 #[] (qaq 0) t s.1 s.2.1) q3p 10 = true := by decide +kernel
theorem qfy : qgc 0 0 qj3 = true := rfl
theorem qje : qvw qsd := q95 (q95 (q95 (qlc) qhq) qh0) qh9
set_option maxHeartbeats 0 in
theorem qgz : qvt qp4 q3p qpt 11 := qut (q8i (m:=qp4) (g:=qpt) (w:=36)) qje (fun _ _ h => False.elim (List.not_mem_nil h)) qkc qfy
def qok := 0xf80fbefbe
abbrev qpm := qvp &&& qok
abbrev q4w := q1w qok qvr [0,1,2,3,7,8,9,10,11,5]
def qqh := (qok,q4w,11,qpm)
def qr0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (qvg 0x8e27a07e175c6da6585d64944d545030e34f2ca1881c9144002043 6 i.val)
theorem qkx : qvt qok q4w qpm 11 := qvk qr0 qgz
def qtm := 0x3fffffff
abbrev qqj := qvp &&& qtm
abbrev q43 := q1w qtm qvr [0,1,2,3,6,7,8,9,10,11,4]
def qmi := (qtm,q43,12,qqj)
def qra : List qw4 := [qtd,qof,qr8,qle,qsn,qq1,qts,qnn,qmp,qo7,qqu,qq0,qp5,qpi,qnp,qvb,qs6,qoe,qus,qu7,qvl]
def q8e := q3k qra.toArray 0xe87ac003ade8000e87ac003ade8050e55b0003ade8000eb7a0003ade8a36455b24d7956c0567275000acdb40566e6d000001b4acdcd65000031b4002925b0159c9d4002b36d000a496c04dcd950009b6540026e9500004e540026d95000a496c052455b0008c1ec0524562c127956c049e562c008c1ec05667850003ade800205a1c002c287002b395000898b202da53480d594d2002b33d2b373654002b3650006d0d2045ab34800001d4000009500000254001b434800acc94002862c815520d1000f385000520d10001434400accf4002b365000350b2045662c800350b20001385000050d10026a2c8067aca7036853480d2d0d2044ab348137365404dc5950116d0d2051ab34811350b2044c55c800054f40001565000898b2000152500073654001a6a480000094000d42c800898b2044ab3481053cd1002b385000554d10414f3440a455ec000008cc00002330291563c00820f5000103d4003c115000113d40000255000f045400040f5000123d400002550000095400002550000095400002550000095400002550000095400000f5000103d40004095000009540000255000009540000255000009540000255000009540000255000009540004e558a9053d40000235000008d40a416a7000008500001e14000008500000214000009500000214000008500000214000009500000254000009500000254000009500000254000008500000254000009500000254000008d000014f40001525000ac89400000850003d614000153d00005692000008d0000015200000a4800ace5400000a480000254002b395000056340000a8d000aaa140000095400002550000a9540000214002545a0000019400000650003d61400007a400001e140000a2c800050b2002a76500005614002aa9500005594002aa650000025500000954000025500000850000549400000850000569000015250000029000000a4800002920001595000002b0000009500000214000009540000255000008500092e8804965a2000002140000a65000002340000a8d00002a34000008d40000215000108d40000215000156500002a34000008540000235000008500002914000008500001e900000a9500001e90000008540004a150000085000001940000a45000029140000085000001340000985011829ec000f38500000234025153440004e9000126a440a4d0d1000158cc0004613000008500005614002aa8d000002130000084c0000214000158d00000215000008501549a91ac1267c40005614000004d0104558f0000085000002140460a63c0000214000004d0003d614000078500944cb2029342c8003ce1400013850009aa54000008500000214000008500005494002b22500002614000158500005494000009500002692000139500000292000009500004e54000008500002a54000008500000214049545a24aa15680026a8d00000234002b38500004e14000138500054cb2000008d00004a34000003d400a54f300275950000023400000950000025504d544480099e1400007850000021400000950000025502a6544800002330001184c00002130000084c00002330000084c0004233000f3850000021300000850134d0b29a6854480a895120000744c0001d130000744c0001d130000094c0001d130000744c0001d130000094c00002530000094c00002530000094c00002530000a8cc00002530000094c0000253000008cc0000253000003cc00040f30001024c00002530000094c00002530000094c00002530000094c0000253000158cc0000233000008cc00002530000094c0000253000008cc0000253928c53cc00002530000094c00002530000094c00002530000094c00002530000094c0000233000003cc00ac113002b024c00ac1130001124c0000255002b044c00ac093002b024c00002530000094c00002530000094c00002530000094c00002530000094d06a94f3028c599c009aa140000085000002550001424c159c89400000850000025551a9342c0004e14000008500000255518ab9a00000213000008500000213000138500000134350b342d462cd0b000008500000214000158500001e140000085000050b200007850000561400000950000021400000850000025500000954000025404a855a1e732ca4 30 5 6
def qbf : Array Nat := #[0xe2aa1d4e267559d61d4ef073a9ce7,0x1c3ace0453aa05ad5581d6af,0x205501002000800800,0x28402002000005100,0x1450100100000,0x5080400400a00000,0x508000100500,0xa1020280400a40,0x5104082380,0xa1081051c0,0x18151d001006739c1c100,0x1420408,0x51104620e,0xa2082041ce,0x281001000200500,0xa100800800801400,0xa42ac59d640b0a87383a8738799de02c00,0x290ab1675902c2879c3d439c38f3,0x14100800800500,0x5208020020028038,0x1482010028080400000000,0x520804000002800,0xa4280400400000,0x162d580eb38e7029cea0a9d9af,0xa4100000001400,0x1420100000500,0x52080001002801c,0xa420b2005459c1d43ac3ccef,0xa4002000001400,0x1420000400500,0xe9040201000e702c3c,0x1cea080200200000,0xa4100800000a000000,0x14201001002800000,0xa41008008014016700000,0x43a74e29d0aaa85555eac0380,0x5529c71d439565965cc804f,0xa410140200000,0x2904050000,0x52080140000,0x29040202800000,0x1482050000,0xa40050000,0xa410080a00000,0xa04050000,0x748208016700000,0x1d2081670000,0xe8101670000,0x14820000002800,0xe9041001ce00000,0x1d0202ce0000,0x748200b380000,0x74201002ce00000,0x52080400a000800000000,0x290402005000000,0x290405100800804000000,0x29040200a200000,0xaa10080000,0xa41014404020000,0xaa10100000,0x2904051008040000,0xaa10080000,0xaa100804000000,0x55539ce1d4394015303cb,0x154201000000000,0x1450100100000,0xaa100801000000,0xa520400,0x1542000000,0x2a840400400000,0x524200,0x2a481008000e,0x1428400400000,0x154201008000000,0x29481000,0x2a80080000,0x2a5202020000,0x14a40800,0x55080004000000,0x273a080400800000,0x553880802000,0xaa104004000800000000,0x290402000000000a200,0x2840200200000a200,0xa4100801000000510108,0x14820100000a200,0xa4100000028808,0x2904020020000038a2004,0x52080080000014404,0xa4100804000000288084,0x290404000014404,0xa4002000014404,0x148201008000000a2004,0xa0402000014404,0x1482080080000014001c,0xa4101000002801c,0x5020000002801c,0x29040002000000288084,0x2904100100000014001c,0x14080000002801c,0x14820040000002801c,0x284020000000014001c,0xa8753ace0870156b0b020e01e78040e000107000,0x150ea759c10e02ab585bc10e0001038098,0x62a3a0101e739ce0eb0100,0x291042,0x2908140,0x28840820e29601ce,0x28820280e0800801214802,0x144101402810020084,0x51081010,0x14840a082180200,0x29208820,0x288811040094700,0x288408105202,0x150ea759c10e0156b0b04381e0081c00,0xa4100800000a000,0xa208280400802,0xa221040,0x142041051c0,0x1444210594700e,0xa851c10029ce0e0802cb0083c00,0x520804000005000,0xa220280400802,0x2842020a40,0x14444444e520ac4e,0xb4820400e1481ce,0xa41008000014000200000,0x1441014020050001c8010,0xa220414002004,0x62a3a01006739c1c02059600e1000,0xa208104700,0xa482310391c00,0x5210410758e400,0x142040500a40400,0x144408500b394809000,0x38759c453aa02d6aac0eb57cc01c00,0xe2294039d5381d56f,0x55040400800800,0xa4100801400000,0x2888140081c0a40,0xa482020,0xa28440101204e,0x2911010,0x249,0x28884244e,0x18190000d5427000,0x29232112,0x288410e,0x2a20820e,0x5040400400a380,0xe904020100073802c,0x14100801000a01c,0x1541010020020004000,0x2904020050000004000,0x29000401400400,0x2882028010380a404096,0xa4204047004e0,0x1442040a580838e,0x18a8e804019ce7383ac101e00800,0x6195410b38cf238e,0x52208c20e461c,0x1484081073882c,0x14100800801480040008,0x148200800800a001000,0xa41015115540ab200050538f,0x550404008008002000,0x15410100200400,0x2904054455414eb5029cf,0xa080400800500,0x5208020050020038,0xa8203a9c39ce08002a1ce0f581003898,0x3000e7383a70000f5142b,0x291048,0x1484014,0x144204108a404e,0x2904020050000002000,0xa4100800005000,0x290a0100000200,0x14410140081c040a4056,0x5210202380270,0x5242020,0x14440840a0051c0,0x28840110a404e,0x3001509d0339c39ceb0000021e0,0x3001ce709c0d455600e0,0x14a028e,0x586024a59c6f138e,0xa4411846212,0x5210210107396,0x2a14a0802aa2c550ef,0x1410100200a380,0x5040200400080014804,0xa41004004002005000,0x2904020020100040000a00738100000,0x29040200100008001400e70,0x520804005000000,0xa400100500,0xa208010894700,0x5210108,0x8881caa,0xa42138118212,0x148628e,0x52080200401400,0x290402001000080001400e70,0x520804005000000,0xa2201008812900,0x52404220,0xa4813810c0212,0xa410080140000002000038,0xa4280400002000,0x5104020140700a52008004,0x290808504010c00,0x510804520204,0x5210238010c0213921804,0xa482702121804,0x291046212304,0x2904020020002801ce100000,0x5208020020050008000,0x3874e0275958155a81d5af00700,0x4049c0a9d413ab,0x2a820200400800,0x148201000005100,0x5508080000,0x29040200a00000,0xa22280400a40,0x914244,0xa2844081204e,0x88829,0x18190001aa1000,0x44a,0xa4421ce,0x91051ce,0x1420100100500,0xa080800800a01c,0xaa0808010008002000,0x52080400000510020008,0x154201000001000,0xa48200,0xa4100800a0000020058e0,0x520010050020038,0x28820a010029010b1c4,0x1484208e011870,0x28884147010b1c,0xc54740400ce738382000200,0xc32a841c630c8c,0x144108461c,0x12868a38341c,0x291081073882c,0x28402002002801000,0x2904020020050008000,0x1c454a039d5381d560100,0xaa0808010008002000,0xa4100800000a2004001c8,0xaa101000001000,0x1490800,0xa4100800a0000020058e0,0x5110140200520211c4,0x2920411c02310,0x5142200812056408e,0x148880820,0x4924,0x51108915908e,0x60640001aa10000000,0x618180c231860c,0x2888108c4,0x90d2948e0d0,0x14208439c2304,0x2a2081073882c,0x28402002002801000,0x1d2080402001ce00b0800,0x50401001001403808000,0x15552a4a71c74a1ca00a00,0x428501002000800800,0x1541010010004004000,0x15410100200400,0x2a82020000000,0x2a8202004004004000,0x2a8202002000800,0x550404004020004000,0x2a82020200400,0x550400080000,0x154101002010002000,0xaa0020100000,0xaa101010010004000,0x2a84040400400,0x2a8010000000,0xaa080800008000000,0x154202020020004000,0xaa0040000000,0x7154202004001000,0x15402004000000000,0x43a74e29d0aaaac03802aaaf1,0xa41008000000005100,0x55080400000000,0x55539ce1d438a9816a01e,0xa9204000800e,0x55080002004000,0x1542000000,0x1450800000800,0x55080800004000,0x1490040,0x550000000,0x15240800100,0x524000,0x15420000000000,0x273a080800001000,0xaa7101000080,0xaa104004000000080000,0xa410000400a20040008,0x5208000a200008,0x52080000288008008,0x29040200001441040008,0x5208000a404008,0x14800005100008,0x2904020000290020008,0x2810000a400008,0x1d2082000007380040008,0xe90400027004008,0xe81000138000058,0xa410000000a20400008,0x748208000007380040008,0x3a04000138000058,0x748200000270010008,0x59c1c01c0000140000008,0x2904054455414eb0002a0a7787,0x290402000005000000,0x29000800002800,0x1514a080550eb0aa1de7,0x1ce703814e8a80e01001c01001c0100738a2d60f,0x1800a84e800801c0100338738b587,0x290810b2010e38,0x739c0e053a4a070200700401ce28b58f,0xe738b39d6f580e0b0038b0155104a070b048000040,0x62a5a0100100eb59d61c1cb3800038,0x18a8e859ceb39d60200000,0x291110,0x62cac000ea742700038,0x163920,0x2a24720,0xc54b408075aceb0e59c0038,0x48238e0,0x2908a08e3840,0x2a1d4ef3855ad6b5820e0020e000000,0x6f151d0b39d673ac100000,0x1ce70e75bd60700155050380800040,0x1bc58eb09ce9ce8080040,0x1638909e,0xb381c9444a209e,0x39ce2ce75bd6070b01551281c2c400040,0x6f16b78eb09ce9ce85880040,0x37873bcb381c056b5625a070400040,0x54b429c1d6b79d6080074e7387,0xc32940839c630c86020616,0xc0001509d00803387387,0xa20808438e,0xc54742ce759ceb0080458000000,0xf065496759ce400,0x3151d1673ace75822c0000,0xa4045ac38e,0x14882022d64838e,0x1801511d01001000ce1ce07,0xe1815522c631863,0xa8820859038e,0xe1805250108f16718c61863,0x18a968075aceb59c021c0001c0,0x148408b58838e,0x18b58eb0009ce9c0e800800040,0x1488432040,0x91100,0x8300,0x7830cb2c74ea1a010,0xc5ac7584e74e74040040,0xa208b5838e,0xb38e38601926609e,0x29044044b59038e,0xf063bc71c0e15ab4a388010,0x5831d671caf51d010,0x62a5a08075aceb0e59c100e0001c0,0x52010112d6038e,0xe708b5622b469caaaa872d2034e5551,0x2c1ce9c0c69c631a1a318d51c6306868c631863,0x1805545439ce7387539ce1422a9d501539ceab5ac0000458,0x1539040401009c0f7840596,0x1502aa80440aa2c2a87,0x290a70eb3aa2aa4070a1d68790000,0x543a9d6700053ac7855455,0xa429c3bcea2aaa1d696000,0xa8528200200aa0b0aa07,0x150ea779c0000a758b0155155,0xa8ab04000029c0e1552155,0x1451ce2082024248096,0x145088282408e,0xe429096,0xa28e7108108096,0x2ce239c025209e,0x2a2580029c3855155,0x1420100a42c08038,0x6800003380f00058,0x2a2ac0014e1c55155,0x39c700700a420008,0x29608200a382600078,0x14804004002910808008,0x28e082080029043c200058,0x140000a442c00038,0x34800000067007800058,0x150eaf59c0e000014eb098554155,0x28757cce000a758b155155,0x39ce014e8a85255439c55580020,0xa874738555514e7558020,0x39c53aa2aaa1ceaab0020,0x2a1d4ef390e000014eb058aa8155,0x5401d4e1ce70aa275450e75580020,0xe74a3885550a73a8ab0020,0x2a1d4e738154ea814e75580020,0x39c4e8a8e04292a14e7145580020]
def qk2 : Option qw3 := some ⟨[0,12,18,1,7,2,8,20,3,15,21,16,6,13,19,14,9,4,10,22,5,17,23,25],rfl⟩
def qeo := (0x3a1c0d070321c0b070141c04870081c0e86c341b0c86c3a150c8542e150b05426150485434140b8502c14098503a0b0c82c2e0b0502c0c0b0282c34080b02014080302008080b01c26070681c14070301c08070c80c12030d00826020280808020c8042601028040801028000800,49)
def q6u := q1v q43 []
def qbj := qx 0x7ce5f907f08fdc2fa88f447e70fc92f8a4ef8fdc9400076e2ed44000000075c7eb040003a53f462e8820003a10f3a4e497c7138266fc4dec7ba1f6c40000da47b38b5786a83d311a50b452e862d00600033c267420000000338165e90001960f291e501c9c38f271c10000c6478c071138000c2cd8392f0bdd84bac37392e510000b8c56f92de0db63b6060002d61000000016a080005a61b38b639ec22d821aecd5926ae20000ab43531ea31d441a8434f0e992d301a5c34a0e930d203a385468689250e2a145410c000000000013f8c0004fa2000000027b1000000013d067814d8c000135865a8cb02000000025614a630000000251100009386000000049820001258400000009244000239846858bcb159229144e289451206230c2ec85450a06111c1a482c5031603180008044ff0dfc13daf79ccf191e20bc217802ef85d743aa274c4e715cd0b9430000e409c51b88170c2e10400000000000dd9c00037410000dc09b7080006d820001ad4b44b670ccc8d980b2e1644cc7898d1310561c2c20d8308000608200017f1af830000bd0800000005e040001770ae645a92b2956310000578aae095b080000000ac89533000054820001510a9c3000000014c129610000000149128e200000001451000051029da5362a6824c849884000256600009505271800049449205230a42200000000000240146ca8d04000232145c40001160800000008721054a0053f467e04fb080003d8a7a08f021dc2000000000001da100007398e608000000072840001c2438026f840001bc100006e84d921b0100000000d611a8232d2640cc7098c130c65e98bc097612e065b08b1295e22b445414a611482288450849c293612682000000000002588000093180000000480c00011e100004704000000022c600000000fec1f0600007a100001e4200007808e65000039047010000000037086b18000000034880000ce2000000006510000000032045b4895111c6228843100000000000000007c500000000000076300000000391000000001b8830385a30b020000000000009ca000000004a200001204000046100000e1c01d8001 0x675880cd25014418ea46314194024a18c752218a0c801250863a908c506300933ac4c665268a08c752018a0c401265d280c7a4d1833142f4341574652a00c751f18a0c20124fc63a8f0c506000927c31d4746282f80499a6263329344f463a8e0c505e0092bc3354f063a8d8c505d00932e94c631268c118a15f1a0a7631d4686282e00499462031c9405d8682c58cd55c194b28c4c645298c825018d49a322935641258ba0cd58a195a7431d4646282d80495b19ab12329639282c6a4b15a19ab1032b4e463a8c0c505a0093129405c8680b88d01894a6316c586292b0c42531701a632ac4d64d882c930e18f4a63189405bc682c38cdd59194a7031d45c6282c80496d19aa6e31d4586282c0049691a0a9831d5206388a8c50da01a9f402936403a5f0070870098ae0120880220780216619aa6c31d4506282b00495819aa26314154024c19931823202c83414d4652ab8c751218a0a801258866a888c510d0149f201d2180262980482100881c0085fe4a09a0c705100826631c140020bda5057749aadc92c5acc6ab418a9633102ac32a52c63c990c710c01a9f00292f403c5100748500889e010034010baa4d1673142aa3285ede88bca5095e4a02e8934598c50aa0ca13118e09c0104c0638268041794ac2e6934594c50978c704c0082ea94054c650ada5017219a2a43285d5870b88ca92e18e0960104b4638250041724a62e264c5dde88bb3135744a62e6942569280b80cd95119425831c124020b730e12b18e0900105a8c685d80704700817401c118020b5bd116a3211b00353dc0526b8074b900e108011114020060021673202a031c59d870950c70440080860105a1e88b31931653212b06404a4650a78c70420082c6c384240527b00748300888201002c010940c710801a1ea028280038bebd157c7a22f494d5e1286afa5056f49aada92c5b0c86b498d5643152c4620538654a50c792718e2c204341c06a7a00a4d600f97001e27c03a4100443f008014008579298ad24d15831407c0100f4020af2501363142a83400f0020ada501521a02b69410ec020ae31355a4a02a23400e80201c80415832029e3400e0020aa99015331a2a031c555870950c715361c2a4941541870ab3d11543262a26344a4650a78c715f6262ba9585652809a98d15731429c34c0dc0206a80d4f30149020110d8020048020ae008296f4440806a7900a4d4008958010020010a619014a1a62020413c406a698074ab00e1000110d4020038020d20149e001d51c0240300214701a29033440006a7780a54600f1a20112a00200280214262027e9400d002019804032008284c4c4f92681880413c4a02749344d8c50988d003000805e0100b80209fb1313e49a05a0100b00209e25313949a0560104b86681500402900827494c4e5280960d002800825633409c020950cd02600826c64c4a46801280413031b25c6284a86389819312d31425c6404b4c6c950d00ff0141dc01c4cd8729930e131320a5e6374b0c529598812918f2500373f805276807526009008008498080a23d35437a2282c4250129a9ea5093b4a0a709354dd2589a98a9341a124e3403f406a7600a52500f0fe0110900200180212149a23c6344852808e98a11b31a2326284506388f25011d314236640460c50898c711932023063429c0208a0d011319a246c414898709024d91f320a38636468c6a8b98a51631022a32944863c888c50fc0149d601d2980244c8044020042163353a80504c00707e00903e010428682830ca49700e0fa012078020848cd4e900e0f80120740207400a09500e1ce028250038828ca09300e1cc01c3fc020863d110b61c214936360c6a8498810419b20431e3f8638840108e50141a001e248038828d009100e120010414c507200708f00820c9344106987180a08e00e1c402833c0206a9901021a61c20343380383d8040d219a1c00283340207f80d8df00e1fc3403780503d0040dd00e11401043d8708724d8da31aa1a62041c682818cdd0118fa0031e3f463a7e0c50dc01419801e2240383c80481b0081ee3413cc63a780c70cb01a0f00120680207b0cd4e90140ee0120640207400d0ca01a1cc0283b80207c3d10f731a9ec6203c863c768c70f50211ca03432403c6400d0760081c403431c020799900f21a61c20403180383a8040c50141e0334380068620040ee01b1be0283b46806f00d0740081ba02839c0527300a4e861c1ce92c328652730c50e40151c401237c020720100c819a1c40403140506f80d0ea4961963293a46287280d4e30159c20133800246f0044dd0041f46353e4c407a0d04f118f9de31e3b063a758c50dc01a18601e1cc0240b8040d81a09aa31d3486386580a07200902c01035c682388048150081940281c00206c2500d73201a831c3400806480d06f0081900281b80206780d0c70141aa640350698670100c601a0da010314038690cd0cd01a18802833c020678100d002099c0113340206500d4c800898a010328c68638040c819a18e0403140506598d0c902098c0113100206d2500d93201ac34d34c63a688c70cc0201860341b00240a0040bc02096e01d2c8038578044aa00817e3282a40205f8c50b901a96c0132c4024538020ba19a15c0102b40205d30e0b500917af442f0c6a5d8d08b919a16801e2b00205a8100b501a16e6402d86805a0130b219a1620342b40805730e0ad01495e3352b00805500a4a900414e028304c6a601880be19a1700412cc03e580078ab008950010298010508d049e18e93631c1ac0240980409601402401025406835004069008144f44284c6a4e8c78a00211240341a00204680d09e32013a34c2300804d8cd08b01a1140282500524980d49100e92001c2558704a24b09331511e02a2340244800d09018e12262823c0804681009849612e62a2586284900d48e01591801322c024450020a431a94662027c6824e0c7c9a18f1323142240683380481100810834c2046503901007801a0e202820c6803e00d0770140d401c1c003842bd108431a9066201bc03c3400706e01a0ec028204c803d81007501a0da01c1e80683a00a06e19a0fcc381f526c3918d47c3100f601e1e80383b00707619a0f06351dcc403a80787400e0dc01c1c0080380cd06e19a0e49401c4c803781306d00e0d20401a9870348ca46b31a8d004021d2824324b0821a610032a1fc6503c81007301a0d802a19c05031b100604a006801c0cc038190070636260be9340c40382ea5005b49a0ac6281380801e00a03000e05e01c0b80383031305f49a05a01c0f40681600705d4a60b4934154c501f01002b00e0960340a80381d80d02900e0b694c1692802481003a01405001c1200681380704502006c01c1100681300703901a0ac64c154c802101002501407001c1040682001004d31b07a63412cc50220c704d32609462810c6382599004a31b076634118650230cd8441a00863360e46682830e44f61c09c641130c6e1f18d44931489062011c66e228ca44218f0823141000221e99003b31407231c0f4c68130c703b31a0723340f92801e19303a31a04a3280e06381b0cd03249a05e6340c92801718a02c31a05462809863817a5002e3140586400a4c501519002931a04c3400d188219b0e03149b0606410b4c6c1598d42831484e62009463c32bd34647a20c4c4218529a2f25085c4a08b29351612582b98d4543150a662014863a2881083f02006e02a0d403c1200701601a0340280540380e80a01900e0380340600500fa4b01e31502c3290746280e00441a1948323140600220b18d01519a0263290486281118d42131004031d06c0680b80a01400f02201c03006a04804406008016029035870060ca40b18a010012010020048cd00802000c028010068078ca40e18a01403501c0260280480300880400867de9acf3d119c62133694d661284cb25058649ab0a92c610c6ac098a9803102fc343580682a68cad4918fa8a31e49063a880c50fb01a9b602930803e5280788800e8cc01308c0240800440100400036b 15 5 13 9 1
def qno := qag 9 22 0x7a6805e8801626675884014a68058999949a665284014a665d28201626e1d89994620e1d8718749ae41259904a661d2838d4966352818762c6212b1884a66252998819be1d26a01496004c6a01326608c8182315004c40019285fc686017a2d85e89617a25ed29b614ac5e5287617a25c189b7061c5d5299704a15c1299713265c466d7049ad858716e496584c87617a25a8c856a31ad85e896561c59cc9965321594c556161c58cc4161021d84682016265392815e4ac53989b5a4a0d6d2815a4a0538c8158314539e894f61c554c994f61c5492835231a53d8715018e53c6994e195804c814a7a252c6994a18f8046694601a51c03d4618f005e9b257a24958994262149529b256264f92693e4a14952993c4a0c95299394a04e526b25496494c99363154946852561cca187128320ca0c993031bca0c812d31b4b4c53283104a06812a18f4a006f281a04940812600f49463a01620c45871114a048526d11320c452811d314474c6d1132046cc6b11320460c6918314c44c4111194c446811319a44c63d1118a4446280161c3f126cfc3103f1e890861c42126d08310420085081a0bf1269043144146990419bbf06990218fbf063cfc01b3fc680fe18ebf0628fc01a804c6adc310371e88f531abd4c40f50213d4682dc3203c8698f218fb70668f018f37006cee1a03b463adc18a371258dd18a375870e6496398628e601ab74080e4015b74080e2009b74024dd01a37c022dd004374068dc014805280c332030d280d732035c69ac3320350698d418eb0c668d218e30c082cd02033c022cd008334080c331a310c68ca020b10668c702031c022c4014314020c401a30c03e0131aa98c40a618a2fc668a67a22e4c6ab91a12e5870ba19a2e4082a63202d0680b401a2d4098b400fa98668b101a2c403ca619aab1870ad014ab4080ac008a98052a90042a4020a601429c010a600f004c6a89310225e88a031aa80084a01a0a24c809d1a627463e8919a26c63c8918a2252588a3152286288a61c24d2589331524c06a8a31423c6389002023c0568a0202340268a0092280108a01a22403a014a099d258677a220cc6a8331020c698673202046546719419d8707a49b1e8c407a00f1e80387a02019cc6a743101d06687600f1d00387401a19d2806d3201b4668700261b46686e00e1b40546731a9a1870691949a40806801419c026017a6891e882462618d884244a68918985f49a17d284244a6175282244a61692805a49a8912582431a890c9855320154c542431009063a240210918724061c100c8240326134c6e40320128c6c4a314900c404019b90066c461949006804319b10c63c4018a100022400200912803831a0f4c983831a0ecc683819a0e4638380150906683600f0918822561c0952803249b094c82254a00b8c502e31b094c802c31a894c802931a0a4c52253100946802618f09403824009004c6a1131004463a11496070c541c18a0700221c01a0446521818a06002218014044c681519a05403c111948486281200e044022011948086280261c02c6520b18a02c06a0219a020080080098080500600900806804008808010020040046d600
def qlp := q6p qtm 49 (q9i q43 0x7fe000000000000003f000001fc000000000001ff000006000000781f00f0000000007e078000000000003003ff0000000000000000000000003fffe000000000000fff 0x70f846100288204a1290001143408423650450401000002002040401000800814850031260000001082000100e72118088000000002000030040630c8000400008410cf 49) 11 qno
def qf8 := qis qtm q43 11 qno
def qkb := q1a qtm qqj qk2 q8e 3 7 qbf 416 qf8 #[] qbj qeo qlp
set_option maxHeartbeats 0 in
theorem qj0 : qw qtm qqj qk2 qra q6u (fun t s => q5g 416 qf8 #[] (qbj 0) t s.1 s.2.1) q43 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qee : qgc 0 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q9z : qgc 16 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qbl : qgc 32 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qbh : qgc 48 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qc5 : qgc 64 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qak : qgc 80 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qa0 : qgc 96 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q9b : qgc 112 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q9n : qgc 128 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q9t : qgc 144 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q9k : qgc 160 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q8o : qgc 176 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q94 : qgc 192 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q8w : qgc 208 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q86 : qgc 224 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q9u : qgc 240 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q8y : qgc 256 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q83 : qgc 272 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q88 : qgc 288 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q7w : qgc 304 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q8m : qgc 320 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q98 : qgc 336 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q8c : qgc 352 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q87 : qgc 368 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q7t : qgc 384 16 qkb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q9q : qgc 400 16 qkb = true := by decide +kernel
theorem q8t : qgc 0 416 qkb = true := (@q21 0 208 208 qkb (@q21 0 96 112 qkb (@q21 0 48 48 qkb (@q21 0 16 32 qkb qee (@q21 16 16 16 qkb q9z qbl)) (@q21 48 16 32 qkb qbh (@q21 64 16 16 qkb qc5 qak))) (@q21 96 48 64 qkb (@q21 96 16 32 qkb qa0 (@q21 112 16 16 qkb q9b q9n)) (@q21 144 32 32 qkb (@q21 144 16 16 qkb q9t q9k) (@q21 176 16 16 qkb q8o q94)))) (@q21 208 96 112 qkb (@q21 208 48 48 qkb (@q21 208 16 32 qkb q8w (@q21 224 16 16 qkb q86 q9u)) (@q21 256 16 32 qkb q8y (@q21 272 16 16 qkb q83 q88))) (@q21 304 48 64 qkb (@q21 304 16 32 qkb q7w (@q21 320 16 16 qkb q8m q98)) (@q21 352 32 32 qkb (@q21 352 16 16 qkb q8c q87) (@q21 384 16 16 qkb q7t q9q)))))
theorem qdi : qgc 0 416 qkb = true := q8t
theorem qgh : qvw qra := q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (qlc) qsj) qsb) qod) qh6) qjm) qpk) qia) ql2) qkl) qju) qif) qh1) qhm) qke) qj4) qit) qh4) qkp) qh5) qj5) qhw
set_option maxHeartbeats 0 in
theorem ql0 : qvt qtm q43 qqj 12 := qut (q8i (m:=qtm) (g:=qqj) (w:=36)) qgh q60 qj0 qdi
def qsa := 0xfc0ffffff
abbrev qr4 := qvp &&& qsa
abbrev q5i := q1w qsa qvr [0,1,2,3,6,7,8,9,10,11,5]
def qty := (qsa,q5i,12,qr4)
def qoj : List qw4 := [qtd,qqh,qon,qq9,qmv,qsr,qtw,qrq,qrh,qq1,qo7,qvb,qus,qvl]
def q8a := q3k qoj.toArray 0xed84cdc74e83000003e0000e3d000003d00b487300ed84cdc748e3000d84c0008d4cd74c83e000003e0000e3d0000e3d000003d00b4873000003e0000d3e000003e000003e000584c00000ce00000ce00000ce000b84cdce7483dce4873d4c873e000003d0000e3d000003d0000e3d0000e3d0000e3d00000cd00000cd00000cd00000cd000003d0004873 28 4 7
def qbo : Array Nat := #[0x2a1d4e738b559ceb5ac2a739ce759ce70aa9d56a75454e75ace750400e20,0x29040200200020000000028000,0x148201001000290020000,0x28820205040143006,0x2882020a000,0x29081182040,0x148201001ce001000380000,0x288201c10380143006,0x148407040e00,0x2a8402002000400000000,0x27241010000,0xa4204608000a0186,0xabde9ce3bd38eb2ac759732cc799734debde75d65e67ad439e5935d671de87113d68e9,0x2a94e71d39d6b2d59d6b277ace66759d5346f3bd6f7bdf39cc872bdee,0x2d33d65af2a778e74e73d79d4e69d5ad712c,0x70eb388a7540020000003ad4000000,0x52080400002900080008,0x510400280a180810c,0x29080202304,0xe7394ea1885807430600c,0x29040200000080002800100000,0x2a8402000001000020000,0x27242000200,0x1484004028064600c,0x39def38b5ace75ad60e9cef79d6739d2aa9d56a75411e0728,0x281420040010000100000,0x14e70020080020000,0x138148100800,0x281420020008000080000,0xcd5ad394e3bcaf1de79d675abb9cbbcb3ce650e3d73cd34ad112cea69,0x1671675a713ad3a00100000,0x1ceb1ceab275002000,0x4c99d1ce9d696b4eb59cef7954eace37a9cd99d677bc5ebdee873c,0x1c73ace956750f3c20b2c0,0x61ce77bce2d6b59ceb5ac1d39def3ace73a5553aad4ea81cef7ad6b59cea304781ca0,0x89081060400a0186,0x9c220402806,0x11208080500c8300c,0x789565ab5a4eb46f2b5ef39d34eb39ce79cde09ebdee,0x38e749d4101d6acf780596]
def qgj : Option qw3 := some ⟨[0,12,18,1,7,2,8,20,3,15,21,16,6,13,19,14,9,4,10,22,5,17,23,31],rfl⟩
def qe0 := (0x118844421100843e210485440140b8502c14098501c140b8482c12098484410088401a10050400810088301c0c06830460b0b82c220b0482c0a0b100201c08048203e070981c1a070481c1203100083e01098040a01028000800,40)
def q5m := q1v q5i []
def qbv := qx 0x802f88003c267200190800000c0971000000b0942262000944fb1d20006c8001650005440013200048400102000000000e20002180b801 0x4e6584804014010486402c01c4d2504a94e2e3292a3282631d1c3144604e1601212010423583e34e3c34c3603634034363363433440f453af4438642320422431c100102c0422e34d2a34c2231d2031c0e0120c010243280a0102434c080102634d223292032806012040101c34c100280a01c146421004c0801c0a04c080281604d1204c0e0290c0280601d0401c4434d3034c283291e31d1a31518314020120036f 11 4 13 6 1
def qpq := qag 6 19 0x32c4f2508d29d1990240274634d046b10bd1591a73c34c79e88c9909919b3433468084c8d3011a6aa04258698a8ca411a6a034c4865280ca1018e8234c3862a08c50102684642280981013080148402808098200a0400e8401c0802408dbc0
def qr7 := q6p qsa 40 (q9i q5i 0xf000000000000007c0000007c00000f80000004007c0003820000000079c00383800030ff80000000007f80000000007ff80000000007f 0xf40404243082222740064114c0000108000088c024401030201089080718000000000003b8020208004339110008008088c00000404007 40) 11 qpq
def qg5 := qis qsa q5i 11 qpq
def qiw := q1a qsa qr4 qgj q8a 3 7 qbo 40 qg5 #[] qbv qe0 qr7
set_option maxHeartbeats 0 in
theorem qhx : qw qsa qr4 qgj qoj q5m (fun t s => q5g 40 qg5 #[] (qbv 0) t s.1 s.2.1) q5i 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qen : qgc 0 16 qiw = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qbp : qgc 16 16 qiw = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qae : qgc 32 8 qiw = true := by decide +kernel
theorem q8d : qgc 0 40 qiw = true := (@q21 0 16 24 qiw qen (@q21 16 16 8 qiw qbp qae))
theorem qdy : qgc 0 40 qiw = true := q8d
theorem qge : qvw qoj := q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (q95 (qlc) qsj) qod) qpk) qh1) qit) qjp) qhc) qgk) qky) qj1) qhq) qh0) qkx) qhw
set_option maxHeartbeats 0 in
theorem qj9 : qvt qsa q5i qr4 12 := qut (q8i (m:=qsa) (g:=qr4) (w:=36)) qge q60 qhx qdy
def qsv := 0xfffffffff
abbrev qru := qvp &&& qsv
abbrev q4x := q1w qsv qvr [0,1,2,3,4,6,7,8,9,10,11,5]
def qnc : List qw4 := [qmi,qty]
def qij : Option qw3 := some ⟨[0,12,18,24,1,7,2,8,20,3,15,21,6,13,19,25,14,26,9,4,10,22,5,17],rfl⟩
def qfx := (0x0,0)
def q7i := q1v q4x []
def qbk := qx 0x0 0x0 2 1 1 1 1
def qnv : Nat → Nat × Nat := fun _ => (0,0)
def qs2 := q6p qsv 0 (q9i q4x 0x0 0x0 0) 12 qnv
def qei := qis qsv q4x 12 qnv
def qir := q1a qsv qru qij (fun _ => []) 0 0 #[] 0 qei #[] qbk qfx qs2
set_option maxHeartbeats 0 in
theorem qgv : qw qsv qru qij qnc q7i (fun t s => q5g 0 qei #[] (qbk 0) t s.1 s.2.1) q4x 12 = true := by decide +kernel
theorem qfn : qgc 0 0 qir = true := rfl
theorem qk1 : qvw qnc := q95 (q95 (qlc) qj9) ql0
set_option maxHeartbeats 0 in
theorem qjc : qvt qsv q4x qru 13 := qut (q8i (m:=qsv) (g:=qru) (w:=36)) qk1 (fun _ _ h => False.elim (List.not_mem_nil h)) qgv qfn
def q34 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 10]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [1, 17]⟩, ⟨.not, [18]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [4, 20]⟩, ⟨.or, [2, 22]⟩, ⟨.and, [21, 23]⟩], 24⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbr : PEqualNP.MetaComplexity.FanInTwo q34 := by
  intro g hg
  simp only [q34, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 q34 := by
  have h : ∀ j : Fin q34.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt q34 j.val).inputs, i < 12 + j.val := by
    decide
  intro j hj
  exact h ⟨j, hj⟩
end PEqualNP.Outside.V_meta_125231__k13_aux
open PEqualNP.Outside.V_meta_125231__k13_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125231__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10086619535 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10086619535 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  constructor
  · refine ⟨q34, qbr, q14, by decide, ?_⟩
    decide +kernel
  · intro C hfan _ hrep
    by_contra hlt
    have hle : C.size ≤ 12 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
    let raw : List (BitVec (6 * 6)) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
    let target : BitVec (6 * 6) := 0x25935998f
    let stock : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820, 0xfc0000000]
    have checked : qvt (qjf (6 * 6)) stock target.toNat 13 :=
      qcw (by decide +kernel) (by decide +kernel) (by decide +kernel) qjc
    have root := qz (raw := raw.map BitVec.toNat) (by decide +kernel) checked
    exact q70 raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
      ⟨C, hfan, hle, hrep⟩
