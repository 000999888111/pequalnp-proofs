import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124978__k13_aux
def q21l (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def qxj (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := q21l packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)
def q15e (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem qoq {start count i : Nat} {check : Nat → Bool}
    (h : q15e start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && q15e (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem qa9 {start left right : Nat} {check : Nat → Bool}
    (a : q15e start left check = true)
    (b : q15e (start + left) right check = true) :
    q15e start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && q15e (start + 1) (left + right) check) = true
    change (check start && q15e (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
def q102 (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def q16r (base : List Nat) (fuel remNot token : Nat) :
    (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, remNot, q102 base token, [])
def qyi (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def qty (mask token : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, remNot, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      let nextRem := if op == 2 then remNot - 1 else remNot
      some (fuel - 1, nextRem, qyi w rest, (w, x, y) :: history)
def q19v (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep
def q19r (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed
def qqc (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (q19r mask stock seen word)) words) []
def qkt (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then q19r mask stock (q19r mask stock seen a) b else seen))
    history start
def qn4 (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  qkt mask stock history (qqc mask stock words)
def q1ik (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def q18e (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if q1ik mask word then count + 1 else count) words
def qsw (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w
def qfl (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  qsw mask bank a && qsw mask bank b && (w == a &&& b || w == a ||| b)
def qh3 (mask : Nat) (bank : List Nat) (w a : Nat) : Bool :=
  qsw mask bank a && (w == mask ^^^ a)
def qfg (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : (List Nat × Nat) :=
  List.rec (motive := fun _ => List Nat → (List Nat × Nat)) (fun _ => ([], 0))
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !qsw mask bank v then
        if qfl mask bank v (a &&& mask) (b &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2)
        else if qh3 mask bank v (a &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2 + 1)
        else next bank
      else next bank) recipes bank
def qpq (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - q18e mask ws
     if remaining < lower then
       let start := qqc mask stock ws
       if start.length + remaining < lower then
         let needed := qkt mask stock history start
         if needed.length + remaining < lower then
           let r := qfg mask needed history.reverse stock
           (r.2 + remNot ≤ boundNb) && (r.1.length + remaining < lower) &&
             ws.all (fun w => qsw mask (r.1 ++ stock) (w &&& mask))
         else false
       else false
     else false)
def qo8 (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => qpq target state bound || later) bounds
def qit (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def qny (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a b, qit mask bank a ∧ qit mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)
def qrc (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a, qit mask bank a ∧ out = mask ^^^ a
def q1ir (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  qrc mask bank out ∨ qny mask bank out
def qs3 (mask : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | _, [] => True
  | 0, w :: ws => qny mask roots w ∧ qs3 mask (w :: roots) 0 ws
  | nb + 1, w :: ws =>
      (qny mask roots w ∧ qs3 mask (w :: roots) (nb + 1) ws) ∨
      (qrc mask roots w ∧ qs3 mask (w :: roots) nb ws)
def q22h (nb mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, qs3 mask roots nb values →
    qit mask (values ++ roots) target → minimum ≤ values.length
def q22p (bounds : List (Nat × Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, q22h bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1
theorem qnh (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem qc4 {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, qit mask big x)
    (av : qit mask small w) : qit mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
theorem qb9 {mask : Nat} {roots values : List Nat} {nb1 nb2 : Nat}
    (hle : nb1 ≤ nb2) (h : qs3 mask roots nb1 values) :
    qs3 mask roots nb2 values := by
  induction values generalizing roots nb1 nb2 with
  | nil => trivial
  | cons w ws ih =>
    cases nb1 with
    | zero =>
      cases nb2 with
      | zero => exact h
      | succ nb2 => exact Or.inl ⟨h.1, ih (Nat.zero_le _) h.2⟩
    | succ nb1 =>
      cases nb2 with
      | zero => omega
      | succ nb2 =>
        rcases h with ⟨gm, tl⟩ | ⟨gn, tl⟩
        · exact Or.inl ⟨gm, ih hle tl⟩
        · exact Or.inr ⟨gn, ih (by omega) tl⟩
theorem qa6 {nb mask : Nat} {roots : List Nat} {target m1 m2 : Nat}
    (hle : m1 ≤ m2) (h : q22h nb mask roots target m2) :
    q22h nb mask roots target m1 :=
  fun values build hit => Nat.le_trans hle (h values build hit)
theorem qof {bound : (Nat × Nat × List Nat × Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    (old : q22p bounds)
    (new : q22h bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1) :
    q22p (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def q1n3 (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j
theorem qwl {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, qit n bank (f v))
    {values : List Nat} (h : qs3 m roots nb values) :
    qs3 n bank nb (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, qit n bank (f v))
      (h : qit m roots v) : qit n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  have stepSup {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qit n bank (f u)) :
      ∀ w ∈ v :: roots, qit n (f v :: bank) (f w) := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact qc4 (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (src _ hw)
  have mapMono {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qit n bank (f u))
      (gm : qny m roots v) : qny n bank (f v) := by
    rcases gm with ⟨a, b, ha, hb, eq | eq⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inl (eq ▸ meet a b)⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inr (eq ▸ join a b)⟩
  have mapNot {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qit n bank (f u))
      (gn : qrc m roots v) : qrc n bank (f v) := by
    rcases gn with ⟨a, ha, eq⟩
    exact ⟨f a, av src ha, eq ▸ invert a⟩
  induction values generalizing roots bank nb with
  | nil => trivial
  | cons v vs ih =>
    cases nb with
    | zero =>
      exact ⟨mapMono supply h.1, ih (stepSup supply) h.2⟩
    | succ nb =>
      rcases h with ⟨gm, tl⟩ | ⟨gn, tl⟩
      · exact Or.inl ⟨mapMono supply gm, ih (stepSup supply) tl⟩
      · exact Or.inr ⟨mapNot supply gn, ih (stepSup supply) tl⟩
theorem q15h {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, qit n bank (f v))
    (bound : q22h nb n bank (f goal) minimum) :
    q22h nb m roots goal minimum := by
  intro values build hit
  suffices qit n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (qwl f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact qc4 (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)
theorem qgz {mask nb : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, qit mask big w) (build : qs3 mask small nb values) :
    qs3 mask big nb values := by
  simpa using qwl id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply build
theorem qna {nb mask goal minimum : Nat} {old new : List Nat}
    (lower : q22h nb mask old goal minimum) (supply : ∀ w ∈ new, qit mask old w) :
    q22h nb mask new goal minimum := by
  apply q15h id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower
def qt9 (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask
def q1zw (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b
theorem qo4 (d : Bool) (a b : Nat) : q1zw d a b = q1zw d b a := by
  cases d <;> simp [q1zw, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Nat}
def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ qt9 mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ qt9 mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ qt9 mask a ∧ qt9 mask b ∧ a ≠ b ∧
      q1zw d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (q1zw d a b) U))
theorem LiveWord.stop {target : Nat} (hp : qt9 mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qt9 mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : qt9 mask a) (hb : qt9 mask b) (hab : a ≠ b)
    (hfresh : q1zw d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q1zw d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : qt9 mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qt9 mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : qt9 mask a) (hb : qt9 mask b) (hab : a ≠ b)
      (hfresh : q1zw d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q1zw d a b) U)),
      motive k t (insert (q1zw d a b) U) tail →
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
theorem qfu {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, qt9 mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem qo7 {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : q1zw d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def q20l (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬qt9 mask w
def qlo (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  ∃ a ∈ ws, qt9 mask a ∧ w = mask ^^^ a
def qi8 (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ qt9 mask a ∧ qt9 mask b ∧
    a ≠ b ∧ out = q1zw d a b
theorem qoh {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q20l mask w z ∨ qi8 mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ LiveWord mask target k' t S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := qfu h z hm
      rcases hz with hr | ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (q1zw d a b)
        have ht : LiveWord mask target k t (insert (q1zw d a b) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : q1zw d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, LiveWord.binary pa pb hab hf ht,
          by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
theorem qre {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q20l mask w z ∨ qlo mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ t' ≤ t + 1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := qfu h z hm
      rcases hz with hr | ⟨a, ha, hp', eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (mask ^^^ a)
        have ht : LiveWord mask target k t (insert (mask ^^^ a) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, Nat.le_refl _, LiveWord.unary hp' hf ht,
          by simpa using And.intro ha hu⟩
  · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
def q22s (mask word : Nat) : Prop := word &&& mask = word
theorem qcd {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, q22s mask w) (aw : qit mask bank word) :
    q22s mask word := by
  rcases aw with rfl | rfl | hw
  · simp [q22s]
  · simp [q22s]
  · exact all _ hw
theorem qye {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q22s mask w) (g : q1ir mask bank out) :
    q22s mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have ma := qcd all ha
    unfold q22s at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := qcd all ha
    have mb := qcd all hb
    simp only [q22s] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := qcd all ha
    have mb := qcd all hb
    unfold q22s at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
theorem qdi {bank : List Nat}
    (all : ∀ w ∈ bank, q22s mask w) (d : Bool) {a b : Nat}
    (ha : qit mask bank a) (hb : qit mask bank b) :
    q20l mask bank (q1zw d a b) ∨ qi8 mask bank (q1zw d a b) := by
  have c0 : q20l mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q20l mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : qit mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ qt9 mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := qcd all ha
  have mb : b &&& mask = b := qcd all hb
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
  · rw [qo4]
    cases d
    · exact Or.inl (by simpa [q1zw] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q1zw, hz] using c0)
      · exact Or.inl (by simpa [q1zw, hm] using cm)
      · exact Or.inl (by simpa [q1zw, q20l] using (Or.inl hv : q20l mask bank b))
  · rw [hma, qo4]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q1zw, hz] using c0)
      · exact Or.inl (by simpa [q1zw, hm] using cm)
      · exact Or.inl (by simpa [q1zw, mb, q20l] using (Or.inl hv : q20l mask bank b))
    · exact Or.inl (by simpa [q1zw, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [q1zw] using c0)
    · exact Or.inl (by simpa [q1zw, q20l] using (Or.inl ha' : q20l mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [q1zw, ma, q20l] using (Or.inl ha' : q20l mask bank a))
    · exact Or.inl (by simpa [q1zw, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [q1zw, q20l] using (Or.inl ha' : q20l mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem q3t {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q22s mask w) (gate : qny mask bank out) :
    q20l mask bank out ∨ qi8 mask bank out := by
  rcases gate with ⟨a, b, ha, hb, h | h⟩
  · subst out; exact qdi all false ha hb
  · subst out; exact qdi all true ha hb
theorem qay {bank : List Nat} {out : Nat}
    (gate : qrc mask bank out) :
    q20l mask bank out ∨ qlo mask bank out := by
  have c0 : q20l mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q20l mask bank mask := Or.inr fun h => h.2 rfl
  rcases gate with ⟨a, ha, rfl⟩
  by_cases zh : a = 0
  · subst zh; exact Or.inl (by simpa using cm)
  by_cases mh : a = mask
  · subst mh; exact Or.inl (by simpa using c0)
  exact Or.inr ⟨a, (ha.resolve_left zh).resolve_left mh, ⟨zh, mh⟩, rfl⟩
theorem q45 {roots values : List Nat} {nb : Nat}
    (all : ∀ w ∈ roots, q22s mask w) (builds : qs3 mask roots nb values)
    (hit : qit mask (values ++ roots) target) (p : qt9 mask target) :
    ∃ k t S, k ≤ values.length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots nb with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have ht : qit mask (ws ++ w :: roots) target :=
      Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    have stepMono {nb' : Nat} (gm : qny mask roots w)
        (tl : qs3 mask (w :: roots) nb' ws) (hle : nb' ≤ nb) :
        ∃ k t S, k ≤ (w :: ws).length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ u ∈ S, u ∈ roots := by
      have next : ∀ v ∈ w :: roots, q22s mask v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact qye all (Or.inr gm)
        · exact all _ hv
      obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
      have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
      obtain ⟨k', S', hk', hl, hsub⟩ := qoh live (q3t all gm) available
      exact ⟨k', t, S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
    cases nb with
    | zero =>
      exact stepMono builds.1 builds.2 (Nat.le_refl 0)
    | succ nb =>
      rcases builds with ⟨gm, tl⟩ | ⟨gn, tl⟩
      · exact stepMono gm tl (Nat.le_refl _)
      · have next : ∀ v ∈ w :: roots, q22s mask v := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact qye all (Or.inl gn)
          · exact all _ hv
        obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
        have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
        obtain ⟨k', t', S', hk', htn, hl, hsub⟩ := qre live (qay gn) available
        exact ⟨k', t', S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
theorem qhs {x w : Nat} {ws : List Nat} :
    x ∈ qyi w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [qyi]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: qyi w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem qc7 {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (qyi w ws).Nodup := by
  induction ws with
  | nil => simp [qyi]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: qyi w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [qhs, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem qh2 (w : Nat) (ws : List Nat) :
    (qyi w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [qhs]
theorem qm9 {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
theorem qal {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    q19v a b op keep % 4 = keep ∧
    q19v a b op keep / 4 % 3 = op ∧
    q19v a b op keep / (4 * 3 * 64) = a ∧
    q19v a b op keep / (4 * 3) % 64 = b := by
  unfold q19v
  omega
def q1dm (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w
theorem q13n {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (q1dm save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem qxz (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ q1dm save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem q1xx {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (q1dm (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [q1dm, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [q1dm, hw, qm9 nd, eq]
theorem qr6 {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (q1dm (decide (b ∈ U)) b (q1dm (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := q1xx nd eq
  rw [x] at h
  exact q1xx (q13n nd _ _) h
theorem q1vo {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem qut {mask fuel remNot a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hr : remNot ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : qt9 mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    qty mask (q19v a a 2 keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot - 1, qyi (mask ^^^ x) (q1dm (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := qal (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [qty, ke, op, aa, bb, hx]
  simp [hf, hr, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, q1dm]
theorem qrp {mask fuel remNot a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : qt9 mask (q1zw d x y)) (fresh : q1zw d x y ∉ ws) :
    qty mask (q19v a b (if d then 1 else 0) keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot, qyi (q1zw d x y)
        (q1dm (keep.testBit 1) y (q1dm (keep.testBit 0) x ws)),
        (q1zw d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := qal (a := a) hb64 oh hk
  simp only [qty, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, q1dm, q1zw, qt9]
def qwq (mask : Nat) (target : Nat)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.2.1.Nodup ∧ ∃ k, k ≤ state.1 ∧ LiveWord mask target k state.2.1 state.2.2.1.toFinset
def q1f3 (mask : Nat) (state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.2.1.length ∧
    ((a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    qty mask (q19v a b op keep) state = some child
theorem qkq {mask fuel u k : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k u (insert (mask ^^^ x) U)) :
    ∃ child, q1f3 mask (fuel, u + 1, ws, history) child ∧ qwq mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := q1vo xm
  have p := qfu tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by unfold keep; cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := q1dm save x ws
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, u, qyi (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, Nat.succ_ne_zero u, keepLt⟩, ?_⟩, ?_⟩
  · have eq := qut (fuel := fuel) (remNot := u + 1) (history := history) ha (by omega)
      (by omega) (Nat.succ_ne_zero u) keepLt hx p fn
    rw [keepBit] at eq
    simpa [child] using eq
  · refine ⟨qc7 (q13n nd save x) (fun h => fn (qxz save x ws _ h)),
      k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k u (qyi (mask ^^^ x) rest).toFinset
    rw [qh2, q1xx nd he]
    exact tail
theorem qeq {mask fuel remNot k : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : q1zw d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k remNot (insert (q1zw d x y) U)) :
    ∃ child, q1f3 mask (fuel, remNot, ws, history) child ∧ qwq mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := q1vo xm
  have hy : ws.getD b 0 = y := q1vo ym
  let v := q1zw d x y
  have p := qfu tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep; cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := q1dm saveY y (q1dm saveX x ws)
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, remNot, qyi v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := qrp (fuel := fuel) (remNot := remNot) (history := history) d hab hb (by omega)
      (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨qc7 (q13n (q13n nd saveX x) saveY y)
      (fun h => fn (qxz saveX x ws _ (qxz saveY y _ _ h))), k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k remNot (qyi v rest).toFinset
    rw [qh2, qr6 nd xy he]
    exact tail
theorem qok {mask : Nat} {target : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.2.1.length ≤ 64) (h : qwq mask target state) :
    (state.2.1 = 0 ∧ target ∈ state.2.2.1) ∨
      ∃ child, q1f3 mask state child ∧ qwq mask target child := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨nd, k, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨rt, eq, _⟩ := live
    left
    refine ⟨rt, ?_⟩
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u, U, x, rfl, eq, px, fresh, tail⟩ | ⟨U, x, y, d, eq, px, py, xy, fresh, tail⟩
    · exact qkq nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← q1vo xm, same, q1vo ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact qeq nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : q1zw d y x ∉ insert y (insert x U) := by
        rw [qo4 d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k remNot (insert (q1zw d y x) U) := by
        rw [qo4 d y x]; exact tail
      exact qeq nd width cap eq' xy.symm (by omega) fresh' tail'
theorem qbh (base : List Nat) (token : Nat) : (q102 base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then q102 ws (token >>> 1)
      else w :: q102 ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem q143 (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (q102 base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [q102]⟩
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
    · change (if code &&& 1 == 0 then q102 ws (code >>> 1)
        else w :: q102 ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem qtz {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : q1n3 i j mask)
    (all : ∀ w ∈ S, q1n3 i j w) : q1n3 i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [q1n3, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [q1n3, q1zw, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem qci {i : Nat} (mt : q22s mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def q1d7 (rows : Nat) : Nat := 2 ^ rows - 1
theorem q22n (v : BitVec rows) : (~~~v).toNat = q1d7 rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem qdp (bank : List (BitVec rows)) (i : Nat) :
    qit (q1d7 rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def qv8 (m g : Nat) : Nat → Nat → Finset Nat → Prop
  | 0, _, s => g ∈ s
  | n + 1, 0, s => qv8 m g n 0 s ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qv8 m g n 0 (insert (q1zw d a b) s))
  | n + 1, t + 1, s => qv8 m g n (t + 1) s ∨
      (∃ a ∈ s, qv8 m g n t (insert (m ^^^ a) s)) ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qv8 m g n (t + 1) (insert (q1zw d a b) s))
theorem qqy {m g : Nat} {n t : Nat} {s q : Finset Nat} (sub : s ⊆ q)
    (h : qv8 m g n t s) : qv8 m g n t q := by
  induction n generalizing t s q with
  | zero => exact sub h
  | succ n ih =>
    cases t with
    | zero =>
      rcases h with h | ⟨a, ha, b, hb, d, h⟩
      · exact Or.inl (ih sub h)
      · exact Or.inr ⟨a, sub ha, b, sub hb, d, ih (Finset.insert_subset_insert _ sub) h⟩
    | succ t =>
      rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
      · exact Or.inl (ih sub h)
      · exact Or.inr (Or.inl ⟨a, sub ha, ih (Finset.insert_subset_insert _ sub) h⟩)
      · exact Or.inr (Or.inr ⟨a, sub ha, b, sub hb, d, ih (Finset.insert_subset_insert _ sub) h⟩)
theorem qgp {m g : Nat} {n t1 t2 : Nat} {s : Finset Nat} (hle : t1 ≤ t2)
    (h : qv8 m g n t1 s) : qv8 m g n t2 s := by
  induction n generalizing t1 t2 s with
  | zero => exact h
  | succ n ih =>
    cases t1 with
    | zero =>
      cases t2 with
      | zero => exact h
      | succ t2 =>
        rcases h with h | ⟨a, ha, b, hb, d, h⟩
        · exact Or.inl (ih (Nat.zero_le _) h)
        · exact Or.inr (Or.inr ⟨a, ha, b, hb, d, ih (Nat.zero_le _) h⟩)
    | succ t1 =>
      cases t2 with
      | zero => omega
      | succ t2 =>
        rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
        · exact Or.inl (ih hle h)
        · exact Or.inr (Or.inl ⟨a, ha, ih (by omega) h⟩)
        · exact Or.inr (Or.inr ⟨a, ha, b, hb, d, ih hle h⟩)
abbrev qsx (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m
def q1wj (m : Nat) (s : Finset Nat) := s.filter (qsx m)
def qmt (m : Nat) (s : Finset Nat) := s.image fun w => w &&& m
theorem q230 {m a : Nat} {s : Finset Nat} (ha : a ∉ s) :
    (q1wj m (insert a s)).card = (q1wj m s).card + (if qsx m a then 1 else 0) := by
  by_cases f : qsx m a <;> simp [q1wj, Finset.filter_insert, f, ha]
theorem q232 (m a : Nat) (s : Finset Nat) :
    (q1wj m (insert a s)).card ≤ (q1wj m s).card + (if qsx m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [q230 old]
theorem q22z (m a : Nat) (s : Finset Nat) :
    qmt m (insert a s) = insert (a &&& m) (qmt m s) := Finset.image_insert ..
theorem q21t {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem q16o (m a b : Nat) (d : Bool) :
    q1zw d a b &&& m = q1zw d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [q1zw, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem q22x {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    qsx m (mask ^^^ a) ↔ qsx m a := by
  unfold qsx
  rw [q21t sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
theorem q22m {m a b : Nat} {d : Bool} (ha : qsx m a) (hb : qsx m b) :
    qsx m (q1zw d a b) := by
  unfold qsx at *
  rw [q16o]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [q1zw, ha, hb]
theorem q19p {m a b : Nat} {d : Bool} (h : qsx m a ∨ qsx m b) :
    q1zw d a b &&& m = 0 ∨ q1zw d a b &&& m = m ∨
      q1zw d a b &&& m = a &&& m ∨ q1zw d a b &&& m = b &&& m := by
  rw [q16o]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := qnh m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha | ha) | (hb | hb) <;> cases d <;>
    simp [q1zw, *, top1, top2, right1, right2]
def qeh (m : Nat) (s : Finset Nat) := insert 0 (insert m (qmt m s))
theorem qo5 {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat)
    (submask : mask &&& m = m) (properGoal : ¬ qsx m goal) :
    ∃ n, n + (q1wj m s).card ≤ k ∧ qv8 m (goal &&& m) n t (qeh m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0, ?_, ?_⟩
    · simp only [q1wj, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ qeh m {goal}
      simp [qeh, qmt]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n, cap, built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [q230 nn] at cap
    have card := q232 m a u
    have old : a &&& m ∈ qeh m (insert a u) := by simp [qeh, q22z]
    by_cases f : qsx m a
    · have ff := (q22x submask a).mpr f
      simp only [f, ff, ite_true] at cap card
      refine ⟨n, by omega, qgp (Nat.le_succ t) (qqy ?_ built)⟩
      intro w hw
      simp only [qeh, q22z, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (q22x submask a).mp f
      simp only [f, nf, ite_false] at cap card
      refine ⟨n + 1, by omega, Or.inr (Or.inl ⟨_, old, qqy ?_ built⟩)⟩
      intro w hw
      simp only [qeh, q22z, Finset.mem_insert] at hw ⊢
      rw [q21t submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := q1zw d a b
    obtain ⟨n, cap, built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (q1wj m (insert v u)).card ≤ k at cap
    rw [q230 nn] at cap
    have ca := q232 m a (insert b u)
    have cb := q232 m b u
    by_cases simple : qsx m a ∨ qsx m b
    · have budget : n + (q1wj m (insert a (insert b u))).card ≤ k + 1 := by
        by_cases fa : qsx m a <;> by_cases fb : qsx m b <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | have vf : qsx m v := q22m fa fb; simp only [vf, ite_true] at cap; omega | omega | tauto
      refine ⟨n, budget, qqy ?_ built⟩
      intro w hw
      simp only [qeh, q22z, Finset.mem_insert] at hw ⊢
      rcases hw with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := q19p (d := d) simple
        tauto
      · tauto
    · have fa : ¬qsx m a := fun h => simple (Or.inl h)
      have fb : ¬qsx m b := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have ha : a &&& m ∈ qeh m (insert a (insert b u)) := by simp [qeh, q22z]
      have hb : b &&& m ∈ qeh m (insert a (insert b u)) := by simp [qeh, q22z]
      have sub : qeh m (insert v u) ⊆ insert (q1zw d (a &&& m) (b &&& m))
          (qeh m (insert a (insert b u))) := by
        intro w hw
        simp only [qeh, q22z, Finset.mem_insert] at hw ⊢
        rw [q16o] at hw
        tauto
      refine ⟨n + 1, by omega, ?_⟩
      cases t with
      | zero => exact Or.inr ⟨a &&& m, ha, b &&& m, hb, d, qqy sub built⟩
      | succ t => exact Or.inr (Or.inr ⟨a &&& m, ha, b &&& m, hb, d, qqy sub built⟩)
theorem qah {mask : Nat} {bank : List Nat} {v : Nat} :
    qsw mask bank v = true ↔ qit mask bank v := by
  simp [qsw, qit, or_assoc]
theorem q6 {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : qfl mask bank v a b = true) : qny mask bank v := by
  simp only [qfl, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, qah] at h
  exact ⟨a, b, h.1.1, h.1.2, h.2⟩
theorem qc {mask : Nat} {bank : List Nat} {v a : Nat}
    (h : qh3 mask bank v a = true) : qrc mask bank v := by
  simp only [qh3, Bool.and_eq_true, beq_iff_eq, qah] at h
  exact ⟨a, h.1, h.2⟩
theorem q4 (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) :
    let r := qfg mask needed recipes bank
    qs3 mask bank r.2 r.1 := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change
      (let v := w &&& mask
       let res :=
         if needed.contains v && !qsw mask bank v then
           if qfl mask bank v (a &&& mask) (b &&& mask) then
             let r := qfg mask needed recipes (v :: bank)
             (v :: r.1, r.2)
           else if qh3 mask bank v (a &&& mask) then
             let r := qfg mask needed recipes (v :: bank)
             (v :: r.1, r.2 + 1)
           else qfg mask needed recipes bank
         else qfg mask needed recipes bank
       qs3 mask bank res.2 res.1)
    dsimp only
    split
    · split
      · rename_i _ hm
        have htl := ih ((w &&& mask) :: bank)
        have hgm := q6 hm
        dsimp only at htl ⊢
        cases hr : (qfg mask needed recipes ((w &&& mask) :: bank)).2 with
        | zero => rw [hr] at htl; exact ⟨hgm, htl⟩
        | succ n => rw [hr] at htl; exact Or.inl ⟨hgm, htl⟩
      · split
        · rename_i _ _ hn
          exact Or.inr ⟨qc hn, ih ((w &&& mask) :: bank)⟩
        · exact ih bank
    · exact ih bank
theorem qkm (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    q18e mask words = (q1wj mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : q1ik mask w = true ↔ qsx mask w := by
      simp [q1ik, qsx]
    change (if q1ik mask w then q18e mask ws + 1 else q18e mask ws) = _
    rw [List.toFinset_cons, q230 fresh, ih nd.2]
    by_cases h : qsx mask w
    · simp [h, bool.mpr h]
    · have no : q1ik mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
theorem qgw {mask nb1 nb2 : Nat} {roots first second : List Nat}
    (left : qs3 mask roots nb1 first)
    (right : qs3 mask (first ++ roots) nb2 second) :
    qs3 mask roots (nb1 + nb2) (first ++ second) := by
  have permWeak {nb : Nat} {bank other vals : List Nat} (perm : bank.Perm other)
      (h : qs3 mask bank nb vals) : qs3 mask other nb vals :=
    qgz (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h
  induction first generalizing roots nb1 with
  | nil => exact qb9 (Nat.le_add_left nb2 nb1) right
  | cons w ws ih =>
    have right' : qs3 mask (ws ++ w :: roots) nb2 second :=
      permWeak (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right
    cases nb1 with
    | zero =>
      have tl := ih left.2 right'
      cases nb2 with
      | zero => exact ⟨left.1, tl⟩
      | succ nb2 => exact Or.inl ⟨left.1, tl⟩
    | succ nb1 =>
      rw [Nat.succ_add]
      rcases left with ⟨gm, ltl⟩ | ⟨gn, ltl⟩
      · exact Or.inl ⟨gm, by simpa [Nat.succ_add] using ih ltl right'⟩
      · exact Or.inr ⟨gn, ih ltl right'⟩
theorem qbn {mask goal n t : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : qv8 mask goal n t pool) (supply : ∀ w ∈ pool, qit mask bank w) :
    ∃ values, values.length ≤ n ∧ qs3 mask bank t values ∧
      qit mask (values ++ bank) goal := by
  induction n generalizing t pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have addMono {w : Nat} (g : qny mask bank w)
        (tail : qv8 mask goal n t (insert w pool)) :
        ∃ values, values.length ≤ n + 1 ∧ qs3 mask bank t values ∧
          qit mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, qit mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact qc4 (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · cases t with
        | zero => exact ⟨g, build⟩
        | succ t => exact Or.inl ⟨g, build⟩
      · rcases hit with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    cases t with
    | zero =>
      rcases h with h | ⟨a, ha, b, hb, d, h⟩
      · obtain ⟨values, cap, build, hit⟩ := ih h supply
        exact ⟨values, by omega, build, hit⟩
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [q1zw]⟩ h
    | succ t =>
      rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
      · obtain ⟨values, cap, build, hit⟩ := ih h supply
        exact ⟨values, by omega, build, hit⟩
      · have growing : ∀ v ∈ insert (mask ^^^ a) pool, qit mask ((mask ^^^ a) :: bank) v := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inr (Or.inr List.mem_cons_self)
          · exact qc4 (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
        obtain ⟨values, budget, build, hit⟩ := ih h growing
        refine ⟨(mask ^^^ a) :: values, by simp only [List.length_cons]; omega,
          Or.inr ⟨⟨a, supply a ha, rfl⟩, build⟩, ?_⟩
        rcases hit with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [q1zw]⟩ h
theorem qn {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {bound : (Nat × Nat × List Nat × Nat × Nat)}
    (known : q22h bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1)
    (submask : mask &&& bound.2.1 = bound.2.1)
    (viable : qwq mask target state) :
    qpq target state bound = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k remNot ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let r := qfg cut (qn4 cut stock ws history) history.reverse stock
  change (decide (remNot ≤ boundNb) && (target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - q18e cut ws < minimum then
      if (qqc cut stock ws).length + (fuel - q18e cut ws) < minimum then
        if (qn4 cut stock ws history).length + (fuel - q18e cut ws) < minimum then
          decide (r.2 + remNot ≤ boundNb) &&
            decide (r.1.length + (fuel - q18e cut ws) < minimum) &&
            ws.all (fun w => qsw cut (r.1 ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨_, goalEq⟩, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at scan
  obtain ⟨⟨notFit, length⟩, sources⟩ := scan
  have pn : ¬qsx cut target := by simpa [qsx, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := qo5 live cut submask pn
  rw [← qkm cut nd] at hn
  change n + q18e cut ws ≤ k at hn
  have supply : ∀ w ∈ qeh cut ws.toFinset, qit cut (r.1 ++ stock) w := by
    intro w hw
    simp only [qeh, qmt, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact qah.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := qbn build supply
  have rBuilt : qs3 cut stock r.2 r.1 := q4 cut _ history.reverse stock
  have both := qb9 notFit (qgw rBuilt built)
  have hit : qit cut ((r.1 ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact qc4 (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (r.1 ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem q2e {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (known : q22p bounds) (submask : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (viable : qwq mask target state) :
    qo8 target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (qpq target state bound || qo8 target bounds state) = false
    rw [qn (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
def qrt (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem q13j (f : (Fin rows → Bool)) (i : Fin rows) :
    (qrt f).getLsbD i.val = f i := by
  simp only [qrt, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem q187 (a b : (Fin rows → Bool)) :
    qrt (fun i => a i && b i) = qrt a &&& qrt b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, q13j a ⟨i, hi⟩, q13j b ⟨i, hi⟩, q13j _ ⟨i, hi⟩]
theorem q1bm (a b : (Fin rows → Bool)) :
    qrt (fun i => a i || b i) = qrt a ||| qrt b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, q13j a ⟨i, hi⟩, q13j b ⟨i, hi⟩, q13j _ ⟨i, hi⟩]
def qzz (f : (Fin rows → Bool)) : Nat := (qrt f).toNat
def q1to (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  qzz fun i => word.testBit (sourceIndex i).val
theorem q14f : qzz (fun _ : Fin rows => false) = 0 := by
  have eq : qrt (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [q13j _ ⟨i, hi⟩]
    simp
  simp [qzz, eq]
theorem qqb (sourceIndex : Fin rows → Fin rows) : q1to sourceIndex 0 = 0 := by
  simpa [q1to] using (q14f (rows := rows))
theorem qys (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1to sourceIndex (a &&& b) = q1to sourceIndex a &&& q1to sourceIndex b := by
  simp only [q1to, Nat.testBit_and, qzz, q187, BitVec.toNat_and]
theorem q112 (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1to sourceIndex (a ||| b) = q1to sourceIndex a ||| q1to sourceIndex b := by
  simp only [q1to, Nat.testBit_or, qzz, q1bm, BitVec.toNat_or]
theorem qsu (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1to sourceIndex (a ^^^ b) = q1to sourceIndex a ^^^ q1to sourceIndex b := by
  have eq : qrt (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      qrt (fun i => a.testBit (sourceIndex i).val) ^^^
      qrt (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, q13j _ ⟨i, hi⟩, q13j _ ⟨i, hi⟩, q13j _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [q1to, qzz, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem q7 (sourceIndex : Fin rows → Fin rows)
    {nb oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : q22h nb oldMask bank src minimum)
    (masks : q1to sourceIndex newMask = oldMask)
    (goal : q1to sourceIndex dst = src)
    (supply : ∀ w ∈ roots, qit oldMask bank (q1to sourceIndex w)) :
    q22h nb newMask roots dst minimum := by
  apply q15h (q1to sourceIndex) (qqb sourceIndex) masks
    (fun w => by rw [qsu, masks]) (qys sourceIndex) (q112 sourceIndex) supply
  rwa [goal]
theorem qy4 (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (q1to sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  q13j _ i
theorem qdl (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (q1to sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (qrt _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem qyc (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : q22s (q1d7 rows) a) (bb : q22s (q1d7 rows) b)
    (eq : q1to sourceIndex a = q1to sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [qy4, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, q1d7, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
theorem q1v8 (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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
theorem q21k (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q226 (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q22v (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q22y (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
def qr5 (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem qso {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : qr5 goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := q1zw op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (qo7 tail).2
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
    · exact q1v8 goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q21k a b e i h1 h2 h3) (fun e i h1 h2 h3 => q226 a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact q1v8 goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q22v a b e i h1 h2 h3) (fun e i h1 h2 h3 => q22y a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)
theorem qn7 {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
        · exact ⟨a, Finset.mem_insert_self .., q21k a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q226 a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., q22v a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q22y a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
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
def qrx (w : (Nat × Nat × Nat)) : Nat := w.1
def qvy (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
def qck (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p && !w.testBit n) &&
    stock.all (fun x => x == w || !x.testBit p || x.testBit n)
theorem q2n {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : qvy mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    qrx entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [qvy, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp, mn⟩, tp⟩, tn⟩, unequal⟩, rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, q1n3 p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [qrx, e] using hx)
    simpa [hw, q1n3] using h
  have agree := qtz live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [q1n3, tp, falseBit] at agree
theorem q2 {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : qck mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    qrx entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [qck, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, _⟩, tp⟩, tn⟩, _⟩, rest⟩ := ok
  have falseBit : target.testBit n = false := by simpa using tn
  obtain ⟨u, hu, up, un⟩ := qn7 live tp falseBit
  have h := List.all_eq_true.mp rest u (sub u hu)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', up, un] at h
  rcases h with (rfl | h) | h
  · exact hu
  · simp at h
  · simp at h
theorem q3 {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : witnesses.all (qck mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    (witnesses.map qrx).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact q2 (List.all_eq_true.mp ok entry mem) sub live
theorem qd {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : qt9 mask target)
    (masked : ∀ w ∈ stock, q22s mask w)
    (ok : witnesses.all (qck mask target stock) = true)
    (bound : minimum ≤ (witnesses.map qrx).toFinset.card - 1) :
    q22h 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q45 masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have card := Finset.card_le_card (q3 ok sub live)
  have size := (qo7 live).2
  omega
theorem q2q {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : qt9 mask target)
    (masked : ∀ w ∈ stock, q22s mask w)
    (ok : witnesses.all (qck mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : qt9 cut (target &&& cut))
    (supplies : ∀ w ∈ stock, qit cut cutStock (w &&& cut))
    (known : q22h 0 cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (q1wj cut (witnesses.map qrx).toFinset).card) :
    q22h 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q45 masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have subW := q3 ok sub live
  have subFlat : q1wj cut (witnesses.map qrx).toFinset ⊆ q1wj cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬qsx cut target := by simpa [qsx, qt9] using cutProper
  obtain ⟨n, budget, built⟩ := qo5 live cut submask pf
  have starts : ∀ w ∈ qeh cut S, qit cut cutStock w := by
    intro w hw
    simp only [qeh, qmt, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys, len, built', out⟩ := qbn built starts
  have lower := known ys built' out
  omega
def qa7 (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
def q1yq (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ q1to select mask = mask ∧ q1to select goal = goal
def q217 (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def q18u (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem qi6 : q18u (fun _ => 0) := by
  simp [q18u]
theorem qs2 {f g : Nat → Nat} (hf : q18u f) (hg : q18u g) :
    q18u (fun w => f w ||| g w) := by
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
theorem qj1 (mask n : Nat) : q18u (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem qdy (mask n : Nat) : q18u (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem qgy (move : (List (Nat × Nat) × List (Nat × Nat))) : q18u (q217 move) := by
  obtain ⟨left, right⟩ := move
  unfold q217
  apply qs2
  · induction left with
    | nil => exact qi6
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qs2 (qj1 part count) ih
  · induction right with
    | nil => exact qi6
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qs2 (qdy part count) ih
def q1w6 (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (q217 step w)) move) w
theorem qr1 : q18u id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem ql2 {f g : Nat → Nat} (hf : q18u f) (hg : q18u g) :
    q18u (fun w => f (g w)) := by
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
theorem qk4 (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : q18u (q1w6 move) := by
  induction move with
  | nil => exact qr1
  | cons op ops ih =>
    change q18u (fun w => q1w6 ops (q217 op w))
    exact ql2 ih (qgy op)
theorem ql5 (select : Fin rows → Fin rows) : q18u (q1to select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (q1to select w).testBit ii.val = true ↔ _
    rw [qy4]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (q1to select (2 ^ (select ii).val)).testBit ii.val = true
      rw [qy4, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (q1to select (2^j)).testBit ii.val = true at bit
      rw [qy4, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [qdl _ _ _ (Nat.le_of_not_gt inside)]
    simp [qdl _ _ _ (Nat.le_of_not_gt inside)]
theorem q22 {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : q22s (q1d7 rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q1w6 move (2 ^ i.val) = q1to select (2 ^ i.val))
    {w : Nat} (masked : q22s mask w) : q1w6 move w = q1to select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [qk4, ql5]
  have source {j : Nat} (bit : w.testBit j = true) :
      q1w6 move (2^j) = q1to select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, q1d7, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem qob {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      q1to select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (q1to select (2 ^ j.val)).testBit pos.val = _
    rw [qy4, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [qdl _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem qat {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : q22s (q1d7 rows) mask)
    (gm : q22s mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q1w6 move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : q1w6 move mask = mask) (sameGoal : q1w6 move goal = goal) :
    q1yq mask goal select ∧ ∀ w, q22s mask w → q1w6 move w = q1to select w := by
  have agree {w : Nat} (hw : q22s mask w) : q1w6 move w = q1to select w :=
    q22 bm (fun i h => (basis i h).trans (qob left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [q22s])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem qro {mask w : Nat} (bm : q22s (q1d7 rows) mask)
    (bw : q22s mask w) : q22s (q1d7 rows) w := by
  unfold q22s at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem qbv {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : q1yq mask goal select) (maskBounds : q22s (q1d7 rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, q22s mask w) :
    LiveWord mask goal k t (S.image (q1to select)) := by
  let f := q1to select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : q22s mask a) (mb : q22s mask b) :
      f a = f b → a = b :=
    qyc select auto.1 (qro maskBounds ma) (qro maskBounds mb)
  have proper {a : Nat} (ma : q22s mask a) (ha : qt9 mask a) :
      qt9 mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [q22s]) (eq.trans (qqb select).symm)),
      fun eq => ha.2 (inj ma (by simp [q22s]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : q22s mask v)
      (ms : ∀ w ∈ S, q22s mask w) : f v ∉ S.image f := by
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
    have mv : q22s mask v := by
      apply qye (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, q22s mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change q1to select (mask ^^^ a) = _
      rw [qsu, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := q1zw op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : q22s mask v := by
      apply qye (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, q1zw]⟩
    have hnew : ∀ w ∈ insert v U, q22s mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = q1zw op (f a) (f b) := by
      cases op
      · exact qys ..
      · exact q112 ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht
def qmx (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => qyi (q1w6 m w) next) ws
theorem qus {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, q1w6 m w = q1to select w) :
    (qmx m ws).toFinset = ws.toFinset.image (q1to select) := by
  induction ws with
  | nil => simp [qmx]
  | cons w ws ih =>
    change (qyi (q1w6 m w) (qmx m ws)).toFinset = _
    rw [qh2, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def q1qb (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0
def qzk (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows
theorem qmj (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (qzk w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (qzk w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]
def q1at (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := qzk w chart.val
def q1x0 (mask goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, mask.testBit (q1qb chart i.val) = true ∧ goal.testBit (q1qb chart i.val) = true) ∧
  (∀ i : Fin 12, mask.testBit (q1qb chart (12 + i.val)) = true ∧ goal.testBit (q1qb chart (12 + i.val)) = false)
def quj (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (q1x0 mask goal c) (by unfold q1x0; infer_instance)
theorem qnv {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : quj mask goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    q1x0 mask goal c := by
  subst chart
  unfold q1x0
  exact of_decide_eq_true ok
theorem qpm (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (q1at chart w).testBit i = w.testBit (q1qb chart i) := by
  exact qmj w chart.val i (by rw [chart.property]; exact hi)
theorem qpa {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1x0 mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (q1qb chart i) = true := (ok.1 ⟨i, hi⟩).1
theorem q1k2 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1x0 mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (q1qb chart i) = true := (ok.1 ⟨i, hi⟩).2
theorem qmp {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1x0 mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (q1qb chart (12 + i)) = true := (ok.2 ⟨i, hi⟩).1
theorem q1pb {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1x0 mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (q1qb chart (12 + i)) = false := (ok.2 ⟨i, hi⟩).2
theorem qc6 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : q1x0 mask goal chart) (nd : ws.Nodup) (kw : qr5 goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (q1at chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (q1qb chart p) (q1qb chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (q1at chart w))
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
      exact (rectangle _ _ _ _ (q1k2 ok hp) (q1k2 ok hp') (q1pb ok hn)
        (q1pb ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (q1k2 ok (show q / 12 < 12 by omega))
        (q1pb ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (q1k2 ok hp) (q1pb ok hn)).2
      change (label (q / 12) (q % 12)).testBit (q1qb chart (q / 12)) = true ∧
        (label (q / 12) (q % 12)).testBit (q1qb chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (q1at chart w) (q / 12) (q % 12) hp hn
        ((qpm chart w (by omega)).trans h.1)
        ((qpm chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw
theorem qv9 {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : q1x0 mask goal chart) (tight : ws.length = fuel + 1)
    (viable : qwq mask goal (fuel, 0, ws, [])) : PackedRect.rectOK1 (ws.map (q1at chart)) = true := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qo7 live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 0 ≤ k + 1 at card
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  exact qc6 ok nd (qso live hk)
def qu4 (mask : Nat) (sign : Nat → Bool) (w : Nat) : Nat :=
  if sign w then mask ^^^ w else w
def q2v (mask goal : Nat) (ws : Finset Nat) (sign : Nat → Bool) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ ws ∧ (qu4 mask sign (f e i)).testBit e = true ∧
        (qu4 mask sign (f e i)).testBit i = false) ∧
    (∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
theorem qcq (mask goal : Nat) (D D' : Finset Nat) (sign sign' : Nat → Bool)
    (u v w : Nat) (c : Nat → Nat → Bool) (f : Nat → Nat → Nat)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D ∧ sign x = sign' x)
    (hf : ∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ D' ∧ (qu4 mask sign' (f e i)).testBit e = true ∧
        (qu4 mask sign' (f e i)).testBit i = false)
    (hr : ∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qu4 mask sign' w).testBit e = true → (qu4 mask sign' w).testBit i = false →
      c e i = true → (qu4 mask sign u).testBit e = true ∧ (qu4 mask sign u).testBit i = false)
    (hcv : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qu4 mask sign' w).testBit e = true → (qu4 mask sign' w).testBit i = false →
      c e i = false → (qu4 mask sign v).testBit e = true ∧ (qu4 mask sign v).testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    q2v mask goal D sign := by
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
      exact ⟨hmem, by simpa [qu4, hsg] using h2, by simpa [qu4, hsg] using h3⟩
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
theorem q1tl (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hai : a.testBit i <;> cases hbi : b.testBit i <;> simp_all
theorem q1zy (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q220 (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> simp_all
theorem q223 (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q7k {mask goal : Nat} {k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (tight : S.card + t = k + 1) :
    ∃ sign : Nat → Bool, q2v mask goal S sign := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, _⟩ := live
    refine ⟨fun _ => false, fun _ _ => goal, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    intro e i _ he _ hi
    exact ⟨by simp, by simpa [qu4] using he, by simpa [qu4] using hi⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, rfl, rfl, pa, fresh, tail⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · let v := mask ^^^ a
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have tailSize := (qo7 tail).2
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
          (qu4 mask sign a).testBit r = (qu4 mask sign' v).testBit r := by
        simp only [qu4, sign, ite_true, v]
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
            by simpa [qu4, sign, hne] using h2,
            by simpa [qu4, sign, hne] using h3⟩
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
    · let v := q1zw op a b
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have vB : v ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
      have tailSize := (qo7 tail).2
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
        have hwa : qu4 mask sign a = a := by simp [qu4, hsa, hs]
        have hwb : qu4 mask sign b = b := by simp [qu4, hsb, hs]
        have hwv : qu4 mask sign' v = q1zw op a b := by simp [qu4, s, hs, v]
        cases op
        · exact qcq mask goal _ _ sign sign' a b v (fun _ i => !(a.testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q21k a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q226 a b e i h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
        · exact qcq mask goal _ _ sign sign' a b v (fun e _ => a.testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q22v a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q22y a b e i h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
      | true =>
        have hwa : qu4 mask sign a = mask ^^^ a := by simp [qu4, hsa, hs]
        have hwb : qu4 mask sign b = mask ^^^ b := by simp [qu4, hsb, hs]
        have hwv : qu4 mask sign' v = mask ^^^ q1zw op a b := by simp [qu4, s, hs, v]
        cases op
        · exact qcq mask goal _ _ sign sign' a b v (fun e _ => (mask ^^^ a).testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1tl mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1zy mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
        · exact qcq mask goal _ _ sign sign' a b v (fun _ i => !((mask ^^^ a).testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q220 mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q223 mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
theorem q1 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    {ws : List Nat} {sign : Nat → Bool}
    (ok : q1x0 mask goal chart) (nd : ws.Nodup) (kw : q2v mask goal ws.toFinset sign) :
    PackedRect.avOK1Cov (ws.map (fun w => PackedRect.rectW (q1at chart (qu4 mask sign w)))) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (q1qb chart p) (q1qb chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (q1at chart (qu4 mask sign w)))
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
      exact (rectangle _ _ _ _ (qpa ok hp) (q1k2 ok hp) (qpa ok hp') (q1k2 ok hp')
        (qmp ok hn) (q1pb ok hn) (qmp ok hn') (q1pb ok hn')
        (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt q (by decide)
      have member := (good _ _ (qpa ok hp) (q1k2 ok hp) (qmp ok hn) (q1pb ok hn)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (qpa ok hp) (q1k2 ok hp) (qmp ok hn) (q1pb ok hn)).2
      change (qu4 mask sign (label (q / 12) (q % 12))).testBit (q1qb chart (q / 12)) = true ∧
        (qu4 mask sign (label (q / 12) (q % 12))).testBit (q1qb chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (q1at chart (qu4 mask sign w)) (q / 12) (q % 12) hp hn
        ((qpm chart _ (by omega)).trans h.1)
        ((qpm chart _ (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1Cov_sound partition
  simpa only [List.map_map, Function.comp_def, part] using hw
def qnf {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem qf0 {α : Type} (word : Nat) (cont : Nat → α) :
    qnf word cont = cont word := by cases word <;> rfl
def qkc (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => qnf w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem qb8 (words : List Nat) (cont : List Nat → Bool) :
    qkc words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change qnf w (fun v => qkc ws (fun rest => cont (v :: rest))) = _
    rw [qf0, ih]
def qbg (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    qnf (fuel - q18e mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        qkc (qqc mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            qkc (qkt mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                let r := qfg mask needed history.reverse stock
                qkc r.1 (fun replay =>
                  decide (r.2 + remNot ≤ boundNb) && decide (replay.length + remaining < lower) &&
                    ws.all (fun w => qsw mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)
theorem q1z (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) :
    qbg target state bound = qpq target state bound := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, mask, stock, lower, goal⟩ := bound
  simp [qbg, qpq, qb8, qf0, Nat.blt_eq]
def qcf (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => qbg target state bound || later) bounds
theorem qg (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    qcf target bounds state = qo8 target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (qbg target state bound || qcf target bounds state) =
      (qpq target state bound || qo8 target bounds state)
    rw [q1z, ih]
def qdb (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (qrx entry))
def q1le (mask : Nat) (stock : List Nat) (fuel remNot : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (q16r stock fuel remNot token) else none
      else (previous (parent - 1)).bind (qty mask token)) (fuel + 1)) i
def q21q (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat))))
    (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 && saved.2.1 == state.2.1 &&
          if auto == 0 then saved.2.2.1 == state.2.2.1
          else match moves[auto - 1]? with
               | none => false
               | some m => saved.2.2.1 == qmx m state.2.2.1
def qme (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      qnf (p &&& w) (fun up =>
        qnf (n &&& w) (fun down =>
          rest up down &&
            qnf (p ^^^ up) (fun offP =>
              qnf (if directed then n else n ^^^ down) (rest offP))))) ws
theorem qxn {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem q13 {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : qme directed ws positive negative = false) :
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
    obtain ⟨p, hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n, hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      qnf (positive &&& w) (fun up =>
        qnf (negative &&& w) (fun down =>
          qme directed ws up down &&
            qnf (positive ^^^ up) (fun offP =>
              qnf (if directed then negative else negative ^^^ down)
                (qme directed ws offP))))) = false at fail
    simp only [qf0, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p, n, hp, hn, agree⟩ := ih off
      have hp' := qxn hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply qxn
          simpa [mode] using hn
        refine ⟨p, n, hp'.1, hn'.1, ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p, n, hp'.1, hn', ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail
theorem q48 {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : q22s mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    qme directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : qme directed ws goal (mask ^^^ goal) = false := by
    cases h : qme directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, agree⟩ := q13 openPair
  have pm := qci goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => qci goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := qtz live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode, q1n3] using agree w (List.mem_toFinset.mp hw))
    simp [q1n3, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w, hw, a, b⟩ := qn7 live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same
def qy0 (ws : List Nat) : Nat → Nat → (Nat × Nat) :=
  List.rec
    (fun p n => if Nat.beq p 0 || Nat.beq n 0 then (0, 0) else (p, n))
    (fun w _ rest p n =>
      if Nat.beq p 0 || Nat.beq n 0 then (0, 0)
      else
        qnf (p &&& w) (fun up =>
          qnf (n &&& w) (fun down =>
            let r1 := rest up down
            qnf (p ^^^ up) (fun offP =>
              let r2 := rest offP n
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))) ws
theorem qc2 {ws : List Nat} {positive negative : Nat} :
    (∀ p, (qy0 ws positive negative).1.testBit p = true →
      ∃ n, positive.testBit p = true ∧ negative.testBit n = true ∧
        ∀ w ∈ ws, w.testBit p = true → w.testBit n = true) ∧
    (∀ n, (qy0 ws positive negative).2.testBit n = true →
      ∃ p, positive.testBit p = true ∧ negative.testBit n = true ∧
        ∀ w ∈ ws, w.testBit p = true → w.testBit n = true) := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    constructor
    · intro p hp
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0) else (positive, negative)).1.testBit p = true at hp
      by_cases h0 : (Nat.beq positive 0 || Nat.beq negative 0) = true
      · simp [h0] at hp
      · simp only [h0, ite_false] at hp
        simp only [Bool.or_eq_true, Nat.beq_eq, not_or] at h0
        obtain ⟨n, hn⟩ := nonempty h0.2
        exact ⟨n, hp, hn, by simp⟩
    · intro n hn
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0) else (positive, negative)).2.testBit n = true at hn
      by_cases h0 : (Nat.beq positive 0 || Nat.beq negative 0) = true
      · simp [h0] at hn
      · simp only [h0, ite_false] at hn
        simp only [Bool.or_eq_true, Nat.beq_eq, not_or] at h0
        obtain ⟨p, hp⟩ := nonempty h0.1
        exact ⟨p, hp, hn, by simp⟩
  | cons w ws ih =>
    constructor
    · intro p hp
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0)
        else qnf (positive &&& w) (fun up =>
          qnf (negative &&& w) (fun down =>
            let r1 := qy0 ws up down
            qnf (positive ^^^ up) (fun offP =>
              let r2 := qy0 ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).1.testBit p = true at hp
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, qf0, Nat.testBit_or, Bool.or_eq_true] at hp
        rcases hp with h1 | h2
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).1 p h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨n, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).1 p h2
          have hpo := qxn hp'
          refine ⟨n, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hp
    · intro n hn
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0)
        else qnf (positive &&& w) (fun up =>
          qnf (negative &&& w) (fun down =>
            let r1 := qy0 ws up down
            qnf (positive ^^^ up) (fun offP =>
              let r2 := qy0 ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).2.testBit n = true at hn
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, qf0, Nat.testBit_or, Bool.or_eq_true] at hn
        rcases hn with h1 | h2
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).2 n h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨p, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).2 n h2
          have hpo := qxn hp'
          refine ⟨p, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hn
theorem q9q {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 1 S) :
    ∃ h : Nat,
      (∀ i j, (∀ w ∈ S, w.testBit i = true → w.testBit j = true) →
        h.testBit i = true → h.testBit j = true) ∧
      (∀ p n, mask.testBit p = true → goal.testBit p = true →
        mask.testBit n = true → goal.testBit n = false →
        (∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false) ∨
        (h.testBit p = false ∧ h.testBit n = true)) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨h0, _, _⟩ := live
    omega
  | succ k ih =>
    rcases live with ⟨u, U, a, hu, rfl, pa, fresh, tail⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · have hu0 : u = 0 := by omega
      subst hu0
      refine ⟨a, ?_, ?_⟩
      · intro i j hall ha
        exact hall a (Finset.mem_insert_self ..) ha
      · intro p n hmp hp hmn hn
        obtain ⟨w, hw, wp, wn⟩ := qn7 tail hp hn
        rcases Finset.mem_insert.mp hw with rfl | hU
        · right
          rw [Nat.testBit_xor, hmp] at wp
          rw [Nat.testBit_xor, hmn] at wn
          constructor
          · cases hap : a.testBit p
            · rfl
            · simp [hap] at wp
          · cases han : a.testBit n
            · simp [han] at wn
            · rfl
        · exact Or.inl ⟨w, Finset.mem_insert_of_mem hU, wp, wn⟩
    · obtain ⟨h, hmono, hsep⟩ := ih tail
      refine ⟨h, ?_, ?_⟩
      · intro i j hall hi
        apply hmono i j _ hi
        intro w hw wi
        rcases Finset.mem_insert.mp hw with rfl | hU
        · have ha := hall a (Finset.mem_insert_self ..)
          have hb := hall b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
          cases op <;> simp only [q1zw, Bool.false_eq_true, ite_true, ite_false,
            Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at wi ⊢
          · exact ⟨ha wi.1, hb wi.2⟩
          · exact wi.imp ha hb
        · exact hall w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU)) wi
      · intro p n hmp hp hmn hn
        rcases hsep p n hmp hp hmn hn with ⟨w, hw, wp, wn⟩ | hneg
        · rcases Finset.mem_insert.mp hw with rfl | hU
          · left
            cases op
            · by_cases ha : a.testBit n = false
              · exact ⟨a, Finset.mem_insert_self .., q21k a b p n wp wn (by simp [ha])⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q226 a b p n wp wn (by cases h' : a.testBit n <;> simp_all)⟩
            · by_cases ha : a.testBit p = true
              · exact ⟨a, Finset.mem_insert_self .., q22v a b p n wp wn ha⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q22y a b p n wp wn (by cases h' : a.testBit p <;> simp_all)⟩
          · exact Or.inl ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU), wp, wn⟩
        · exact Or.inr hneg
theorem qgv {mask goal : Nat} {ws : List Nat} {k : Nat}
    (goalMask : q22s mask goal) (live : LiveWord mask goal k 1 ws.toFinset) :
    let miss := qy0 ws goal (mask ^^^ goal)
    qme true ws miss.2 miss.1 = true := by
  dsimp only
  by_contra fail
  have openPair : qme true ws (qy0 ws goal (mask ^^^ goal)).2
      (qy0 ws goal (mask ^^^ goal)).1 = false := by
    cases h : qme true ws (qy0 ws goal (mask ^^^ goal)).2
        (qy0 ws goal (mask ^^^ goal)).1 <;> simp_all
  obtain ⟨n1, p2, hn1, hp2, hfall⟩ := q13 openPair
  obtain ⟨p1, hp1, hmn1, hall1⟩ := (qc2 (ws := ws) (positive := goal) (negative := mask ^^^ goal)).2 n1 hn1
  obtain ⟨n2, hp2g, hmn2, hall2⟩ := (qc2 (ws := ws) (positive := goal) (negative := mask ^^^ goal)).1 p2 hp2
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => qci goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have xn1 := negInfo hmn1
  have xn2 := negInfo hmn2
  obtain ⟨h, hmono, hsep⟩ := q9q live
  have hn1_h : h.testBit n1 = true := by
    rcases hsep p1 n1 (qci goalMask hp1) hp1 xn1.1 xn1.2 with ⟨w, hw, wp, wn⟩ | ⟨_, h1⟩
    · have := hall1 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h1
  have hp2_h : h.testBit p2 = false := by
    rcases hsep p2 n2 (qci goalMask hp2g) hp2g xn2.1 xn2.2 with ⟨w, hw, wp, wn⟩ | ⟨h0, _⟩
    · have := hall2 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h0
  have hcont := hmono n1 p2 (fun w hw => by simpa using hfall w (List.mem_toFinset.mp hw)) hn1_h
  simp [hp2_h] at hcont
def q132 (ws : List Nat) (idx p n seenP seenN : Nat) (acc : Nat × Nat) : Nat × Nat :=
  if Nat.beq p 0 || Nat.beq n 0 then acc
  else match ws with
  | [] => (acc.1 ||| seenP, acc.2 ||| seenN)
  | w :: rest =>
    qnf (p &&& w) fun p1 =>
      qnf (n &&& w) fun n1 =>
        qnf (p ^^^ p1) fun p0 =>
          qnf (n ^^^ n1) fun n0 =>
            let a1 := q132 rest (idx + 1) p1 n1 seenP seenN acc
            let a2 := q132 rest (idx + 1) p0 n0 seenP seenN a1
            if Nat.beq seenP 0 && Nat.beq seenN 0 then
              let bit := 1 <<< idx
              let a3 := q132 rest (idx + 1) p1 n0 bit 0 a2
              q132 rest (idx + 1) p0 n1 0 bit a3
            else a2
def qb (mask : Nat) (c : { rows : List Nat // rows.length = 24 })
    (fpMask fnMask : Nat) : List Nat → Nat → Nat → (List Nat → Bool) → Bool
  | [], _, _, k => k []
  | w :: rest, idx, ambig, k =>
    if fpMask.testBit idx then
      qnf (PackedRect.rectW (q1at c w)) fun rw =>
        qb mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if fnMask.testBit idx then
      qnf (PackedRect.rectW (q1at c (mask ^^^ w))) fun rw =>
        qb mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if ambig == 0 then false
    else
      qnf (PackedRect.rectW (q1at c w)) fun rwP =>
        qnf (PackedRect.rectW (q1at c (mask ^^^ w))) fun rwN =>
          qb mask c fpMask fnMask rest (idx + 1) (ambig - 1) (fun tl => k (rwP :: tl) && k (rwN :: tl))
def qdg (mask goal : Nat) (c : { rows : List Nat // rows.length = 24 }) (ws : List Nat) : Bool :=
  let u := q132 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)
  if !Nat.beq (u.1 &&& u.2) 0 then true
  else qb mask c u.1 u.2 ws 0 4 (fun rws => !PackedRect.avOK1Cov rws)
theorem qec {mask : Nat} {all : List Nat} {sign : Nat → Bool} {f : Nat → Nat → Nat}
    {ws : List Nat} {idx p n seenP seenN : Nat} {acc : Nat × Nat}
    (hDrop : all.drop idx = ws)
    (hAcc : (∀ j, acc.1.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, acc.2.testBit j = true → sign (all.getD j 0) = true))
    (hAct : ∀ p' n', p.testBit p' = true → n.testBit n' = true →
      (seenP = 0 ∧ seenN = 0 →
        f p' n' ∈ ws ∧ mask.testBit p' = true ∧ mask.testBit n' = true ∧
        (qu4 mask sign (f p' n')).testBit p' = true ∧
        (qu4 mask sign (f p' n')).testBit n' = false) ∧
      ((seenP ≠ 0 ∨ seenN ≠ 0) →
        (∀ u ∈ ws, u.testBit p' = u.testBit n') →
        (∀ j, seenP.testBit j = true → sign (all.getD j 0) = false) ∧
        (∀ j, seenN.testBit j = true → sign (all.getD j 0) = true))) :
    (∀ j, (q132 ws idx p n seenP seenN acc).1.testBit j = true → sign (all.getD j 0) = false) ∧
    (∀ j, (q132 ws idx p n seenP seenN acc).2.testBit j = true → sign (all.getD j 0) = true) := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! hall
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i; simp [hall i]
  have sepNe {u : Nat} {p' n' : Nat} (hmp : mask.testBit p' = true) (hmn : mask.testBit n' = true)
      (h1 : (qu4 mask sign u).testBit p' = true)
      (h2 : (qu4 mask sign u).testBit n' = false)
      (heq : u.testBit p' = u.testBit n') : False := by
    cases hs : sign u <;> simp only [qu4, hs, Bool.false_eq_true, ite_false, ite_true,
      Nat.testBit_xor, hmp, hmn, heq] at h1 h2
    · exact Bool.noConfusion (h1.symm.trans h2)
    · exact Bool.noConfusion (h1.symm.trans h2)
  induction ws generalizing idx p n seenP seenN acc with
  | nil =>
    unfold q132
    by_cases h0 : (Nat.beq p 0 || Nat.beq n 0) = true
    · simp only [h0, ite_true]; exact hAcc
    · simp only [h0, Bool.false_eq_true, ite_false]
      simp only [Bool.or_eq_true, Nat.beq_eq, not_or] at h0
      obtain ⟨p', hp'⟩ := nonempty h0.1
      obtain ⟨n', hn'⟩ := nonempty h0.2
      by_cases hseen : seenP = 0 ∧ seenN = 0
      · rcases hseen with ⟨rfl, rfl⟩
        simpa using hAcc
      · have hne : seenP ≠ 0 ∨ seenN ≠ 0 := by
          by_cases hp0 : seenP = 0
          · exact Or.inr (fun hn0 => hseen ⟨hp0, hn0⟩)
          · exact Or.inl hp0
        have hok := (hAct p' n' hp' hn').2 hne (fun _ h => False.elim (List.not_mem_nil h))
        constructor
        · intro j hj
          rw [Nat.testBit_or, Bool.or_eq_true] at hj
          exact hj.elim (hAcc.1 j) (hok.1 j)
        · intro j hj
          rw [Nat.testBit_or, Bool.or_eq_true] at hj
          exact hj.elim (hAcc.2 j) (hok.2 j)
  | cons w rest ih =>
    unfold q132
    by_cases h0 : (Nat.beq p 0 || Nat.beq n 0) = true
    · simp only [h0, ite_true]; exact hAcc
    · simp only [h0, Bool.false_eq_true, ite_false, qf0]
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
      have hA1 : (∀ j, (q132 rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (q132 rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).2.testBit j = true →
            sign (all.getD j 0) = true) := by
        apply ih hDrop' hAcc
        intro p' n' hp' hn'
        rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
        have ha := hAct p' n' hp'.1 hn'.1
        constructor
        · intro hsz
          obtain ⟨hmem, hmp, hmn, h1, h2⟩ := ha.1 hsz
          rcases List.mem_cons.mp hmem with heq | hrest
          · rw [heq] at h1 h2
            exact False.elim (sepNe hmp hmn h1 h2 (hp'.2.trans hn'.2.symm))
          · exact ⟨hrest, hmp, hmn, h1, h2⟩
        · intro hne hall
          apply ha.2 hne
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hrest
          · exact hp'.2.trans hn'.2.symm
          · exact hall u hrest
      have hA2 : (∀ j, (q132 rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (q132 rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (q132 rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (q132 rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).2.testBit j = true →
            sign (all.getD j 0) = true) := by
        apply ih hDrop' hA1
        intro p' n' hp' hn'
        have hp0 := qxn hp'
        have hn0 := qxn hn'
        have ha := hAct p' n' hp0.1 hn0.1
        constructor
        · intro hsz
          obtain ⟨hmem, hmp, hmn, h1, h2⟩ := ha.1 hsz
          rcases List.mem_cons.mp hmem with heq | hrest
          · rw [heq] at h1 h2
            exact False.elim (sepNe hmp hmn h1 h2 (hp0.2.trans hn0.2.symm))
          · exact ⟨hrest, hmp, hmn, h1, h2⟩
        · intro hne hall
          apply ha.2 hne
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hrest
          · exact hp0.2.trans hn0.2.symm
          · exact hall u hrest
      by_cases hsz : (Nat.beq seenP 0 && Nat.beq seenN 0) = true
      · simp only [hsz, ite_true]
        simp only [Bool.and_eq_true, Nat.beq_eq] at hsz
        have bitTest (j : Nat) : (1 <<< idx).testBit j = true → j = idx := by
          intro h
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h
          exact (decide_eq_true_eq.mp h).symm
        have hA3 := ih hDrop' hA2 (p := p &&& w) (n := n ^^^ (n &&& w)) (seenP := 1 <<< idx) (seenN := 0) (by
          intro p' n' hp' hn'
          rw [Nat.testBit_and, Bool.and_eq_true] at hp'
          have hn0 := qxn hn'
          obtain ⟨hmem, hmp, hmn, h1, h2⟩ := (hAct p' n' hp'.1 hn0.1).1 hsz
          constructor
          · intro hc
            have : (1 <<< idx) ≠ 0 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos idx |>.ne'
            exact False.elim (this hc.1)
          · intro _ hall
            have hfw : f p' n' = w := by
              rcases List.mem_cons.mp hmem with heq | hrest
              · exact heq
              · exact False.elim (sepNe hmp hmn h1 h2 (hall _ hrest))
            rw [hfw] at h1
            have hsw : sign w = false := by
              cases hs : sign w with
              | false => rfl
              | true =>
                simp only [qu4, hs, ite_true, Nat.testBit_xor, hmp, hp'.2] at h1
                simp at h1
            exact ⟨fun j hj => by rw [bitTest j hj, hwEq]; exact hsw, fun j hj => by simp at hj⟩)
        apply ih hDrop' hA3
        intro p' n' hp' hn'
        have hp0 := qxn hp'
        rw [Nat.testBit_and, Bool.and_eq_true] at hn'
        obtain ⟨hmem, hmp, hmn, h1, h2⟩ := (hAct p' n' hp0.1 hn'.1).1 hsz
        constructor
        · intro hc
          have : (1 <<< idx) ≠ 0 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos idx |>.ne'
          exact False.elim (this hc.2)
        · intro _ hall
          have hfw : f p' n' = w := by
            rcases List.mem_cons.mp hmem with heq | hrest
            · exact heq
            · exact False.elim (sepNe hmp hmn h1 h2 (hall _ hrest))
          rw [hfw] at h1
          have hsw : sign w = true := by
            cases hs : sign w with
            | true => rfl
            | false =>
              simp only [qu4, hs, Bool.false_eq_true, ite_false] at h1
              rw [hp0.2] at h1; simp at h1
          exact ⟨fun j hj => by simp at hj, fun j hj => by rw [bitTest j hj, hwEq]; exact hsw⟩
      · simp only [hsz, ite_false]
        exact hA2
theorem q0 {mask : Nat} {c : { rows : List Nat // rows.length = 24 }}
    {all xs : List Nat} {idx fpMask fnMask ambig : Nat} {sign : Nat → Bool} {k : List Nat → Bool}
    (hDrop : all.drop idx = xs)
    (hMask : (∀ j, fpMask.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, fnMask.testBit j = true → sign (all.getD j 0) = true))
    (hok : qb mask c fpMask fnMask xs idx ambig k = true) :
    k (xs.map (fun w => PackedRect.rectW (q1at c (qu4 mask sign w)))) = true := by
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
    unfold qb at hok
    cases hfp : fpMask.testBit idx
    · cases hfn : fnMask.testBit idx
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false] at hok
        cases ambig with
        | zero => simp at hok
        | succ ambig =>
          simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false, qf0] at hok
          have r := ih hDrop' hok
          rcases Bool.and_eq_true_iff.mp r with ⟨rP, rN⟩
          cases hs : sign w
          · simpa [qu4, hs] using rP
          · simpa [qu4, hs] using rN
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false, ite_true, qf0] at hok
        have hs : sign w = true := by rw [← hwEq]; exact hMask.2 idx hfn
        simpa [qu4, hs] using ih hDrop' hok
    · simp only [hfp, ite_true, qf0] at hok
      have hs : sign w = false := by rw [← hwEq]; exact hMask.1 idx hfp
      simpa [qu4, hs] using ih hDrop' hok
theorem qjw {mask goal fuel : Nat} {c : { rows : List Nat // rows.length = 24 }} {ws : List Nat}
    (goalMask : q22s mask goal) (ok : q1x0 mask goal c) (tight : ws.length = fuel)
    (viable : qwq mask goal (fuel, 1, ws, [])) :
    qdg mask goal c ws = false := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qo7 live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 1 ≤ k + 1 at card
  have hk : ws.toFinset.card + 1 = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  obtain ⟨sign, skw⟩ := q7k live hk
  have rectTrue := q1 ok nd skw
  obtain ⟨f, hf, _⟩ := skw
  apply Bool.eq_false_iff.mpr
  intro hbad
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => qci goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have hU := qec (all := ws) (sign := sign) (f := f) (ws := ws) (idx := 0)
    (p := goal) (n := mask ^^^ goal) (seenP := 0) (seenN := 0) (acc := (0, 0))
    (by simp) ⟨fun j h => by simp at h, fun j h => by simp at h⟩ (fun p' n' hp' hn' => by
      have pm := qci goalMask hp'
      have nm := negInfo hn'
      have fspec := hf p' n' pm hp' nm.1 nm.2
      exact ⟨fun _ => ⟨List.mem_toFinset.mp fspec.1, pm, nm.1, fspec.2.1, fspec.2.2⟩,
        fun hne _ => False.elim (hne.elim (fun h => h rfl) (fun h => h rfl))⟩)
  unfold qdg at hbad
  dsimp only at hbad
  by_cases hcon : (Nat.beq ((q132 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
      (q132 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0) = false
  · have hne : ((q132 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (q132 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) ≠ 0 := by
      intro hz; simp [hz] at hcon
    have hex : ∃ j, ((q132 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (q132 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2).testBit j = true := by
      by_contra! hall
      apply hne; apply Nat.eq_of_testBit_eq; intro i; simp [hall i]
    obtain ⟨j, hj⟩ := hex
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact Bool.noConfusion ((hU.1 j hj.1).symm.trans (hU.2 j hj.2))
  · have hzt : Nat.beq ((q132 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (q132 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0 = true := by
      cases h : Nat.beq _ 0 <;> simp_all
    simp only [hzt, Bool.not_true, Bool.false_eq_true, ite_false] at hbad
    have contra := q0 (all := ws) (idx := 0) (by simp) hU hbad
    simp [rectTrue] at contra
def qik (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      qnf tag.1 (fun up => qnf tag.2 (fun down =>
        next (fun tail => k ((up, down) :: tail))))) tags) use
theorem qbq (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    qik tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a, b⟩ := tag
    change qnf a (fun up => qnf b (fun down =>
      qik rest (fun tail => use ((up, down) :: tail)))) = _
    simp only [qf0, ih]
def q1a (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2
def qmy (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))
def qhu (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0, 0, 0))
    (fun tag _ more k =>
      qnf (q1a directed full tag) (fun column =>
        more (fun acc =>
          qnf (acc.1 ||| column) (fun once =>
            qnf (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              qnf (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once, twice, thrice)))))))
    tags) use
theorem qbz (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : qhu directed full tags use =
    use (tags.foldr (fun tag acc => qmy acc (q1a directed full tag)) (0, 0, 0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change qnf (q1a directed full tag) (fun column =>
      qhu directed full tags (fun acc =>
        qnf (acc.1 ||| column) (fun once =>
          qnf (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            qnf (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once, twice, thrice)))))) = _
    simp only [qf0, ih]
    rfl
def quv (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      qnf (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset + shift))) 8) value 0
def qi9 (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else q1a directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else q1a directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  qnf ((rest ||| q1a directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [q21l sample.1 18 (quv missing)])
def ql1 (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)
theorem qo6 {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : q22s mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : ql1 mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code, _, check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := qtz live ((qci masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, q1n3] using pair)
    simp [q1n3, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word, mem, on, off⟩ := qn7 live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode, on, off] at pair
def q1eq (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           !qme true ws goal (mask ^^^ goal) ||
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (q1at c)))
            else false)
         else
           !qme false ws goal (mask ^^^ goal) ||
           cut state ||
           (if remNot == 1 then
              (let miss := qy0 ws goal (mask ^^^ goal)
               !qme true ws miss.2 miss.1) ||
              (if ws.length == fuel then
                 chart.any (fun c => qdg mask goal c ws)
               else false)
            else false))))
def qk5 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (q1at c)))
            else false) ||
           !qme true ws goal (mask ^^^ goal)
         else
           cut state ||
           (if remNot == 1 then
              (if ws.length == fuel then
                 chart.any (fun c => qdg mask goal c ws)
               else false) ||
              (let miss := qy0 ws goal (mask ^^^ goal)
               !qme true ws miss.2 miss.1)
            else false) ||
           !qme false ws goal (mask ^^^ goal))))
theorem q5x (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    qk5 mask goal chart cut state = q1eq mask goal chart cut state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  unfold qk5 q1eq
  dsimp only
  congr 1; congr 1; congr 1
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true]
    cases qme true ws goal (mask ^^^ goal) <;> cases cut (fuel, 0, ws, history) <;> simp
  | succ r =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false]
    cases r with
    | zero =>
      simp only [beq_self_eq_true, ite_true]
      cases qme false ws goal (mask ^^^ goal) <;> cases cut (fuel, 1, ws, history) <;>
        cases (if ws.length == fuel then chart.any (fun c => qdg mask goal c ws) else false) <;>
        cases qme true ws (qy0 ws goal (mask ^^^ goal)).2 (qy0 ws goal (mask ^^^ goal)).1 <;> simp
    | succ r =>
      cases qme false ws goal (mask ^^^ goal) <;> cases cut (fuel, r + 2, ws, history) <;> simp
def qol (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1
def qym (n fuel remNot token : Nat) : Bool :=
  let op := token / 4 % 3
  let nextRem := if op == 2 then remNot - 1 else remNot
  qol n op (token % 4) + nextRem > (fuel - 1) + 1
def q1va (ws : List Nat) (op keep x y : Nat) : List Nat :=
  q1dm (op == 2 || keep.testBit 1) y (q1dm (keep.testBit 0) x ws)
def qry (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x
def qd0 (mask : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (a b op keep x y out : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, remNot, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    let nextRem := if op == 2 then remNot - 1 else remNot
    some (fuel - 1, nextRem, qyi out (q1va ws op keep x y), (out, x, y) :: history)
theorem q3w {mask a b op keep : Nat} {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.2.1.getD a 0
    let y := state.2.2.1.getD b 0
    qd0 mask state a b op keep x y (qry mask op x y) =
      qty mask (q19v a b op keep) state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨keepEq, opEq, aEq, bEq⟩ := qal (a := a) hb hop hk
  simp only [qty, keepEq, opEq, aEq, bEq]
  rfl
def qr3 (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, q21l positive width i, q21l negative width i) :: next (i + 1)) stock) 0
def qto (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token
def qui (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank
def qp2 (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank
def qwi (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4 * 3 * 64)) (0, 0, 0)
  let y := bank.getD (token / (4 * 3) % 64) (0, 0, 0)
  let tag := (qry mask op x.1 y.1, qry full op x.2.1 y.2.1, qry full op x.2.2 y.2.2)
  qp2 tag (qui (op == 2 || keep.testBit 1) y.1 (qui (keep.testBit 0) x.1 bank))
def qom (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then qto root token
      else qwi mask (q1d7 width) token (previous (parent - 1))) (fuel + 1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags
def qph (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& q1d7 512) ||| (tail <<< 512)) ws
def qod (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n
def qvj (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512 * a)) ||| (if right then 0 else 1 <<< (512 * b))
def qjx (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    qnf code (fun code =>
      qnf (code &&& 511) (fun p =>
        qnf (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))
theorem qqz {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (qph ws).testBit (512 * i + row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& q1d7 512) ||| (qph ws <<< 512)).testBit (512 * i + row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [q1d7, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512 * i.succ + row := by omega
      have offset : 512 * i.succ + row - 512 = 512 * i + row := by omega
      have past : ¬ 512 * i.succ + row < 512 := by omega
      simp [crossed, offset, q1d7, Nat.testBit_two_pow_sub_one, past, ih hi]
theorem qrk {length i : Nat} (inside : i < length) :
    (qod length).testBit (512 * i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (qod length <<< 512)).testBit (512 * i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512 * i.succ := by omega
      have offset : 512 * i.succ - 512 = 512 * i := by omega
      simp [crossed, offset, ih hi]
def q52 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat))
    (tags : List (Nat × Nat)) : Bool :=
  let (fuel, remNot, ws, _) := state
  let n := ws.length
  (n ≤ 64) && (remNot != 0 || !ws.contains goal) &&
  qnf (qph ws) (fun packed =>
    qnf (qod n) (fun marks =>
      qik tags (fun tags =>
    qnf (q1d7 sample.2) (fun full =>
      qhu false full tags (fun normal =>
        qhu true full tags (fun tight =>
          let visit := fun a b op retains =>
            qnf (ws.getD a 0) (fun x =>
              qnf (ws.getD b 0) (fun y =>
                qnf (qry mask op x y) (fun out =>
                  if out == 0 || out == mask || ws.contains out then true else
                    let xs := tags.getD a (0, 0)
                    let ys := tags.getD b (0, 0)
                    qnf (qry full op xs.1 ys.1) (fun up =>
                      qnf (qry full op xs.2 ys.2) (fun down =>
                        let nextRem := if op == 2 then remNot - 1 else remNot
                        let directed := nextRem == 0
                        q15e 0 retains (fun keep =>
                          let token := q19v a b op keep
                          if qym n fuel remNot token then true else
                            let pairs := qi9 sample full normal tight xs ys (up, down) directed op keep
                            let erased := qvj a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                            if qjx mask goal packed marks erased out directed pairs then true
                            else match qd0 mask state a b op keep x y out with
                            | none => true
                            | some (cfuel, crem, cws, chist) => qkc cws (fun forced =>
                              let child := (cfuel, crem, forced, chist)
                              reference token child || qk5 mask goal chart cut child)))))))
          if remNot == 0 then
            let binRet := if n > fuel then 1 else if n == fuel then 3 else 4
            q15e 0 n (fun a =>
              q15e (a + 1) (n - (a + 1)) (fun b =>
                q15e 0 2 (fun op => visit a b op binRet)))
          else
            let r := remNot - 1
            let unRet := if n + r > fuel then 0 else if n + r == fuel then 1 else 2
            let binRet := if n + r > fuel then 0 else if n + r == fuel then 1 else if n + r + 1 == fuel then 3 else 4
            q15e 0 n (fun a =>
              visit a a 2 unRet && q15e (a + 1) (n - (a + 1)) (fun b =>
                q15e 0 2 (fun op => visit a b op binRet)))))))))
def qvg (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem qfc {mask : Nat} {ws : List Nat} (ok : qvg mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, q22s mask w := by
  simp only [qvg, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
def qnl (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat))))
    (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, remNot, ws, history) => qkc ws (fun forced =>
      qvg mask forced && q52 mask goal chart cut
        (q21q count states moves links (i + 1)) (fuel, remNot, forced, history) sample (tags i))
def qjg (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel remNot : Nat) : Bool :=
  q15e 0 (2 ^ stock.length) fun token =>
    let state := q16r stock fuel remNot token
    !qdb witnesses state.2.2.1 || q1eq mask goal chart cut state || reference token state
theorem qpe {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q22s mask goal) (chartOK : ∀ c, chart = some c → q1x0 mask goal c)
    (viable : qwq mask goal state) (noCut : cut state = false) :
    q1eq mask goal chart cut state = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  have ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qo7 live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + remNot ≤ k + 1 at card
  have fit : ¬ ws.length + remNot > fuel + 1 := by omega
  cases remNot with
  | zero =>
    have fit0 : ¬ ws.length > fuel + 1 := by omega
    by_cases hz : fuel = 0
    · have kz : k = 0 := by omega
      subst k
      obtain ⟨_, eq, _⟩ := live
      have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
      simp [q1eq, fit0, hm]
    · have dir := q48 (directed := true) masked live (fun _ => rfl)
      by_cases tight : ws.length = fuel + 1
      · have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (q1at c))) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qwq mask goal (fuel, 0, ws, []) := viable
            have ok := qv9 (chartOK c opt) tight vt
            simp [ok]
        simp [q1eq, fit0, hz, tight, dir, noCut, noChart]
      · simp [q1eq, fit0, hz, tight, dir, noCut]
  | succ rem =>
    have hpos : fuel ≠ 0 := by
      intro hz; subst hz
      have kz : k = 0 := by omega
      subst k
      obtain ⟨h0, _, _⟩ := live
      exact Nat.succ_ne_zero rem h0
    have hne0 : (rem + 1 == 0) = false := by simp
    have hne0' : (rem + 1 != 0) = true := by simp
    have sep := q48 (directed := false) masked live (by simp)
    cases rem with
    | zero =>
      have ch1 := qgv masked live
      by_cases tight : ws.length = fuel
      · have noChart : chart.any (fun c => qdg mask goal c ws) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qwq mask goal (fuel, 1, ws, []) := viable
            have ok := qjw masked (chartOK c opt) tight vt
            simp [ok]
        simp [q1eq, fit, hpos, tight, sep, ch1, noCut, noChart]
      · simp [q1eq, fit, hpos, tight, sep, ch1, noCut]
    | succ rem =>
      simp [q1eq, fit, hpos, sep, noCut]
theorem qbc (w : Nat) (ws : List Nat) :
    (qyi w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: qyi w ws).length = _
    split <;> simp [ih]
theorem qhb (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (q1dm keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [q1dm]
theorem qp8 {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qty mask token state = some child)
    (wide : qym state.2.2.1.length state.1 state.2.1 token = true) :
    child.2.2.1.length + child.2.1 > child.1 + 1 := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := q1dm b y (q1dm a x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then remNot == 0 || i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qyi z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qyi z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  rw [← eq]
  change (qyi z rest).length + nextRem > fuel - 1 + 1
  rw [qbc]
  have h1 := qhb a x ws
  have h2 := qhb b y (q1dm a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 + nextRem > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
theorem qth {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ q1dm keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [q1dm, nd.mem_erase_iff, and_comm] using h
  · simpa [q1dm] using h
theorem qnd {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (q1dm keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd
theorem q9 {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : qjx mask goal (qph ws) (qod ws.length)
      (qvj a b left right) out directed pairs = true) :
    ql1 mask goal directed
      (out :: q1dm right (ws.getD b 0) (q1dm left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code, mem, verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code, mem, ?_⟩
  simp only [qf0, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp, hn⟩, neg⟩, List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := qth (qnd nd left (ws.getD a 0)) later
  have leftMem := qth nd rightMem.1
  obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (qvj a b left right).testBit (512 * i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512 * j)).testBit (512 * i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512 * j ≠ 512 * i by omega]
    simp [qvj, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := qod ws.length
  let signal := qph ws
  have mark : marks.testBit (512 * i) = true := qrk inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512 * i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, qqz inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512 * i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ qvj a b left right)).testBit (512 * i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px, nx, pt, nt, Nat.testBit_and, Nat.testBit_xor, mark, omitted, p, n] at h ⊢
theorem qlt {mask goal a b op keep out : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q22s mask goal) (viable : qwq mask goal child)
    (parent : state.2.2.1.Nodup) (eval : qd0 mask state a b op keep
      (state.2.2.1.getD a 0) (state.2.2.1.getD b 0) out = some child) (pairs : List Nat) :
    qjx mask goal (qph state.2.2.1) (qod state.2.2.1.length)
      (qvj a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      ((if op == 2 then state.2.1 - 1 else state.2.1) == 0) pairs = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := q9 parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := q1va ws op keep x y
  let nextRem := if op == 2 then remNot - 1 else remNot
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qyi out bank, (out, x, y) :: history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h, h'] at eval
  have eq : (fuel - 1, nextRem, qyi out bank, (out, x, y) :: history) = child := by simpa [h, h'] using eval
  subst child
  obtain ⟨nd, k, cap, live⟩ := viable
  have same : (out :: bank).toFinset = (qyi out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, qhs]
  have openBank := qo6 (pairs := pairs) (directed := nextRem == 0) masked
    (show LiveWord mask goal k nextRem (out :: bank).toFinset by rwa [same])
    (fun h0 => beq_iff_eq.mp h0)
  exact Bool.noConfusion (closed.symm.trans openBank)
theorem qu9 {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {ref : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : q52 mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : qty mask (q19v a b op keep) state = some child)
    (masked : q22s mask goal) (viable : qwq mask goal child) (nd : state.2.2.1.Nodup)
    (openChild : q1eq mask goal chart cut child = false) :
    ref (q19v a b op keep) child = true := by
  have narrow : qym state.2.2.1.length state.1 state.2.1 (q19v a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := qp8 eval h
    obtain ⟨f, rn, w, path⟩ := child
    simp [q1eq, tooMany] at openChild
  have openChild' : qk5 mask goal chart cut child = false := by
    rwa [q5x]
  have fuelPos : 0 < state.1 := by
    obtain ⟨f, rn, w, h⟩ := state
    change 0 < f
    by_contra hf
    have hf0 : f = 0 := by omega
    simp [qty, hf0] at eval
  obtain ⟨fuel, remNot, ws, history⟩ := state
  dsimp only at ha legal eval nd narrow fuelPos
  have notStale : ∀ {x y out : Nat},
      qd0 mask (fuel, remNot, ws, history) a b op keep x y out = some child →
      (out == 0 || out == mask || ws.contains out) = false := by
    intro x y out hd
    by_contra hst
    have hst' : (out == 0 || out == mask || ws.contains out) = true := by
      cases h : (out == 0 || out == mask || ws.contains out) <;> simp_all
    unfold qd0 at hd
    simp only [qd0] at *
    simp at hd
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hst'
    rcases hst' with (h | h) | h <;> simp_all
  have tbSmall : (0 : Nat).testBit 0 = false ∧ (0 : Nat).testBit 1 = false ∧
      (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧
      (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧
      (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
  simp only [q52, qbq, qf0, qbz,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have body := checked.2
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true] at body
    rcases legal with ⟨_, _, hne, _⟩ | ⟨ab, hb, hop, hk⟩
    · exact False.elim (hne rfl)
    · have fields := q3w (mask := mask) (state := (fuel, 0, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qol ws.length op keep ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := qal (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qol ws.length op keep ≤ fuel - 1 + 1 := by
          simpa [qym, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length > fuel then 1 else if ws.length == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qol, hop2, Bool.false_or] at hfit
        have hlen : 2 ≤ ws.length := by omega
        split
        · have : keep = 0 := by
            rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
              simp [tbSmall] at hfit <;> omega
          omega
        · split
          · have hwf : ws.length = fuel := beq_iff_eq.mp ‹_›
            have : keep < 3 := by
              rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
                simp [tbSmall] at hfit <;> omega
            exact this
          · exact hk
      have atA := qoq body (i := a) (Nat.zero_le _) (by simpa using ha)
      have atB := qoq atA (i := b) (by omega) (by omega)
      have atOp := qoq atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qoq atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qlt (state := (fuel, 0, ws, history)) masked viable nd direct
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, qb8, early, openChild', Bool.or_false] using atKeep
  | succ rem =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false] at body
    have atA := qoq body (i := a) (Nat.zero_le _) (by simpa using ha)
    rcases Bool.and_eq_true_iff.mp atA with ⟨unary, binary⟩
    rcases legal with ⟨rfl, rfl, _, hk⟩ | ⟨ab, hb, hop, hk⟩
    · have fields := q3w (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := a) (op := 2) (keep := keep) (by omega) (by decide) (by omega)
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qol ws.length 2 keep + rem ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := qal (a := a) (by omega : a < 64) (by decide : 2 < 3) (by omega : keep < 4)
        have h : qol ws.length 2 keep + rem ≤ fuel - 1 + 1 := by
          simpa [qym, ke, oe] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0 else if ws.length + (rem + 1 - 1) == fuel then 1 else 2) := by
        simp only [qol, beq_self_eq_true, Bool.true_or, ite_true, Nat.sub_zero] at hfit
        have hlen : 1 ≤ ws.length := by omega
        have hsub : rem + 1 - 1 = rem := by omega
        rw [hsub]
        split
        · rcases (show keep = 0 ∨ keep = 1 by omega) with rfl | rfl <;> simp [tbSmall] at hfit <;> omega
        · split
          · have hwf : ws.length + rem = fuel := beq_iff_eq.mp ‹_›
            rcases (show keep = 0 ∨ keep = 1 by omega) with rfl | rfl <;> simp [tbSmall] at hfit <;> omega
          · exact hk
      simp only [nst, Bool.false_eq_true, ite_false] at unary
      have atKeep := qoq unary (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qlt (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, qb8, early, openChild', Bool.or_false] using atKeep
    · have fields := q3w (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qol ws.length op keep + (rem + 1) ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := qal (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qol ws.length op keep + (rem + 1) ≤ fuel - 1 + 1 := by
          simpa [qym, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0
          else if ws.length + (rem + 1 - 1) == fuel then 1
          else if ws.length + (rem + 1 - 1) + 1 == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qol, hop2, Bool.false_or] at hfit
        have hlen : 2 ≤ ws.length := by omega
        have hsub : rem + 1 - 1 = rem := by omega
        rw [hsub]
        split
        · rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simp [tbSmall] at hfit <;> omega
        · split
          · have hwf : ws.length + rem = fuel := beq_iff_eq.mp ‹_›
            rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
              simp [tbSmall] at hfit <;> omega
          · split
            · have hwf : ws.length + rem + 1 = fuel := beq_iff_eq.mp ‹_›
              rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
                simp [tbSmall] at hfit <;> omega
            · exact hk
      have atB := qoq binary (i := b) (by omega) (by omega)
      have atOp := qoq atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qoq atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qlt (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, qb8, early, openChild', Bool.or_false] using atKeep
theorem qgn {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qty mask token state = some child)
    (masked : ∀ w ∈ state.2.2.1, q22s mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.2.1, q22s mask w := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := q1dm (op == 2 || keep.testBit 1) y (q1dm (keep.testBit 0) x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qyi z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qyi z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega, ?_⟩
  have read (i : Nat) : qit mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : q22s mask z := by
    apply qye masked
    unfold z
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inl rfl⟩
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inr rfl⟩
    · exact Or.inl ⟨x, read _, rfl⟩
  intro w hw
  rcases qhs.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply qxz (keep.testBit 0) x ws w
    exact qxz (op == 2 || keep.testBit 1) y _ w other
def qyg (mask goal : Nat) (width : Nat)
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, q1yq mask goal select ∧
      ∀ w, q22s mask w → q1w6 m w = q1to select w
def q1na (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) :
    Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray
def qa {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& q1d7 width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q1w6 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q1w6 move mask = mask ∧ q1w6 move goal = goal
def qa5 {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& q1d7 width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q1w6 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q1w6 move mask = mask ∧ q1w6 move goal = goal)
theorem q2a {width : Nat} {mask goal : Nat}
    {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : qa5 mask goal entry = true) : qa mask goal entry := by
  rcases entry with ⟨move, select, inverse⟩
  unfold qa
  exact of_decide_eq_true ok
theorem qaj {width : Nat} {mask goal : Nat}
    {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (qa5 mask goal) = true) :
    qyg mask goal width (q1na cert) := by
  intro i m get
  simp only [q1na, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move, select, inverse⟩
    obtain ⟨left, right, bm, gm, basis, mm, mg⟩ :=
      q2a (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, qat left right bm gm basis mm mg⟩
theorem q11m {mask goal : Nat} {width count : Nat}
    {states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : q22s (q1d7 width) mask)
    (valid : qyg mask goal width moves)
    (masked : ∀ w ∈ state.2.2.1, q22s mask w)
    (ok : q21q count states moves links parent token state = true)
    {k : Nat} (live : LiveWord mask goal k state.2.1 state.2.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧ saved.2.1 = state.2.1 ∧
      LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  unfold q21q at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      obtain ⟨⟨hf, hr⟩, last⟩ := finish
      refine ⟨destination, saved, hd, eq, hf, hr, ?_⟩
      rw [hr]
      split at last
      · have same : saved.2.2.1 = state.2.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select, auto, agree⟩ := valid _ _ hm
          have same : saved.2.2.1 = qmx m state.2.2.1 := beq_iff_eq.mp last
          rw [same, qus (fun w hw => agree w (masked w hw))]
          exact qbv auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
theorem qs0 {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : q22s (q1d7 width) mask)
    (goalMask : q22s mask goal)
    (chartOK : ∀ c, chart = some c → q1x0 mask goal c)
    (cutSound : ∀ s, qwq mask goal s → cut s = false)
    (autos : qyg mask goal width moves)
    (verified : q15e 0 count (qnl mask goal chart cut count
      (q1le mask stock fuel remInit forest) moves links sample tags) = true) :
    ∀ cap i saved, i < count → q1le mask stock fuel remInit forest i = some saved →
      saved.1 = cap → ∀ k, k ≤ cap → ¬LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k kBound live
    rcases s with ⟨remaining, remNot, words, history⟩
    let s : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, remNot, words, history)
    let states := q1le mask stock fuel remInit forest
    change states i = some s at stateEq
    have checked := qoq verified (Nat.zero_le i) (by simpa using iBound)
    change qnl mask goal chart cut count states moves links sample tags i = true at checked
    simp only [qnl, stateEq, qb8, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := qfc checked.1
    have ok := checked.2
    have viable : qwq mask goal s := ⟨nd, k, sFuel ▸ kBound, live⟩
    have scanned := ok
    simp only [q52, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases qok wide viable with ⟨hr0, hit⟩ | ⟨child, possible, cv⟩
    · change remNot = 0 at hr0
      have hmem : words.contains goal = true := List.contains_iff_mem.mpr hit
      change (remNot != 0 || !words.contains goal) = true at absent
      rw [hr0, hmem] at absent
      simp at absent
    obtain ⟨a, b, op, keep, ha, legal, eval⟩ := possible
    have r := qu9 ok ha legal eval goalMask cv nd (qpe goalMask chartOK cv (cutSound _ cv))
    have ⟨less, cm⟩ := qgn eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, _, tail⟩ :=
      q11m maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' fits tail
theorem qqk {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q22s (q1d7 width) mask)
    (goalMask : q22s mask goal)
    (chartOK : ∀ c, chart = some c → q1x0 mask goal c)
    (autos : qyg mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q22s mask w) (stockNd : stock.Nodup)
    (known : q22p bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qjg mask goal chart (qcf goal bounds) witnesses
      (q21q count (q1le mask stock fuel remInit forest) moves links 0)
      stock fuel remInit = true)
    (nodeCheck : q15e 0 count (qnl mask goal chart (qcf goal bounds)
      count (q1le mask stock fuel remInit forest) moves links sample tags) = true)
    {k : Nat} {S : Finset Nat} (hk : k ≤ fuel) (sub : ∀ w ∈ S, w ∈ stock)
    (ess : ∀ entry ∈ witnesses, qrx entry ∈ S)
    (live : LiveWord mask goal k remInit S) : False := by
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token, tokenBound, eq⟩ := q143 stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := q16r stock fuel remInit token
  have eq' : state.2.2.1.toFinset = S := eq
  have v : qwq mask goal state := ⟨(qbh stock token).nodup stockNd, k, hk, by rwa [eq']⟩
  have cutOpen (s : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (h : qwq mask goal s) :
      qcf goal bounds s = false := by
    rw [qg]
    exact q2e known submasks h
  have openRoot := qpe goalMask chartOK v (cutOpen _ v)
  have allowed : qdb witnesses state.2.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact ess entry mem
  have checked := qoq rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!qdb witnesses state.2.2.1 || q1eq mask goal chart (qcf goal bounds) state ||
    q21q count (q1le mask stock fuel remInit forest) moves links 0 token state) = true at checked
  simp only [allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := qs0 maskBounds goalMask chartOK cutOpen autos nodeCheck
  have still : LiveWord mask goal k remInit state.2.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.2.1, q22s mask w := by
    intro w hw
    exact stockMasked _ ((qbh stock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, _, plan⟩ := q11m maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k hk plan
theorem qoy {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q22s (q1d7 width) mask)
    (goalMask : q22s mask goal) (proper : qt9 mask goal)
    (chartOK : ∀ c, chart = some c → q1x0 mask goal c)
    (autos : qyg mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q22s mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (qck mask goal stock) = true)
    (known : q22p bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qjg mask goal chart (qcf goal bounds) witnesses
      (q21q count (q1le mask stock fuel 0 forest) moves links 0)
      stock fuel 0 = true)
    (nodeCheck : q15e 0 count (qnl mask goal chart (qcf goal bounds)
      count (q1le mask stock fuel 0 forest) moves links sample tags) = true) :
    q22h 0 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q45 stockMasked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  exact qqk maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
    (by omega) sub (fun e he => q2 (List.all_eq_true.mp essential e he) sub live) live
theorem qxp {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q22s (q1d7 width) mask)
    (goalMask : q22s mask goal) (proper : qt9 mask goal)
    (chartOK : ∀ c, chart = some c → q1x0 mask goal c)
    (autos : qyg mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q22s mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (qvy mask goal stock) = true)
    (mono : q22h 0 mask stock goal (fuel + 1))
    (known : q22p bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qjg mask goal chart (qcf goal bounds) witnesses
      (q21q count (q1le mask stock fuel 1 forest) moves links 0)
      stock fuel 1 = true)
    (nodeCheck : q15e 0 count (qnl mask goal chart (qcf goal bounds)
      count (q1le mask stock fuel 1 forest) moves links sample tags) = true) :
    q22h 1 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q45 stockMasked build hit proper
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · have pf : ¬qsx mask goal := by
      unfold qsx; rw [goalMask]; exact fun h => h.elim proper.1 proper.2
    have sm : mask &&& mask = mask := by simp
    obtain ⟨n, hn, built⟩ := qo5 live mask sm pf
    have starts : ∀ w ∈ qeh mask S, qit mask stock w := by
      intro w hw
      simp only [qeh, qmt, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [stockMasked _ (sub _ hx)]
        exact Or.inr (Or.inr (sub _ hx))
    obtain ⟨ys, len, built', out⟩ := qbn built starts
    rw [goalMask] at out
    have lo := mono ys built' out
    omega
  · exact qqk maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
      (by omega) sub (fun e he => q2n (List.all_eq_true.mp essential e he) sub live) live
def qfq (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := q21l index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let code := q21l data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid + 1) hi
      else none) trials) offset (offset + size)
def qa3 (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem qe {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, q22s mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
theorem q2d {ws : List Nat}
    (h : (ws.dedup.length == ws.length) = true) : ws.Nodup :=
  List.nodup_iff_length_dedup_eq.mpr (beq_iff_eq.mp h)
theorem qb6 {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => qsw oldMask old (rename w)) = true) :
    ∀ w ∈ new, qit oldMask old (rename w) := by
  intro w hw
  exact qah.mp (List.all_eq_true.mp h w hw)
def qwg {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def q1w0 {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [qwg bank g]
theorem qud {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem q18l {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem q1fx {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem qxi {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (qwg bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [qwg, PEqualNP.CircuitLowerBounds.GateOp.eval, q18l, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qud bank i.val k
  · simp only [qwg, PEqualNP.CircuitLowerBounds.GateOp.eval, q1fx, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qud bank i.val k
  · simp only [qwg, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, qud]
theorem qr8 {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl q1w0 bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (q1w0 bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [q1w0, List.map_append, List.map_cons, List.map_nil,
        qxi bank i g (hfan g List.mem_cons_self).1]
    rw [ih (q1w0 bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
theorem q5 {mask w : Nat} {bank : List Nat}
    (av : qit mask bank w) : qny mask bank w :=
  ⟨w, w, av, av, Or.inl (by simp)⟩
theorem qba {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op = .and ∨ g.op = .or) (hlen : g.inputs.length ≤ 2) :
    qny (q1d7 rows) (bank.map BitVec.toNat) (qwg bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  have zeroAv : qit (q1d7 rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : qit (q1d7 rows) (bank.map BitVec.toNat) (q1d7 rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact q5 (by simpa [qwg, q1d7] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact q5 (by simpa [qwg] using qdp bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, qdp bank a, qdp bank b,
            Or.inl (by simp [qwg, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact q5 (by simpa [qwg] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact q5 (by simpa [qwg] using qdp bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, qdp bank a, qdp bank b,
            Or.inr (by simp [qwg, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
theorem qek {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate) (hop : g.op = .not) :
    qrc (q1d7 rows) (bank.map BitVec.toNat) (qwg bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  subst hop
  have zeroAv : qit (q1d7 rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  cases ins with
  | nil => exact ⟨0, zeroAv, by simpa [qwg] using q22n (0 : BitVec rows)⟩
  | cons a _ => exact ⟨_, qdp bank a, by simpa [qwg] using q22n (bank.getD a 0)⟩
theorem qy6 {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate) (nb : Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2)
    (hnot : (gs.filter fun g => @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.not)
      (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb) :
    ∃ vs, vs.length = gs.length ∧ qs3 (q1d7 rows) (bank.map BitVec.toNat) nb vs ∧
      ∀ v ∈ gs.foldl q1w0 bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  letI : DecidableEq PEqualNP.CircuitLowerBounds.GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  induction gs generalizing bank nb with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := qwg bank g
    have hg := hfan g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, g'.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g'.inputs.length ≤ 2 := fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')
    have hop := hg.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have eq : (q1w0 bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [q1w0, v]
    have swapSup : ∀ u ∈ bank.map BitVec.toNat ++ [v.toNat],
        qit (q1d7 rows) (v.toNat :: bank.map BitVec.toNat) u := by
      intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    rcases hop with hAnd | hOr | hNot
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hAnd] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (q1w0 bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qs3 (q1d7 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        qgz swapSup build
      have gm := qba bank g (Or.inl hAnd) hg.2
      refine ⟨v.toNat :: xs, by simp [len], ?_, ?_⟩
      · cases nb with
        | zero => exact ⟨gm, b'⟩
        | succ nb => exact Or.inl ⟨gm, b'⟩
      · intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hOr] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (q1w0 bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qs3 (q1d7 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        qgz swapSup build
      have gm := qba bank g (Or.inr hOr) hg.2
      refine ⟨v.toNat :: xs, by simp [len], ?_, ?_⟩
      · cases nb with
        | zero => exact ⟨gm, b'⟩
        | succ nb => exact Or.inl ⟨gm, b'⟩
      · intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
    · cases nb with
      | zero =>
        simp [List.filter_cons, hNot] at hnot
      | succ nb =>
        have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
            (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
          simp only [List.filter_cons, hNot, decide_true, ite_true, List.length_cons] at hnot
          omega
        obtain ⟨xs, len, build, sub⟩ := ih (q1w0 bank g) nb hrest hnot'
        rw [eq] at build
        have b' : qs3 (q1d7 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
          qgz swapSup build
        have gn := qek bank g hNot
        refine ⟨v.toNat :: xs, by simp [len], Or.inr ⟨gn, b'⟩, ?_⟩
        intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem qs9 {nb m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : q22h nb m1 b1 g1 min) : q22h nb m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h
theorem qsi {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl q1w0 raw).getD C.output 0 = goal := by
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
  have hbits := qr8 raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← qud]
theorem qiv {n m nb : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : q22h nb (q1d7 (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ nb ∧ C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hnot, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := qy6 raw C.gates nb hfan hnot
  let eb := C.gates.foldl q1w0 raw
  have same : eb.getD C.output 0 = goal := qsi raw goal A hRaw hGoal C hfan hrep
  have av : qit (q1d7 (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega
theorem q8 {nb mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : q22h nb mask stock goal min) : q22h nb mask raw goal min := by
  have hs : ∀ w ∈ raw, qit mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  exact qna bound hs
def q231 : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
def q22w : Nat := 0x22f0e89cc
def q22r : Nat := 0x2cb
abbrev q222 : Nat := q22w &&& q22r
abbrev qp1 : List Nat := qa3 q22r q231 [0, 6, 7, 9, 1]
def qr7 := qa7 qp1 [787968, 1545, 1051648, 265225, 527881]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1x6 : q22h 0 q22r qp1 q222 4 := by
  apply qd (witnesses := qr7)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q21o : Nat := 0x3cf
abbrev q229 : Nat := q22w &&& q21o
abbrev qpz : List Nat := qa3 q21o q231 [0, 6, 7, 8, 9, 1]
def qrg := qa7 qpz [787456, 1050112, 1545, 1313792, 265225, 527881]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20j : q22h 0 q21o qpz q229 5 := by
  apply qd (witnesses := qrg)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q21n : Nat := 0x249249
abbrev q228 : Nat := q22w &&& q21n
abbrev qn9 : List Nat := qa3 q21n q231 [0, 1, 2, 6, 9, 3]
def qru := qa7 qn9 [1050112, 1545, 265216, 789513, 531977, 1319936]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1xt : q22h 0 q21n qn9 q228 5 := by
  apply qd (witnesses := qru)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q22a : Nat := 0xd34d
abbrev q21z : Nat := q22w &&& q22a
abbrev qmi : List Nat := qa3 q22a q231 [0, 1, 6, 8, 9, 2]
def q21m : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1wf : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 8, 3, 15, 6, 6, 6, 6, 6, 6, 6, 0, 9, 12, 14, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def q1mx : (Nat × Nat) := (0x1c0f0483c1c080482012060001812030000c1c02060080002, 11)
def qqr := qa7 qmi [787456, 1038, 1050112, 265216, 527369, 1318409]
def q1wr : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x12403300a4601 0x4328a634433420102028994056403334101c003f 7 3 12 3 1 3
def q21y : (Nat → Nat × Nat) := fun i => qxj 3 14 0xc8059a4668414203841f8 i
def q22j := qom q22a 11 (qr3 qmi 0x30061830e180f001f 0x2832d0a080ad68029 11) 6 q21y
def q1f7 := q1le q22a qmi 6 0 q21y
def quu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d245018034c2ca2431cf14420204e 6 i.val)
def qfy (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d245018034c2ca2431cf14420204e 6 i.val)
def qug : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffff3eb6, 0), (0x8, 5), (0x40, 9), (0x1, 14)], [(0x100, 5), (0x8000, 9), (0x4000, 14)])], quu, qfy)]
def q1tz := q1na qug
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20f : qyg q22a q21z 36 q1tz := qaj (by decide +kernel)
def q1yx := qnl q22a q21z q1wf (qcf q21z q21m) 6 q1f7 q1tz q1wr q1mx q22j
def q1cw (token : Nat) : Bool :=
  let s := q16r qmi 6 0 token
  !qdb qqr s.2.2.1 || q1eq q22a q21z q1wf (qcf q21z q21m) s ||
  q21q 6 q1f7 q1tz q1wr 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qox : q15e 0 64 q1cw = true := by decide +kernel
theorem q1vw : qjg q22a q21z q1wf (qcf q21z q21m) qqr (q21q 6 q1f7 q1tz q1wr 0) qmi 6 0 = true := qox
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1e9 : q15e 0 6 q1yx = true := by decide +kernel
theorem q1o8 : q15e 0 6 q1yx = true := q1e9
theorem q21e : q22p q21m := show q22p [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1so : q22h 0 q22a qmi q21z 7 := by
  apply qoy _ _ _ _ q20f _ _ _ q21e _ q1vw q1o8
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q22t : Nat := 0x1c71c
abbrev q22b : Nat := q22w &&& q22t
abbrev qq9 : List Nat := qa3 q22t q231 [0, 1, 8, 9, 10, 2]
def q22d : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1vj : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 8, 3, 15, 2, 2, 2, 2, 2, 2, 2, 2, 9, 4, 10, 14, 16, 9, 9, 9, 9, 9, 9, 9], rfl⟩
def q1eb : (Nat × Nat) := (0x0, 0)
def qs6 := qa7 qq9 [525316, 1038, 787972, 266254, 1318409]
def q1tm : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q21w : (Nat → Nat × Nat) := fun _ => (0,0)
def q21p := qom q22t 0 (qr3 qq9 0x0 0x0 0) 4 q21w
def q1gw := q1le q22t qq9 4 0 q21w
def qva : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1zl := q1na qva
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1zn : qyg q22t q22b 36 q1zl := qaj (by decide +kernel)
def q21a := qnl q22t q22b q1vj (qcf q22b q22d) 0 q1gw q1zl q1tm q1eb q21p
def q1m1 (token : Nat) : Bool :=
  let s := q16r qq9 4 0 token
  !qdb qs6 s.2.2.1 || q1eq q22t q22b q1vj (qcf q22b q22d) s ||
  q21q 0 q1gw q1zl q1tm 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn6 : q15e 0 64 q1m1 = true := by decide +kernel
theorem q1ve : qjg q22t q22b q1vj (qcf q22b q22d) qs6 (q21q 0 q1gw q1zl q1tm 0) qq9 4 0 = true := qn6
theorem q1id : q15e 0 0 q21a = true := rfl
theorem q1ug : q22p q22d := show q22p [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1um : q22h 0 q22t qq9 q22b 5 := by
  apply qoy _ _ _ _ q1zn _ _ _ q1ug _ q1ve q1id
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q225 : Nat := 0x2cb2c
abbrev q22l : Nat := q22w &&& q225
abbrev qli : List Nat := qa3 q225 q231 [0, 1, 8, 9, 11, 2]
def q224 : (Nat × Nat × List Nat × Nat × Nat) := (0, q225, qli, 7, q22l)
def q22e : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1yw : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 8, 3, 11, 15, 17, 2, 2, 2, 2, 2, 2, 9, 5, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9], rfl⟩
def q1p1 : (Nat × Nat) := (0x70440a110703c120f0482c0a0b0702012080480c0a03070080a02, 12)
def qri := qa7 qli [525317, 1038, 787973, 266254, 1054217, 1318409]
def q1th : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0xcc8e1 0x60a199a101cdc812ca041a003f 5 2 11 2 2 2
def q22q : (Nat → Nat × Nat) := fun i => qxj 3 9 0xa1b8b43f8 i
def q21v := qom q225 12 (qr3 qli 0xf00cc030c0330f000f 0xa22445198a22198445 12) 6 q22q
def q1ok := q1le q225 qli 6 0 q22q
def qyj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d22d020934c44a38f1c6144083040 6 i.val)
def qdr (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d22d020934c44a38f1c6144083040 6 i.val)
def qw1 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d23d044e34c0ca1421c62442c8040 6 i.val)
def qcu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d23d044e34c0ca1421c62442c8040 6 i.val)
def qvn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d22102c934c08a1431c638444f040 6 i.val)
def qgj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d20d008534c3ca3911c624420b040 6 i.val)
def qyo : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffd34f3, 0), (0x4, 1), (0x200, 5), (0x800, 6), (0x100, 7)], [(0x8, 1), (0x4000, 5), (0x20000, 6), (0x8000, 7)])], qyj, qdr), ([([(0xffffd74d3, 0), (0x8000, 2), (0x20, 4), (0x4, 6), (0x8, 8)], [(0x20000, 2), (0x200, 4), (0x100, 6), (0x800, 8)])], qw1, qcu), ([([(0xffffd34d3, 0), (0x820, 4), (0x208, 5), (0x104, 9)], [(0x4000, 9), (0x8000, 13), (0x20000, 14)])], qvn, qgj)]
def q1sh := q1na qyo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q210 : qyg q225 q22l 36 q1sh := qaj (by decide +kernel)
def q1sn := qnl q225 q22l q1yw (qcf q22l q22e) 4 q1ok q1sh q1th q1p1 q21v
def q1pk (token : Nat) : Bool :=
  let s := q16r qli 6 0 token
  !qdb qri s.2.2.1 || q1eq q225 q22l q1yw (qcf q22l q22e) s ||
  q21q 4 q1ok q1sh q1th 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qls : q15e 0 64 q1pk = true := by decide +kernel
theorem q1v5 : qjg q225 q22l q1yw (qcf q22l q22e) qri (q21q 4 q1ok q1sh q1th 0) qli 6 0 = true := qls
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1fc : q15e 0 4 q1sn = true := by decide +kernel
theorem q1rf : q15e 0 4 q1sn = true := q1fc
theorem q1z3 : q22p q22e := show q22p [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1vx : q22h 0 q225 qli q22l 7 := by
  apply qoy _ _ _ _ q210 _ _ _ q1z3 _ q1v5 q1rf
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q21s : Nat := 0x1c01c7
abbrev q227 : Nat := q22w &&& q21s
abbrev qnp : List Nat := qa3 q21s q231 [0, 1, 6, 7, 8, 3]
def qrj := qa7 qnp [1049600, 1044, 265216, 1319936, 533524, 796180]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1xa : q22h 0 q21s qnp q227 5 := by
  apply qd (witnesses := qrj)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q221 : Nat := 0x34034d
abbrev q21r : Nat := q22w &&& q221
abbrev qo3 : List Nat := qa3 q221 q231 [0, 1, 6, 8, 9, 3]
def q21u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d64d140f38d4943152ca0021c3144188049 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1wz : q22h 0 q221 qo3 q21r 7 := by
  apply q7 q21u q1so
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q22o : Nat := 0x34d00d
abbrev q22f : Nat := q22w &&& q22o
abbrev qpx : List Nat := qa3 q22o q231 [0, 2, 6, 8, 9, 3]
def q22g : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1xn : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 3, 15, 18, 2, 2, 2, 2, 2, 2, 2, 2, 0, 12, 14, 20, 21, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def q1c9 : (Nat × Nat) := (0x0, 0)
def qrf := qa7 qpx [787456, 1038, 1050112, 269845, 1319936, 533524]
def q212 : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q22c : (Nat → Nat × Nat) := fun _ => (0,0)
def q22k := qom q22o 0 (qr3 qpx 0x0 0x0 0) 5 q22c
def q1qq := q1le q22o qpx 5 0 q22c
def qwk : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1rx := q1na qwk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1te : qyg q22o q22f 36 q1rx := qaj (by decide +kernel)
def q1t2 := qnl q22o q22f q1xn (qcf q22f q22g) 0 q1qq q1rx q212 q1c9 q22k
def q1e2 (token : Nat) : Bool :=
  let s := q16r qpx 5 0 token
  !qdb qrf s.2.2.1 || q1eq q22o q22f q1xn (qcf q22f q22g) s ||
  q21q 0 q1qq q1rx q212 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq4 : q15e 0 64 q1e2 = true := by decide +kernel
theorem q1td : qjg q22o q22f q1xn (qcf q22f q22g) qrf (q21q 0 q1qq q1rx q212 0) qpx 5 0 = true := qq4
theorem q1qr : q15e 0 0 q1t2 = true := rfl
theorem q1wc : q22p q22g := show q22p [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1wv : q22h 0 q22o qpx q22f 6 := by
  apply qoy _ _ _ _ q1te _ _ _ q1wc _ q1td q1qr
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q22u : Nat := 0x38038e
abbrev q22i : Nat := q22w &&& q22u
abbrev qoz : List Nat := qa3 q22u q231 [0, 1, 7, 8, 9, 3]
def q21x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d649140f38d4d43152ca0421831441c8009 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1wp : q22h 0 q22u qoz q22i 7 := by
  apply q7 q21x q1so
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1xd : Nat := 0x9249249
abbrev q1z2 : Nat := q22w &&& q1xd
abbrev qjb : List Nat := qa3 q1xd q231 [0, 1, 2, 3, 6, 9, 4]
def qnu := qa7 qjb [1312256, 1545, 265216, 1051657, 531977, 795648, 1585152]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1pg : q22h 0 q1xd qjb q1z2 6 := by
  apply qd (witnesses := qnu)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q1zk : Nat := 0x35d75
abbrev q1v7 : Nat := q22w &&& q1zk
abbrev qj7 : List Nat := qa3 q1zk q231 [0, 1, 6, 8, 10, 11, 2]
def q1x9 : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1r1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 8, 11, 17, 6, 6, 6, 6, 6, 6, 6, 0, 4, 10, 5, 12, 14, 16, 0, 0, 0, 0, 0], rfl⟩
def q104 : (Nat × Nat) := (0x1c11060440a1100044140b0282c1c08050201806050180006070081802028080002, 15)
def qpy := qa7 qj7 [787456, 1038, 265216, 527370, 1316362, 1581573]
def q1r8 : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x208000e4701 0x56342040c940b64093414034301c1012006f 7 3 12 3 1 3
def q1ty : (Nat → Nat × Nat) := fun i => qxj 3 14 0xc6941a103842020244378 i
def q20k := qom q1zk 15 (qr3 qj7 0x1e003f000000031e01c03f8000f 0x1853090104a08210a1542501a13 15) 6 q1ty
def q12o := q1le q1zk qj7 6 0 q1ty
def qqw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d20843c534020a24b1c63900d104c 6 i.val)
def qbi (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d20843c534020a24b1c63900d104c 6 i.val)
def qrv : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffca6ca, 0), (0x100, 3), (0x20, 9), (0x11, 12), (0x4, 15)], [(0x800, 3), (0x4000, 9), (0x11000, 12), (0x20000, 15)])], qqw, qbi)]
def q1qh := q1na qrv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1bx : qyg q1zk q1v7 36 q1qh := qaj (by decide +kernel)
def q1cm := qnl q1zk q1v7 q1r1 (qcf q1v7 q1x9) 6 q12o q1qh q1r8 q104 q20k
def q137 (token : Nat) : Bool :=
  let s := q16r qj7 6 0 token
  !qdb qpy s.2.2.1 || q1eq q1zk q1v7 q1r1 (qcf q1v7 q1x9) s ||
  q21q 6 q12o q1qh q1r8 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qha : q15e 0 64 q137 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qfs : q15e 64 64 q137 = true := by decide +kernel
theorem qap : q15e 0 128 q137 = true := (@qa9 0 64 64 q137 qha qfs)
theorem q1rn : qjg q1zk q1v7 q1r1 (qcf q1v7 q1x9) qpy (q21q 6 q12o q1qh q1r8 0) qj7 6 0 = true := qap
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12i : q15e 0 6 q1cm = true := by decide +kernel
theorem q12n : q15e 0 6 q1cm = true := q12i
theorem q1g6 : q22p q1x9 := show q22p [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ky : q22h 0 q1zk qj7 q1v7 7 := by
  apply qoy _ _ _ _ q1bx _ _ _ q1g6 _ q1rn q12n
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1ts : Nat := 0x3cf3c
abbrev q1uz : Nat := q22w &&& q1ts
abbrev qkl : List Nat := qa3 q1ts q231 [0, 1, 8, 9, 10, 11, 2]
def qp7 := qa7 qkl [525316, 1038, 787972, 266254, 1316361, 1580553]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1q6 : q22h 0 q1ts qkl q1uz 7 := by
  apply q2q (witnesses := qp7) (cut := q225)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qli) (by decide +kernel)
  · exact q1vx
  · decide +kernel
def q1rz : Nat := 0x34d34d
abbrev q1ux : Nat := q22w &&& q1rz
abbrev qla : List Nat := qa3 q1rz q231 [0, 1, 2, 6, 8, 9, 3]
def qot := qa7 qla [1049600, 1038, 1312256, 265216, 789513, 531977, 1582080]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1kp : q22h 0 q1rz qla q1ux 8 := by
  apply q2q (witnesses := qot) (cut := q22a)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qmi) (by decide +kernel)
  · exact q1so
  · decide +kernel
def q1u9 : Nat := 0x3c03cf
abbrev q1yi : Nat := q22w &&& q1u9
abbrev qhn : List Nat := qa3 q1u9 q231 [0, 1, 6, 7, 8, 9, 3]
def qq3 := qa7 qhn [1049600, 1044, 1312256, 265216, 527369, 790025, 1582080]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ez : q22h 0 q1u9 qhn q1yi 8 := by
  apply q2q (witnesses := qq3) (cut := q22u)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qoz) (by decide +kernel)
  · exact q1wp
  · decide +kernel
def q1z0 : Nat := 0x3cf00f
abbrev q1ul : Nat := q22w &&& q1z0
abbrev qkf : List Nat := qa3 q1z0 q231 [0, 2, 6, 7, 8, 9, 3]
def qlz := qa7 qkf [1049600, 1038, 1312256, 269845, 1582080, 533524, 796180]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1jv : q22h 0 q1z0 qkf q1ul 7 := by
  apply q2q (witnesses := qlz) (cut := q22o)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qpx) (by decide +kernel)
  · exact q1wv
  · decide +kernel
def q1xg : Nat := 0xb40b6d
abbrev q1rt : Nat := q22w &&& q1xg
abbrev qju : List Nat := qa3 q1xg q231 [0, 1, 6, 8, 9, 11, 3]
def qq1 := qa7 qju [787456, 1044, 1050112, 265216, 527369, 1316361, 1582080]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1od : q22h 0 q1xg qju q1rt 8 := by
  apply q2q (witnesses := qq1) (cut := q221)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qo3) (by decide +kernel)
  · exact q1wz
  · decide +kernel
def q1yt : Nat := 0xb6d02d
abbrev q1sc : Nat := q22w &&& q1yt
abbrev qho : List Nat := qa3 q1yt q231 [0, 2, 6, 8, 9, 11, 3]
def qq8 := qa7 qho [787456, 1038, 1050112, 269845, 1319436, 1582080, 533524]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ew : q22h 0 q1yt qho q1sc 7 := by
  apply q2q (witnesses := qq8) (cut := q22o)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qpx) (by decide +kernel)
  · exact q1wv
  · decide +kernel
def q1xj : Nat := 0xd00d34d
abbrev q1xb : Nat := q22w &&& q1xj
abbrev qib : List Nat := qa3 q1xj q231 [0, 1, 2, 6, 8, 9, 4]
def qnq := qa7 qib [1049600, 1038, 1312256, 265216, 789513, 531977, 1585152]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ex : q22h 0 q1xj qib q1xb 8 := by
  apply q2q (witnesses := qnq) (cut := q22a)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qmi) (by decide +kernel)
  · exact q1so
  · decide +kernel
def q203 : Nat := 0xd34d00d
abbrev q1s7 : Nat := q22w &&& q203
abbrev qin : List Nat := qa3 q203 q231 [0, 2, 3, 6, 8, 9, 4]
def qpw := qa7 qin [1049600, 1038, 1312256, 269845, 533504, 795668, 1585152]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1dn : q22h 0 q203 qin q1s7 7 := by
  apply q2q (witnesses := qpw) (cut := q22o)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qpx) (by decide +kernel)
  · exact q1wv
  · decide +kernel
def q1z1 : Nat := 0x1d75d000
abbrev q21b : Nat := q22w &&& q1z1
abbrev qi7 : List Nat := qa3 q1z1 q231 [2, 3, 6, 8, 9, 10, 4]
def q1ya (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de7595d344d2ca2481c649615511461c0db09a31004f00e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1k3 : q22h 0 q1z1 qi7 q21b 7 := by
  apply q7 q1ya q1ky
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1v2 : Nat := 0x25025965
abbrev q1z4 : Nat := q22w &&& q1v2
abbrev qjl : List Nat := qa3 q1v2 q231 [0, 1, 2, 6, 8, 11, 4]
def qng := qa7 qjl [1049600, 1038, 265216, 532997, 1319436, 1585152]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1rh : q22h 0 q1v2 qjl q1z4 5 := by
  apply qd (witnesses := qng)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q1vp : Nat := 0x2fbef
abbrev q1u5 : Nat := q22w &&& q1vp
abbrev qh4 : List Nat := qa3 q1vp q231 [0, 1, 6, 7, 8, 9, 11, 2]
def qnr := qa7 qh4 [1049600, 1038, 1312256, 265216, 527369, 790025, 1578505, 1842697]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1m4 : q22h 0 q1vp qh4 q1u5 9 := by
  apply q2q (witnesses := qnr) (cut := q22a)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qmi) (by decide +kernel)
  · exact q1so
  · decide +kernel
def q1tn : Nat := 0xbc0bef
abbrev q1zf : Nat := q22w &&& q1tn
abbrev qhi : List Nat := qa3 q1tn q231 [0, 1, 6, 7, 8, 9, 11, 3]
def qml := qa7 qhi [1049600, 1044, 1312256, 265216, 527369, 790025, 1578505, 1844224]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1nz : q22h 0 q1tn qhi q1zf 9 := by
  apply q2q (witnesses := qml) (cut := q221)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qo3) (by decide +kernel)
  · exact q1wz
  · decide +kernel
def q1up : Nat := 0xbef02f
abbrev q218 : Nat := q22w &&& q1up
abbrev qj2 : List Nat := qa3 q1up q231 [0, 2, 6, 7, 8, 9, 11, 3]
def qn8 := qa7 qj2 [1049600, 1038, 1312256, 269845, 1581580, 1844224, 533524, 796180]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1oh : q22h 0 q1up qj2 q218 8 := by
  apply q2q (witnesses := qn8) (cut := q22o)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qpx) (by decide +kernel)
  · exact q1wv
  · decide +kernel
def q1yo : Nat := 0xd34d34d
abbrev q1tw : Nat := q22w &&& q1yo
abbrev qk6 : List Nat := qa3 q1yo q231 [0, 1, 2, 3, 6, 8, 9, 4]
def qno := qa7 qk6 [1311744, 1038, 1574400, 265216, 1051657, 531977, 795648, 1847296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1c3 : q22h 0 q1yo qk6 q1tw 9 := by
  apply q2q (witnesses := qno) (cut := q22a)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qmi) (by decide +kernel)
  · exact q1so
  · decide +kernel
def q20m : Nat := 0xb6db6d
abbrev q1yu : Nat := q22w &&& q20m
abbrev qhj : List Nat := qa3 q20m q231 [0, 1, 2, 6, 8, 9, 11, 3]
def qmk := qa7 qhj [1049600, 1038, 1312256, 265216, 789513, 1578505, 531977, 1844224]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1i3 : q22h 0 q20m qhj q1yu 9 := by
  apply q2q (witnesses := qmk) (cut := q22a)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qmi) (by decide +kernel)
  · exact q1so
  · decide +kernel
def q1x7 : Nat := 0xd75d75
abbrev q1zm : Nat := q22w &&& q1x7
abbrev qh1 : List Nat := qa3 q1x7 q231 [0, 1, 2, 6, 8, 10, 11, 3]
def qmo := qa7 qh1 [1049600, 1038, 265216, 789514, 1578506, 532997, 1844224]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1j6 : q22h 0 q1x7 qh1 q1zm 8 := by
  apply q2q (witnesses := qmo) (cut := q1zk)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qj7) (by decide +kernel)
  · exact q1ky
  · decide +kernel
def q1tq : Nat := 0xf3c03cf
abbrev q1ut : Nat := q22w &&& q1tq
abbrev qia : List Nat := qa3 q1tq q231 [0, 1, 3, 6, 7, 8, 9, 4]
def qpn := qa7 qia [1311744, 1044, 1574400, 265216, 789513, 1052169, 533504, 1847296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1cj : q22h 0 q1tq qia q1ut 9 := by
  apply q2q (witnesses := qpn) (cut := q221)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qo3) (by decide +kernel)
  · exact q1wz
  · decide +kernel
def q1y9 : Nat := 0xf3cf00f
abbrev q1yz : Nat := q22w &&& q1y9
abbrev qkj : List Nat := qa3 q1y9 q231 [0, 2, 3, 6, 7, 8, 9, 4]
def qmv := qa7 qkj [1311744, 1038, 1574400, 269845, 533504, 795668, 1058324, 1847296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b9 : q22h 0 q1y9 qkj q1yz 8 := by
  apply q2q (witnesses := qmv) (cut := q22o)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qpx) (by decide +kernel)
  · exact q1wv
  · decide +kernel
def q1ss : Nat := 0x1d01d75d
abbrev q1wx : Nat := q22w &&& q1ss
abbrev qj0 : List Nat := qa3 q1ss q231 [0, 1, 2, 6, 8, 9, 10, 4]
def qmn := qa7 qj0 [1049600, 1038, 1312256, 265216, 789513, 531977, 1847296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1g1 : q22h 0 q1ss qj0 q1wx 8 := by
  apply q2q (witnesses := qmn) (cut := q22a)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qmi) (by decide +kernel)
  · exact q1so
  · decide +kernel
def q20y : Nat := 0x1d75d01d
abbrev q1yd : Nat := q22w &&& q20y
abbrev qj5 : List Nat := qa3 q20y q231 [0, 2, 3, 6, 8, 9, 10, 4]
def qmh := qa7 qj5 [1049600, 1038, 1312256, 269845, 533504, 795668, 1847296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1cz : q22h 0 q20y qj5 q1yd 8 := by
  apply q2q (witnesses := qmh) (cut := q1z1)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qi7) (by decide +kernel)
  · exact q1k3
  · decide +kernel
def q20z : Nat := 0x2d02db6d
abbrev q1y3 : Nat := q22w &&& q20z
abbrev qjs : List Nat := qa3 q20z q231 [0, 1, 2, 6, 8, 9, 11, 4]
def qqa := qa7 qjs [1049600, 1038, 1312256, 265216, 789513, 1578505, 531977, 1847296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1dz : q22h 0 q20z qjs q1y3 9 := by
  apply q2q (witnesses := qqa) (cut := q22a)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qmi) (by decide +kernel)
  · exact q1so
  · decide +kernel
def q21g : Nat := 0x2db40b6d
abbrev q1un : Nat := q22w &&& q21g
abbrev qhp : List Nat := qa3 q21g q231 [0, 1, 3, 6, 8, 9, 11, 4]
def qnz := qa7 qhp [1049600, 1044, 1312256, 265216, 789513, 1578505, 533504, 1847296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1bd : q22h 0 q21g qhp q1un 9 := by
  apply q2q (witnesses := qnz) (cut := q221)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qo3) (by decide +kernel)
  · exact q1wz
  · decide +kernel
def q1w4 : Nat := 0x2db6d02d
abbrev q1ze : Nat := q22w &&& q1w4
abbrev qky : List Nat := qa3 q1w4 q231 [0, 2, 3, 6, 8, 9, 11, 4]
def qo9 := qa7 qky [1049600, 1038, 1312256, 269845, 1581580, 533504, 795668, 1847296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1gs : q22h 0 q1w4 qky q1ze 8 := by
  apply q2q (witnesses := qo9) (cut := q22o)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qpx) (by decide +kernel)
  · exact q1wv
  · decide +kernel
def q1wh : Nat := 0x35035d75
abbrev q1tj : Nat := q22w &&& q1wh
abbrev qks : List Nat := qa3 q1wh q231 [0, 1, 2, 6, 8, 10, 11, 4]
def qpo := qa7 qks [1049600, 1038, 265216, 789514, 1578506, 532997, 1847296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1cl : q22h 0 q1wh qks q1tj 8 := by
  apply q2q (witnesses := qpo) (cut := q1zk)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qj7) (by decide +kernel)
  · exact q1ky
  · decide +kernel
def q208 : Nat := 0x3c03cf3c
abbrev q20s : Nat := q22w &&& q208
abbrev qk0 : List Nat := qa3 q208 q231 [0, 1, 2, 8, 9, 10, 11, 4]
def q1ys : List (Nat × Nat × List Nat × Nat × Nat) := [q224]
def q1c2 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 8, 3, 15, 11, 17, 26, 27, 29, 2, 2, 2, 14, 9, 4, 10, 16, 5, 28, 14, 14, 14, 14, 14], rfl⟩
def q141 : (Nat × Nat) := (0xe0740a1d0e06c121b0e0681c1a070440a110703c120f0482c0a0b0702012080480c0a03070080a02, 18)
def qou := qa7 qk0 [787460, 1038, 1050116, 266254, 1578505, 531977, 1848334]
def q1jy : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x5caa54198800000081a983201 0x1bb1c9c146d8a26668a810518e0a048402218105d8f2cc752638382a1814840a39c55c629c71452cda866b0b34242110104108000df 9 4 11 4 2 4
def q1y6 : (Nat → Nat × Nat) := fun i => qxj 4 12 0x4214112a2292123113103282401df0 i
def q219 := qom q208 18 (qr3 qk0 0xfc0030cc000000c30c0c0cc0f00003c0000f 0xa80010445a80004198068881a22106610445 18) 8 q1y6
def q16g := q1le q208 qk0 8 0 q1y6
def qsf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c69b6585d65544d22ca20934c45038f1c6144083040 6 i.val)
def qbp (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c69b6585d65544d22ca20934c45038f1c6144083040 6 i.val)
def qqv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de6dc75a6585d65544d23d044e34c0c41421c624a2c8040 6 i.val)
def qaz (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de6dc75a6585d65544d23d044e34c0c41421c624a2c8040 6 i.val)
def qqn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c75b6585d65544d220a2c934c0841431c639044f040 6 i.val)
def qb5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de6dc69d6585d65544d20c408534c3d03911c624a20b040 6 i.val)
def qqq : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xff3fc30f3, 0), (0x4000004, 1), (0x200, 5), (0xc00, 6), (0x100, 7)], [(0x8000008, 1), (0x4000, 5), (0x30000, 6), (0x8000, 7)])], qsf, qbp), ([([(0xfd7fd70c3, 0), (0x8008000, 2), (0x20, 4), (0x14, 6), (0x8, 8)], [(0x20020000, 2), (0x200, 4), (0x500, 6), (0x800, 8)])], qqv, qaz), ([([(0xfd3fc30c3, 0), (0x4000000, 3), (0x820, 4), (0x208, 5), (0x410, 6), (0x104, 9)], [(0x8000000, 1), (0x20000000, 2), (0x4000, 9), (0x10000, 12), (0x8000, 13), (0x20000, 14)])], qqn, qb5)]
def q1iy := q1na qqq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1hh : qyg q208 q20s 36 q1iy := qaj (by decide +kernel)
def q1iq := qnl q208 q20s q1c2 (qcf q20s q1ys) 10 q16g q1iy q1jy q141 q219
def qzy (token : Nat) : Bool :=
  let s := q16r qk0 8 0 token
  !qdb qou s.2.2.1 || q1eq q208 q20s q1c2 (qcf q20s q1ys) s ||
  q21q 10 q16g q1iy q1jy 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgt : q15e 0 64 qzy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qew : q15e 64 64 qzy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa2 : q15e 128 64 qzy = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbd : q15e 192 64 qzy = true := by decide +kernel
theorem qaq : q15e 0 256 qzy = true := (@qa9 0 128 128 qzy (@qa9 0 64 64 qzy qgt qew) (@qa9 128 64 64 qzy qa2 qbd))
theorem q1bu : qjg q208 q20s q1c2 (qcf q20s q1ys) qou (q21q 10 q16g q1iy q1jy 0) qk0 8 0 = true := qaq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12z : q15e 0 10 q1iq = true := by decide +kernel
theorem qzq : q15e 0 10 q1iq = true := q12z
theorem q1nr : q22p q1ys := qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1vx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1mm : q22h 0 q208 qk0 q20s 9 := by
  apply qoy _ _ _ _ q1hh _ _ _ q1nr _ q1bu qzq
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1ys, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1w8 : Nat := 0xb40b6d02d
abbrev q21f : Nat := q22w &&& q1w8
abbrev qka : List Nat := qa3 q1w8 q231 [0, 2, 3, 6, 8, 9, 11, 5]
def qns := qa7 qka [1049600, 1038, 1312256, 269845, 1581580, 533504, 795668, 1851925]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1qf : q22h 0 q1w8 qka q21f 8 := by
  apply q2q (witnesses := qns) (cut := q22o)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qpx) (by decide +kernel)
  · exact q1wv
  · decide +kernel
def q204 : Nat := 0xbefbef
abbrev q1tt : Nat := q22w &&& q204
abbrev qhl : List Nat := qa3 q204 q231 [0, 1, 2, 6, 7, 8, 9, 11, 3]
def qmg := qa7 qhl [1311744, 1038, 1574400, 265216, 789513, 1052169, 1840649, 531977, 2106368]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1bg : q22h 0 q204 qhl q1tt 10 := by
  apply q2q (witnesses := qmg) (cut := q22a)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qmi) (by decide +kernel)
  · exact q1so
  · decide +kernel
def q1zv : Nat := 0x2db6db6d
abbrev q1sd : Nat := q22w &&& q1zv
abbrev qhm : List Nat := qa3 q1zv q231 [0, 1, 2, 3, 6, 8, 9, 11, 4]
def qlj := qa7 qhm [1311744, 1038, 1574400, 265216, 1051657, 1840649, 531977, 795648, 2109440]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1j7 : q22h 0 q1zv qhm q1sd 10 := by
  apply q2q (witnesses := qlj) (cut := q22a)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qmi) (by decide +kernel)
  · exact q1so
  · decide +kernel
def q1w1 : Nat := 0x2f02fbef
abbrev q1s6 : Nat := q22w &&& q1w1
abbrev qkb : List Nat := qa3 q1w1 q231 [0, 1, 2, 6, 7, 8, 9, 11, 4]
def qnj := qa7 qkb [1311744, 1038, 1574400, 265216, 789513, 1052169, 1840649, 531977, 2109440]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1bj : q22h 0 q1w1 qkb q1s6 10 := by
  apply q2q (witnesses := qnj) (cut := q22a)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qmi) (by decide +kernel)
  · exact q1so
  · decide +kernel
def q1y5 : Nat := 0x2fbc0bef
abbrev q1tu : Nat := q22w &&& q1y5
abbrev qhx : List Nat := qa3 q1y5 q231 [0, 1, 3, 6, 7, 8, 9, 11, 4]
def qm7 := qa7 qhx [1311744, 1044, 1574400, 265216, 789513, 1052169, 1840649, 533504, 2109440]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1oj : q22h 0 q1y5 qhx q1tu 10 := by
  apply q2q (witnesses := qm7) (cut := q221)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qo3) (by decide +kernel)
  · exact q1wz
  · decide +kernel
def q1yf : Nat := 0x35d75d75
abbrev q213 : Nat := q22w &&& q1yf
abbrev ql9 : List Nat := qa3 q1yf q231 [0, 1, 2, 3, 6, 8, 10, 11, 4]
def qll := qa7 ql9 [1311744, 1038, 265216, 1051658, 1840650, 532997, 795648, 2109440]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1bz : q22h 0 q1yf ql9 q213 9 := by
  apply q2q (witnesses := qll) (cut := q1zk)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qj7) (by decide +kernel)
  · exact q1ky
  · decide +kernel
def q1zz : Nat := 0x3df7d03d
abbrev q200 : Nat := q22w &&& q1zz
abbrev qiy : List Nat := qa3 q1zz q231 [0, 2, 3, 6, 8, 9, 10, 11, 4]
def qmb := qa7 qiy [1049600, 1038, 1312256, 269845, 1843724, 533504, 795668, 2109440]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1f6 : q22h 0 q1zz qiy q200 9 := by
  apply q2q (witnesses := qmb) (cut := q1z1)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qi7) (by decide +kernel)
  · exact q1k3
  · decide +kernel
def q1s0 : Nat := 0x75d75d740
abbrev q1z6 : Nat := q22w &&& q1s0
abbrev qk1 : List Nat := qa3 q1s0 q231 [1, 2, 3, 4, 6, 8, 9, 10, 5]
def qov := qa7 qk1 [1051657, 3084, 1314825, 269833, 1580556, 533516, 798732, 2114057]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ga : q22h 0 q1s0 qk1 q1z6 9 := by
  apply q2q (witnesses := qov) (cut := q1z1)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qi7) (by decide +kernel)
  · exact q1k3
  · decide +kernel
def q1x4 : Nat := 0xb40b6db6d
abbrev q20n : Nat := q22w &&& q1x4
abbrev qjf : List Nat := qa3 q1x4 q231 [0, 1, 2, 3, 6, 8, 9, 11, 5]
def qpp := qa7 qjf [1311744, 1038, 1574400, 265216, 1051657, 1840649, 531977, 795648, 2114057]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1hc : q22h 0 q1x4 qjf q20n 10 := by
  apply q2q (witnesses := qpp) (cut := q22a)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qmi) (by decide +kernel)
  · exact q1so
  · decide +kernel
def q1u6 : Nat := 0xb6db6d02d
abbrev q1sl : Nat := q22w &&& q1u6
abbrev qjj : List Nat := qa3 q1u6 q231 [0, 2, 3, 4, 6, 8, 9, 11, 5]
def qmz := qa7 qjj [1311744, 1038, 1574400, 269845, 1843724, 533504, 1057812, 798720, 2114069]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ll : q22h 0 q1u6 qjj q1sl 9 := by
  apply q2q (witnesses := qmz) (cut := q22o)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qpx) (by decide +kernel)
  · exact q1wv
  · decide +kernel
def q1u2 : Nat := 0xbc0bef02f
abbrev q1xq : Nat := q22w &&& q1u2
abbrev qko : List Nat := qa3 q1u2 q231 [0, 2, 3, 6, 7, 8, 9, 11, 5]
def qne := qa7 qko [1311744, 1038, 1574400, 269845, 1843724, 533504, 795668, 1058324, 2114069]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1rd : q22h 0 q1u2 qko q1xq 9 := by
  apply q2q (witnesses := qne) (cut := q22o)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qpx) (by decide +kernel)
  · exact q1wv
  · decide +kernel
def q1sb : Nat := 0x2fbefbef
abbrev q1wm : Nat := q22w &&& q1sb
abbrev qjp : List Nat := qa3 q1sb q231 [0, 1, 2, 3, 6, 7, 8, 9, 11, 4]
def qmm := qa7 qjp [1573888, 1038, 1836544, 265216, 1051657, 1314313, 2102793, 531977, 795648, 2371584]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1l4 : q22h 0 q1sb qjp q1wm 11 := by
  apply q2q (witnesses := qmm) (cut := q22a)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qmi) (by decide +kernel)
  · exact q1so
  · decide +kernel
def q1wk : Nat := 0x3df7df7d
abbrev q1sz : Nat := q22w &&& q1wk
abbrev qil : List Nat := qa3 q1wk q231 [0, 1, 2, 3, 6, 8, 9, 10, 11, 4]
def qlr := qa7 qil [1311744, 1038, 1574400, 265216, 1051657, 2102793, 531977, 795648, 2371584]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1l8 : q22h 0 q1wk qil q1sz 11 := by
  apply q2q (witnesses := qlr) (cut := q208)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qk0) (by decide +kernel)
  · exact q1mm
  · decide +kernel
def q1u0 : Nat := 0xbc0befbef
abbrev q1zp : Nat := q22w &&& q1u0
abbrev qje : List Nat := qa3 q1u0 q231 [0, 1, 2, 3, 6, 7, 8, 9, 11, 5]
def qm6 := qa7 qje [1573888, 1038, 1836544, 265216, 1051657, 1314313, 2102793, 531977, 795648, 2376201]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1bk : q22h 0 q1u0 qje q1zp 11 := by
  apply q2q (witnesses := qm6) (cut := q22a)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qmi) (by decide +kernel)
  · exact q1so
  · decide +kernel
def q1x8 : Nat := 0xf7df7d03d
abbrev q1z7 : Nat := q22w &&& q1x8
abbrev qi3 : List Nat := qa3 q1x8 q231 [0, 2, 3, 4, 6, 8, 9, 10, 11, 5]
def qo2 := qa7 qi3 [1311744, 1038, 1574400, 269845, 2105868, 533504, 1057812, 798720, 2376213]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1gd : q22h 0 q1x8 qi3 q1z7 10 := by
  apply q2q (witnesses := qo2) (cut := q1z1)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qi7) (by decide +kernel)
  · exact q1k3
  · decide +kernel
def q1xi : Nat := 0xbefbefbef
abbrev q20v : Nat := q22w &&& q1xi
abbrev qii : List Nat := qa3 q1xi q231 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 5]
def qow := qa7 qii [1836032, 1038, 2098688, 265216, 1313801, 1576457, 2364937, 531977, 795648, 1060864, 2638345]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1lp : q22h 0 q1xi qii q20v 12 := by
  apply q2q (witnesses := qow) (cut := q22a)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qmi) (by decide +kernel)
  · exact q1so
  · decide +kernel
def q206 : Nat := 0xf7df7df7d
abbrev q1ui : Nat := q22w &&& q206
abbrev qhk : List Nat := qa3 q206 q231 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 5]
def qnn := qa7 qhk [1573888, 1038, 1836544, 265216, 1313801, 2364937, 531977, 795648, 1060864, 2638345]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1gp : q22h 0 q206 qhk q1ui 12 := by
  apply q2q (witnesses := qnn) (cut := q208)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qk0) (by decide +kernel)
  · exact q1mm
  · decide +kernel
def q1s4 : Nat := 0xfffffffff
abbrev q1sg : Nat := q22w &&& q1s4
abbrev qi0 : List Nat := qa3 q1s4 q231 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def qlu := qa7 qi0 [1836032, 1038, 2098688, 265216, 1313801, 1576457, 2627081, 531977, 795648, 1060864, 2900489]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ch : q22h 0 q1s4 qi0 q1sg 13 := by
  apply q2q (witnesses := qlu) (cut := q208)
  · unfold qt9; decide +kernel
  · exact qe (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qt9; decide +kernel
  · exact qb6 (old := qk0) (by decide +kernel)
  · exact q1mm
  · decide +kernel
def q1vn : Nat := 0x2cb
abbrev q1t7 : Nat := q22w &&& q1vn
abbrev qig : List Nat := qa3 q1vn q231 [0, 6, 7, 9, 1]
def q1uv : (Nat × Nat × List Nat × Nat × Nat) := (1, q1vn, qig, 4, q1t7)
def q1xw : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1i1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[3, 6, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 1, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def q189 : (Nat × Nat) := (0x481c02070480c0203, 4)
def qmc := qa7 qig []
def q1pq : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x2 0x1c09 4 2 5 1 1 2
def q1v9 : (Nat → Nat × Nat) := fun i => qxj 2 7 0x3024 i
def q1tv := qom q1vn 4 (qr3 qig 0xc3c03 0xaa505 4) 3 q1v9
def q115 := q1le q1vn qig 3 1 q1v9
def qrq : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1kf := q1na qrq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1h5 : qyg q1vn q1t7 36 q1kf := qaj (by decide +kernel)
def q1bs := qnl q1vn q1t7 q1i1 (qcf q1t7 q1xw) 2 q115 q1kf q1pq q189 q1tv
def q19b (token : Nat) : Bool :=
  let s := q16r qig 3 1 token
  !qdb qmc s.2.2.1 || q1eq q1vn q1t7 q1i1 (qcf q1t7 q1xw) s ||
  q21q 2 q115 q1kf q1pq 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qk9 : q15e 0 32 q19b = true := by decide +kernel
theorem q1qs : qjg q1vn q1t7 q1i1 (qcf q1t7 q1xw) qmc (q21q 2 q115 q1kf q1pq 0) qig 3 1 = true := qk9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15a : q15e 0 2 q1bs = true := by decide +kernel
theorem q14g : q15e 0 2 q1bs = true := q15a
theorem q1lg : q22p q1xw := show q22p [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1fy : q22h 1 q1vn qig q1t7 4 := by
  apply qxp _ _ _ _ q1h5 _ _ _ (qa6 (by decide) q1x6) q1lg _ q1qs q14g
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1t3 : Nat := 0xe380
abbrev q21d : Nat := q22w &&& q1t3
abbrev qjy : List Nat := qa3 q1t3 q231 [1, 7, 8, 9, 2]
def q1rv : (Nat × Nat × List Nat × Nat × Nat) := (1, q1t3, qjy, 4, q21d)
def q1yc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d245030b2861442432070813c038d 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1c8 : q22h 1 q1t3 qjy q21d 4 := by
  apply q7 q1yc q1fy
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1y0 : Nat := 0x1c0007
abbrev q1zi : Nat := q22w &&& q1y0
abbrev qj8 : List Nat := qa3 q1y0 q231 [0, 6, 7, 8, 3]
def q1vv : (Nat × Nat × List Nat × Nat × Nat) := (1, q1y0, qj8, 4, q1zi)
def q207 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d655140f38d30b2892075064d2144083040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1rk : q22h 1 q1y0 qj8 q1zi 4 := by
  apply q7 q207 q1fy
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1sj : Nat := 0x249009
abbrev q1x2 : Nat := q22w &&& q1sj
abbrev qk3 : List Nat := qa3 q1sj q231 [0, 2, 6, 9, 3]
def q1uw : (Nat × Nat × List Nat × Nat × Nat) := (1, q1sj, qk3, 4, q1x2)
def q1s2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d651345038d2ca2481c65453c3102481300 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1o4 : q22h 1 q1sj qk3 q1x2 4 := by
  apply q7 q1s2 q1fy
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1u1 : Nat := 0x249240
abbrev q1uy : Nat := q22w &&& q1u1
abbrev qkx : List Nat := qa3 q1u1 q231 [1, 2, 6, 9, 3]
def q1sm : (Nat × Nat × List Nat × Nat × Nat) := (1, q1u1, qkx, 4, q1uy)
def q1ru (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d651345038d2ca2071443034860813c0549 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1f0 : q22h 1 q1u1 qkx q1uy 4 := by
  apply q7 q1ru q1fy
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1vl : Nat := 0x2c000b
abbrev q1wy : Nat := q22w &&& q1vl
abbrev qic : List Nat := qa3 q1vl q231 [0, 6, 7, 9, 3]
def q1zj : (Nat × Nat × List Nat × Nat × Nat) := (1, q1vl, qic, 4, q1wy)
def q1si (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d651140f38d30b2892075464d21440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1gi : q22h 1 q1vl qic q1wy 4 := by
  apply q7 q1si q1fy
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1yn : Nat := 0x2cb000
abbrev q1rw : Nat := q22w &&& q1yn
abbrev qku : List Nat := qa3 q1yn q231 [2, 6, 7, 9, 3]
def q1v4 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1yn, qku, 4, q1rw)
def q1zo (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d651140e2ca2481c61445434d20813c034c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1gz : q22h 1 q1yn qku q1rw 4 := by
  apply q7 q1zo q1fy
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1sk : Nat := 0x3cf
abbrev q1ye : Nat := q22w &&& q1sk
abbrev qih : List Nat := qa3 q1sk q231 [0, 6, 7, 8, 9, 1]
def q215 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1sk, qih, 5, q1ye)
def q1zd : List (Nat × Nat × List Nat × Nat × Nat) := [q1uv]
def q1ij : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 3, 6, 7, 8, 2, 2, 2, 2, 2, 2, 2, 0, 1, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def q136 : (Nat × Nat) := (0x0, 0)
def qnk := qa7 qih []
def q1dl : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q205 : (Nat → Nat × Nat) := fun _ => (0,0)
def q1vk := qom q1sk 0 (qr3 qih 0x0 0x0 0) 4 q205
def qz2 := q1le q1sk qih 4 1 q205
def qra : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1fr := q1na qra
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1oz : qyg q1sk q1ye 36 q1fr := qaj (by decide +kernel)
def q1ec := qnl q1sk q1ye q1ij (qcf q1ye q1zd) 0 qz2 q1fr q1dl q136 q1vk
def q159 (token : Nat) : Bool :=
  let s := q16r qih 4 1 token
  !qdb qnk s.2.2.1 || q1eq q1sk q1ye q1ij (qcf q1ye q1zd) s ||
  q21q 0 qz2 q1fr q1dl 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhd : q15e 0 64 q159 = true := by decide +kernel
theorem q1cb : qjg q1sk q1ye q1ij (qcf q1ye q1zd) qnk (q21q 0 qz2 q1fr q1dl 0) qih 4 1 = true := qhd
theorem q16v : q15e 0 0 q1ec = true := rfl
theorem q1cp : q22p q1zd := qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1fy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1hn : q22h 1 q1sk qih q1ye 5 := by
  apply qxp _ _ _ _ q1oz _ _ _ (qa6 (by decide) q20j) q1cp _ q1cb q16v
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1zd, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1tr : Nat := 0x249249
abbrev q1tg : Nat := q22w &&& q1tr
abbrev qix : List Nat := qa3 q1tr q231 [0, 1, 2, 6, 9, 3]
def q1uf : (Nat × Nat × List Nat × Nat × Nat) := (1, q1tr, qix, 5, q1tg)
def q1x1 : List (Nat × Nat × List Nat × Nat × Nat) := [q1uw, q1sm]
def q1ha : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 3, 15, 18, 6, 6, 6, 6, 6, 6, 6, 6, 0, 12, 9, 21, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def q10p : (Nat × Nat) := (0x0, 0)
def qn1 := qa7 qix []
def q1fe : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1w5 : (Nat → Nat × Nat) := fun _ => (0,0)
def q1zh := qom q1tr 0 (qr3 qix 0x0 0x0 0) 4 q1w5
def q13o := q1le q1tr qix 4 1 q1w5
def qs4 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1ko := q1na qs4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1kg : qyg q1tr q1tg 36 q1ko := qaj (by decide +kernel)
def q1p8 := qnl q1tr q1tg q1ha (qcf q1tg q1x1) 0 q13o q1ko q1fe q10p q1zh
def q18o (token : Nat) : Bool :=
  let s := q16r qix 4 1 token
  !qdb qn1 s.2.2.1 || q1eq q1tr q1tg q1ha (qcf q1tg q1x1) s ||
  q21q 0 q13o q1ko q1fe 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qh9 : q15e 0 64 q18o = true := by decide +kernel
theorem q1m6 : qjg q1tr q1tg q1ha (qcf q1tg q1x1) qn1 (q21q 0 q13o q1ko q1fe 0) qix 4 1 = true := qh9
theorem q13d : q15e 0 0 q1p8 = true := rfl
theorem q1jg : q22p q1x1 := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1f0) q1o4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1e3 : q22h 1 q1tr qix q1tg 5 := by
  apply qxp _ _ _ _ q1kg _ _ _ (qa6 (by decide) q1xt) q1jg _ q1m6 q13d
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1x1, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1se : Nat := 0x3c000f
abbrev q1t4 : Nat := q22w &&& q1se
abbrev qkz : List Nat := qa3 q1se q231 [0, 6, 7, 8, 9, 3]
def q1yy : (Nat × Nat × List Nat × Nat × Nat) := (1, q1se, qkz, 5, q1t4)
def q20u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65514033ce4cd3012ca5092021c6485100 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1jl : q22h 1 q1se qkz q1t4 5 := by
  apply q7 q20u q1e3
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1wa : Nat := 0xaeb000
abbrev q1y2 : Nat := q22w &&& q1wa
abbrev qiq : List Nat := qa3 q1wa q231 [2, 6, 7, 9, 11, 3]
def q1sw : (Nat × Nat × List Nat × Nat × Nat) := (1, q1wa, qiq, 5, q1y2)
def q1xm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585945d03912ca4c920d1c654510f0c248100c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1mo : q22h 1 q1wa qiq q1y2 5 := by
  apply q7 q1xm q1e3
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q20q : Nat := 0x9249009
abbrev q1s9 : Nat := q22w &&& q20q
abbrev qjk : List Nat := qa3 q20q q231 [0, 2, 3, 6, 9, 4]
def q1st : (Nat × Nat × List Nat × Nat × Nat) := (1, q20q, qjk, 5, q1s9)
def q209 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6995d651345038d2ca2481c614455b3c3081498300 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1kl : q22h 1 q20q qjk q1s9 5 := by
  apply q7 q209 q1hn
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1wb : Nat := 0x9249240
abbrev q1uu : Nat := q22w &&& q1wb
abbrev ql0 : List Nat := qa3 q1wb q231 [1, 2, 3, 6, 9, 4]
def q1yh : (Nat × Nat × List Nat × Nat × Nat) := (1, q1wb, ql0, 5, q1uu)
def q1vd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6995d651345038d2ca2071440c23184860403db549 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1o5 : q22h 1 q1wb ql0 q1uu 5 := by
  apply q7 q1vd q1hn
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1xo : Nat := 0x30000c30c
abbrev q216 : Nat := q22w &&& q1xo
abbrev qkh : List Nat := qa3 q1xo q231 [0, 1, 2, 8, 9, 5]
def q20g : (Nat × Nat × List Nat × Nat × Nat) := (1, q1xo, qkh, 5, q216)
def q1ud (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e27de75c6da6585d65544d245034c2ca1c614424384f04020280e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b4 : q22h 1 q1xo qkh q216 5 := by
  apply q7 q1ud q1hn
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1tk : Nat := 0x30c00c300
abbrev q1yb : Nat := q22w &&& q1tk
abbrev qkp : List Nat := qa3 q1tk q231 [1, 2, 4, 8, 9, 5]
def q1vg : (Nat × Nat × List Nat × Nat × Nat) := (1, q1tk, qkp, 5, q1yb)
def q1yk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e27de75c6585d65544d245034c2ca1c61440c225b84f04021a80e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1db : q22h 1 q1tk qkp q1yb 5 := by
  apply q7 q1yk q1hn
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1za : Nat := 0xa00028a28
abbrev q1ww : Nat := q22w &&& q1za
abbrev qkn : List Nat := qa3 q1za q231 [0, 1, 2, 9, 11, 5]
def q1vb : (Nat × Nat × List Nat × Nat × Nat) := (1, q1za, qkn, 5, q1ww)
def q20w (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8a07de75c6da6585d65544d240e34c2881c610224f8430402d18c5 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1by : q22h 1 q1za qkn q1ww 5 := by
  apply q7 q20w q1hn
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1we : Nat := 0xd34d
abbrev q1u7 : Nat := q22w &&& q1we
abbrev qh8 : List Nat := qa3 q1we q231 [0, 1, 6, 8, 9, 2]
def q1vr : (Nat × Nat × List Nat × Nat × Nat) := (1, q1we, qh8, 6, q1u7)
def q20b : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1f8 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 8, 3, 15, 6, 6, 6, 6, 6, 6, 6, 0, 9, 12, 14, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def q11e : (Nat × Nat) := (0x703c180f0483c1c080482018060481800060480c0003070080002, 12)
def qmw := qa7 qh8 []
def q1nx : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0xe10000d100b2a100910009 0xaca0e0e541c28204060414443a807290db01aa02e305a306c20b800f 8 4 10 4 1 4
def q1wi : (Nat → Nat × Nat) := fun i => qxj 4 14 0x328a0d802e0071c2d0041418406c028205c00f0 i
def q1xh := qom q1we 12 (qr3 qh8 0xe00e0c1830701f000f 0xd422a89024552a8015 12) 5 q1wi
def q18y := q1le q1we qh8 5 1 q1wi
def qs7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d245018034c2ca2431cf14420204e 6 i.val)
def qam (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d245018034c2ca2431cf14420204e 6 i.val)
def qrw : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffff3eb6, 0), (0x8, 5), (0x40, 9), (0x1, 14)], [(0x100, 5), (0x8000, 9), (0x4000, 14)])], qs7, qam)]
def q1qj := q1na qrw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1c6 : qyg q1we q1u7 36 q1qj := qaj (by decide +kernel)
def q1rg := qnl q1we q1u7 q1f8 (qcf q1u7 q20b) 11 q18y q1qj q1nx q11e q1xh
def q13r (token : Nat) : Bool :=
  let s := q16r qh8 5 1 token
  !qdb qmw s.2.2.1 || q1eq q1we q1u7 q1f8 (qcf q1u7 q20b) s ||
  q21q 11 q18y q1qj q1nx 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql7 : q15e 0 64 q13r = true := by decide +kernel
theorem q1pw : qjg q1we q1u7 q1f8 (qcf q1u7 q20b) qmw (q21q 11 q18y q1qj q1nx 0) qh8 5 1 = true := ql7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q114 : q15e 0 11 q1rg = true := by decide +kernel
theorem q12p : q15e 0 11 q1rg = true := q114
theorem q1c4 : q22p q20b := show q22p [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1bo : q22h 1 q1we qh8 q1u7 6 := by
  apply qxp _ _ _ _ q1c6 _ _ _ (qa6 (by decide) q1so) q1c4 _ q1pw q12p
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q201 : Nat := 0xe38e
abbrev q1yp : Nat := q22w &&& q201
abbrev qgo : List Nat := qa3 q201 q231 [0, 1, 7, 8, 9, 2]
def q1yr : (Nat × Nat × List Nat × Nat × Nat) := (1, q201, qgo, 6, q1yp)
def q1vu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d24503ce30d2ca2481871440c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1g0 : q22h 1 q201 qgo q1yp 6 := by
  apply q7 q1vu q1bo
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1vt : Nat := 0x1c71c
abbrev q20x : Nat := q22w &&& q1vt
abbrev qim : List Nat := qa3 q1vt q231 [0, 1, 8, 9, 10, 2]
def q1s1 : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1i4 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 8, 3, 15, 2, 2, 2, 2, 2, 2, 2, 2, 9, 4, 10, 14, 16, 9, 9, 9, 9, 9, 9, 9], rfl⟩
def qzm : (Nat × Nat) := (0x803c1c0f0483c14080480c1c02, 6)
def qms := qa7 qim []
def q1cd : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x1 0x2e 2 1 6 1 1 1
def q1uq : (Nat → Nat × Nat) := fun i => qxj 1 7 0x5c i
def q1zs := qom q1vt 6 (qr3 qim 0xe00e85103 0xc64291380 6) 4 q1uq
def q130 := q1le q1vt qim 4 1 q1uq
def qqp : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1in := q1na qqp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1pn : qyg q1vt q20x 36 q1in := qaj (by decide +kernel)
def q1ow := qnl q1vt q20x q1i4 (qcf q20x q1s1) 1 q130 q1in q1cd qzm q1zs
def q17t (token : Nat) : Bool :=
  let s := q16r qim 4 1 token
  !qdb qms s.2.2.1 || q1eq q1vt q20x q1i4 (qcf q20x q1s1) s ||
  q21q 1 q130 q1in q1cd 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qk7 : q15e 0 64 q17t = true := by decide +kernel
theorem q1rq : qjg q1vt q20x q1i4 (qcf q20x q1s1) qms (q21q 1 q130 q1in q1cd 0) qim 4 1 = true := qk7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18d : q15e 0 1 q1ow = true := by decide +kernel
theorem q12h : q15e 0 1 q1ow = true := q18d
theorem q1og : q22p q1s1 := show q22p [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1jn : q22h 1 q1vt qim q20x 5 := by
  apply qxp _ _ _ _ q1pn _ _ _ (qa6 (by decide) q1um) q1og _ q1rq q12h
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q21h : Nat := 0x2aaaa
abbrev q1zr : Nat := q22w &&& q21h
abbrev qi2 : List Nat := qa3 q21h q231 [0, 1, 7, 9, 11, 2]
def q1z8 : (Nat × Nat × List Nat × Nat × Nat) := (1, q21h, qi2, 6, q1zr)
def q1v0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d240e1cd30128824f1831022d1005 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1pp : q22h 1 q21h qi2 q1zr 6 := by
  apply q7 q1v0 q1bo
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q20i : Nat := 0x1c01c7
abbrev q1tp : Nat := q22w &&& q20i
abbrev qji : List Nat := qa3 q20i q231 [0, 1, 6, 7, 8, 3]
def q1zu : (Nat × Nat × List Nat × Nat × Nat) := (1, q20i, qji, 5, q1tp)
def q1ur : List (Nat × Nat × List Nat × Nat × Nat) := [q1vv]
def q1mj : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 2, 8, 18, 19, 6, 6, 6, 6, 6, 6, 0, 1, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def q15m : (Nat × Nat) := (0xa04c02130a02002070a0080002, 6)
def qly := qa7 qji []
def q1ef : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x19 0x719031 3 1 10 1 1 1
def q1xy : (Nat → Nat × Nat) := fun i => qxj 2 12 0xc650c4 i
def q21i := qom q20i 6 (qr3 qji 0xc0bd00303 0xaaa501015 6) 4 q1xy
def q138 := q1le q20i qji 4 1 q1xy
def qrr : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1kx := q1na qrr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1d8 : qyg q20i q1tp 36 q1kx := qaj (by decide +kernel)
def q1iz := qnl q20i q1tp q1mj (qcf q1tp q1ur) 2 q138 q1kx q1ef q15m q21i
def q18j (token : Nat) : Bool :=
  let s := q16r qji 4 1 token
  !qdb qly s.2.2.1 || q1eq q20i q1tp q1mj (qcf q1tp q1ur) s ||
  q21q 2 q138 q1kx q1ef 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qlc : q15e 0 64 q18j = true := by decide +kernel
theorem q1qp : qjg q20i q1tp q1mj (qcf q1tp q1ur) qly (q21q 2 q138 q1kx q1ef 0) qji 4 1 = true := qlc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q165 : q15e 0 2 q1iz = true := by decide +kernel
theorem qz7 : q15e 0 2 q1iz = true := q165
theorem q1fn : q22p q1ur := qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1rk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1qc : q22h 1 q20i qji q1tp 5 := by
  apply qxp _ _ _ _ q1d8 _ _ _ (qa6 (by decide) q1xa) q1fn _ q1qp qz7
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1ur, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1us : Nat := 0x34034d
abbrev q1y1 : Nat := q22w &&& q1us
abbrev qiw : List Nat := qa3 q1us q231 [0, 1, 6, 8, 9, 3]
def q1xs : (Nat × Nat × List Nat × Nat × Nat) := (1, q1us, qiw, 6, q1y1)
def q1uj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d64d140f38d4943152ca0021c3144188049 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1cr : q22h 1 q1us qiw q1y1 6 := by
  apply q7 q1uj q1bo
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1wu : Nat := 0x34d00d
abbrev q1x3 : Nat := q22w &&& q1wu
abbrev qlb : List Nat := qa3 q1wu q231 [0, 2, 6, 8, 9, 3]
def q20t : (Nat × Nat × List Nat × Nat × Nat) := (1, q1wu, qlb, 6, q1x3)
def q1su : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1pm : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 3, 15, 18, 2, 2, 2, 2, 2, 2, 2, 2, 0, 12, 14, 20, 21, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def q181 : (Nat × Nat) := (0xa84828120604800120a83c1c0f0603c2a030000c2802070080002, 12)
def qpt := qa7 qlb []
def q1o6 : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0xe100c2b100a10091000009 0x501cc01c401038182e281b1c803a8839a0364835302e202d101b0817000f 8 4 11 4 1 4
def q1u4 : (Nat → Nat × Nat) := fun i => qxj 4 15 0x7281a80108030e0b8314282d0638606c00b800f0 i
def q1xf := qom q1wu 12 (qr3 qlb 0xf000f8007f000e001f 0xc94890446329262109 12) 5 q1u4
def q13a := q1le q1wu qlb 5 1 q1u4
def qqm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d600c4d245008e3542ca2481c61440cf055 6 i.val)
def qbt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d600c4d245008e3542ca2481c61440cf055 6 i.val)
def qqi : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffcf6ffa, 0), (0x1000, 8), (0x4, 13), (0x1, 21)], [(0x100000, 8), (0x8000, 13), (0x200000, 21)])], qqm, qbt)]
def q1qa := q1na qqi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ge : qyg q1wu q1x3 36 q1qa := qaj (by decide +kernel)
def q1lk := qnl q1wu q1x3 q1pm (qcf q1x3 q1su) 11 q13a q1qa q1o6 q181 q1xf
def q16u (token : Nat) : Bool :=
  let s := q16r qlb 5 1 token
  !qdb qpt s.2.2.1 || q1eq q1wu q1x3 q1pm (qcf q1x3 q1su) s ||
  q21q 11 q13a q1qa q1o6 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qh5 : q15e 0 64 q16u = true := by decide +kernel
theorem q1gk : qjg q1wu q1x3 q1pm (qcf q1x3 q1su) qpt (q21q 11 q13a q1qa q1o6 0) qlb 5 1 = true := qh5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1a9 : q15e 0 11 q1lk = true := by decide +kernel
theorem q12j : q15e 0 11 q1lk = true := q1a9
theorem q1ov : q22p q1su := show q22p [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ev : q22h 1 q1wu qlb q1x3 6 := by
  apply qxp _ _ _ _ q1ge _ _ _ (qa6 (by decide) q1wv) q1ov _ q1gk q12j
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1xc : Nat := 0x34d340
abbrev q1zb : Nat := q22w &&& q1xc
abbrev qgs : List Nat := qa3 q1xc q231 [1, 2, 6, 8, 9, 3]
def q1sf : (Nat × Nat × List Nat × Nat × Nat) := (1, q1xc, qgs, 6, q1zb)
def q1t5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d630e4cf4504943552ca1c5103081188009 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1g2 : q22h 1 q1xc qgs q1zb 6 := by
  apply q7 q1t5 q1ev
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q20d : Nat := 0x38038e
abbrev q1tc : Nat := q22w &&& q20d
abbrev qle : List Nat := qa3 q20d q231 [0, 1, 7, 8, 9, 3]
def q1x5 : (Nat × Nat × List Nat × Nat × Nat) := (1, q20d, qle, 6, q1tc)
def q1uo (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d649140f38d4d43152ca0421831441c8009 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1n7 : q22h 1 q20d qle q1tc 6 := by
  apply q7 q1uo q1bo
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q20r : Nat := 0x38e00e
abbrev q1xu : Nat := q22w &&& q20r
abbrev qgq : List Nat := qa3 q20r q231 [0, 2, 7, 8, 9, 3]
def q1w7 : (Nat × Nat × List Nat × Nat × Nat) := (1, q20r, qgq, 6, q1xu)
def q1t6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544934503ce30d2ca2481c61440c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1jt : q22h 1 q20r qgq q1xu 6 := by
  apply q7 q1t6 q1ev
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1zx : Nat := 0xa40a69
abbrev q1w9 : Nat := q22w &&& q1zx
abbrev ql6 : List Nat := qa3 q1zx q231 [0, 1, 6, 9, 11, 3]
def q1yl : (Nat × Nat × List Nat × Nat × Nat) := (1, q1zx, ql6, 6, q1w9)
def q1w3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585942554c34502d73c538d30a207102192040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b7 : q22h 1 q1zx ql6 q1w9 6 := by
  apply q7 q1w3 q1ev
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1wq : Nat := 0xa69029
abbrev q1ti : Nat := q22w &&& q1wq
abbrev qjq : List Nat := qa3 q1wq q231 [0, 2, 6, 9, 11, 3]
def q1uh : (Nat × Nat × List Nat × Nat × Nat) := (1, q1wq, qjq, 6, q1ti)
def q1v6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585945574d240e0c53402ca2481c61023d104c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ox : q22h 1 q1wq qjq q1ti 6 := by
  apply q7 q1v6 q1ev
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1u8 : Nat := 0xa80aaa
abbrev q1t9 : Nat := q22w &&& q1u8
abbrev qhh : List Nat := qa3 q1u8 q231 [0, 1, 7, 9, 11, 3]
def q1y4 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1u8, qhh, 6, q1t9)
def q1uk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585942554834502d73c538d30a2061021d3001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1q2 : q22h 1 q1u8 qhh q1t9 6 := by
  apply q7 q1uk q1ev
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1v1 : Nat := 0x71c0007
abbrev q1yg : Nat := q22w &&& q1v1
abbrev qgr : List Nat := qa3 q1v1 q231 [0, 3, 6, 7, 8, 4]
def q1tb : (Nat × Nat × List Nat × Nat × Nat) := (1, q1v1, qgr, 5, q1yg)
def q1z9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6d75954503d44d238d30b28920719a6581440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1bv : q22h 1 q1v1 qgr q1yg 5 := by
  apply q7 q1z9 q1qc
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q20h : Nat := 0xb0002cb
abbrev q202 : Nat := q22w &&& q20h
abbrev qj6 : List Nat := qa3 q20h q231 [0, 1, 6, 7, 9, 4]
def q1s3 : (Nat × Nat × List Nat × Nat × Nat) := (1, q20h, qj6, 5, q202)
def q1wo (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6975955134891c64503ce34c2ca21b658144083040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b3 : q22h 1 q20h qj6 q202 5 := by
  apply q7 q1wo q1qc
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1wn : Nat := 0xb00b2c0
abbrev q1xl : Nat := q22w &&& q1wn
abbrev qjr : List Nat := qa3 q1wn q231 [1, 2, 6, 7, 9, 4]
def q1wl : (Nat × Nat × List Nat × Nat × Nat) := (1, q1wn, qjr, 5, q1xl)
def q1t0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6975955134891c645038b2881440db65808100f34c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1k5 : q22h 1 q1wn qjr q1xl 5 := by
  apply q7 q1t0 q1qc
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1xe : Nat := 0xd00d340
abbrev q1t1 : Nat := q22w &&& q1xe
abbrev qh6 : List Nat := qa3 q1xe q231 [1, 2, 6, 8, 9, 4]
def q1sx : (Nat × Nat × List Nat × Nat × Nat) := (1, q1xe, qh6, 5, q1t1)
def q1zg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c65759551348920645034b2871440db69808100f38c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ps : q22h 1 q1xe qh6 q1t1 5 := by
  apply q7 q1zg q1qc
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1ua : Nat := 0x15540015
abbrev q1y7 : Nat := q22w &&& q1ua
abbrev qk2 : List Nat := qa3 q1ua q231 [0, 3, 6, 8, 10, 4]
def q211 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ua, qk2, 5, q1y7)
def q20o (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75b6575534503ce34c2d64942892040021c615c61a0c1 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1pv : q22h 1 q1ua qk2 q1y7 5 := by
  apply q7 q20o q1jn
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1ub : Nat := 0x19000659
abbrev q1yv : Nat := q22w &&& q1ub
abbrev qjo : List Nat := qa3 q1ub q231 [0, 1, 6, 9, 10, 4]
def q1ry : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ub, qjo, 5, q1yv)
def q20c (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75a65759551349140f38a18934c2c400320715c61b081 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1il : q22h 1 q1ub qjo q1yv 5 := by
  apply q7 q20c q1jn
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1ym : Nat := 0x19659000
abbrev q1sq : Nat := q22w &&& q1ym
abbrev qjd : List Nat := qa3 q1ym q231 [2, 3, 6, 9, 10, 4]
def q1vz : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ym, qjd, 5, q1sq)
def q21c (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75a65751344e34b2892164951c615030f10309c61b040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1m3 : q22h 1 q1ym qjd q1sq 5 := by
  apply q7 q21c q1jn
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1s8 : Nat := 0x1c01c700
abbrev q1zt : Nat := q22w &&& q1s8
abbrev qkg : List Nat := qa3 q1s8 q231 [1, 2, 8, 9, 10, 4]
def q1vy : (Nat × Nat × List Nat × Nat × Nat) := (1, q1s8, qkg, 5, q1zt)
def q1sy (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75961759551349134c2d03ce1c614a24810309c6da040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1fh : q22h 1 q1s8 qkg q1zt 5 := by
  apply q7 q1sy q1jn
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1sr : Nat := 0x34034000d
abbrev q1vq : Nat := q22w &&& q1sr
abbrev qir : List Nat := qa3 q1sr q231 [0, 3, 6, 8, 9, 5]
def q1zq : (Nat × Nat × List Nat × Nat × Nat) := (1, q1sr, qir, 6, q1vq)
def q1yj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e27dd71b6996175934505543d238d86031e2ca2481c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1jj : q22h 1 q1sr qir q1vq 6 := by
  apply q7 q1yj q1ev
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1sv : Nat := 0xa40a69000
abbrev q1vh : Nat := q22w &&& q1sv
abbrev qis : List Nat := qa3 q1sv q231 [2, 3, 6, 9, 11, 5]
def q1w2 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1sv, qis, 6, q1vh)
def q1wg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8a07dd71b69961651340e5573522ca86325e2071851030813d100c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1f1 : q22h 1 q1sv qis q1vh 6 := by
  apply q7 q1wg q1ev
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q21j : Nat := 0x9249249
abbrev q1xk : Nat := q22w &&& q21j
abbrev qkr : List Nat := qa3 q21j q231 [0, 1, 2, 3, 6, 9, 4]
def q1xz : (Nat × Nat × List Nat × Nat × Nat) := (1, q21j, qkr, 6, q1xk)
def q1t8 : List (Nat × Nat × List Nat × Nat × Nat) := [q1st, q1yh]
def q1fg : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 3, 15, 24, 27, 6, 6, 6, 6, 6, 6, 0, 12, 9, 21, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def q15x : (Nat × Nat) := (0x0, 0)
def qlh := qa7 qkr []
def q1fa : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1ta : (Nat → Nat × Nat) := fun _ => (0,0)
def q1v3 := qom q21j 0 (qr3 qkr 0x0 0x0 0) 5 q1ta
def q12v := q1le q21j qkr 5 1 q1ta
def qsh : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1be := q1na qsh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1lt : qyg q21j q1xk 36 q1be := qaj (by decide +kernel)
def q1op := qnl q21j q1xk q1fg (qcf q1xk q1t8) 0 q12v q1be q1fa q15x q1v3
def q184 (token : Nat) : Bool :=
  let s := q16r qkr 5 1 token
  !qdb qlh s.2.2.1 || q1eq q21j q1xk q1fg (qcf q1xk q1t8) s ||
  q21q 0 q12v q1be q1fa 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkw : q15e 0 64 q184 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcl : q15e 64 64 q184 = true := by decide +kernel
theorem qa4 : q15e 0 128 q184 = true := (@qa9 0 64 64 q184 qkw qcl)
theorem q1cy : qjg q21j q1xk q1fg (qcf q1xk q1t8) qlh (q21q 0 q12v q1be q1fa 0) qkr 5 1 = true := qa4
theorem q11o : q15e 0 0 q1op = true := rfl
theorem q1ip : q22p q1t8 := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1o5) q1kl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1px : q22h 1 q21j qkr q1xk 6 := by
  apply qxp _ _ _ _ q1lt _ _ _ (qa6 (by decide) q1pg) q1ip _ q1cy q11o
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1t8, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1vs : Nat := 0x249240249
abbrev q1tf : Nat := q22w &&& q1vs
abbrev qjv : List Nat := qa3 q1vs q231 [0, 1, 3, 4, 6, 9, 5]
def q20a : (Nat × Nat × List Nat × Nat × Nat) := (1, q1vs, qjv, 6, q1tf)
def q1u3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e281f75c6996d75985135514123ce84d31e2ca2481c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1kk : q22h 1 q1vs qjv q1tf 6 := by
  apply q7 q1u3 q1px
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1wd : Nat := 0x249249240
abbrev q1xr : Nat := q22w &&& q1wd
abbrev qhf : List Nat := qa3 q1wd q231 [1, 2, 3, 4, 6, 9, 5]
def q1zc : (Nat × Nat × List Nat × Nat × Nat) := (1, q1wd, qhf, 6, q1xr)
def q1xv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e281f75c6996d759851355141238d84b29e2072451060c23c100c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ih : q22h 1 q1wd qhf q1xr 6 := by
  apply q7 q1xv q1px
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q214 : Nat := 0x35d75
abbrev q1uc : Nat := q22w &&& q214
abbrev qgx : List Nat := qa3 q214 q231 [0, 1, 6, 8, 10, 11, 2]
def q1vc : (Nat × Nat × List Nat × Nat × Nat) := (1, q214, qgx, 6, q1uc)
def q1tx : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1hx : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 8, 11, 17, 6, 6, 6, 6, 6, 6, 6, 0, 4, 10, 5, 12, 14, 16, 0, 0, 0, 0, 0], rfl⟩
def q119 : (Nat × Nat) := (0x80441c11060440a110282c1c08080180006020080002, 10)
def qm4 := qa7 qgx []
def q1pi : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x2802 0xd8d101c21e406d 5 2 11 2 1 2
def q20e : (Nat → Nat × Nat) := fun i => qxj 2 9 0x1cbc9b4 i
def q20p := qom q214 10 (qr3 qgx 0x3c0f800004c0c0f003 0x3981820a4408500067 10) 5 q20e
def q118 := q1le q214 qgx 5 1 q20e
def qr2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d20843c534020a24b1c63900d104c 6 i.val)
def qb7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d20843c534020a24b1c63900d104c 6 i.val)
def qrn : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffca6ca, 0), (0x100, 3), (0x20, 9), (0x11, 12), (0x4, 15)], [(0x800, 3), (0x4000, 9), (0x11000, 12), (0x20000, 15)])], qr2, qb7)]
def q1q0 := q1na qrn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1f5 : qyg q214 q1uc 36 q1q0 := qaj (by decide +kernel)
def q1br := qnl q214 q1uc q1hx (qcf q1uc q1tx) 3 q118 q1q0 q1pi q119 q20p
def q13p (token : Nat) : Bool :=
  let s := q16r qgx 5 1 token
  !qdb qm4 s.2.2.1 || q1eq q214 q1uc q1hx (qcf q1uc q1tx) s ||
  q21q 3 q118 q1q0 q1pi 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qi4 : q15e 0 64 q13p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qda : q15e 64 64 q13p = true := by decide +kernel
theorem qc0 : q15e 0 128 q13p = true := (@qa9 0 64 64 q13p qi4 qda)
theorem q1is : qjg q214 q1uc q1hx (qcf q1uc q1tx) qm4 (q21q 3 q118 q1q0 q1pi 0) qgx 5 1 = true := qc0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1az : q15e 0 3 q1br = true := by decide +kernel
theorem q13l : q15e 0 3 q1br = true := q1az
theorem q1qw : q22p q1tx := show q22p [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ed : q22h 1 q214 qgx q1uc 6 := by
  apply qxp _ _ _ _ q1f5 _ _ _ (qa6 (by decide) q1ky) q1qw _ q1is q13l
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1wt : Nat := 0x3cf3c
abbrev q1ws : Nat := q22w &&& q1wt
abbrev qio : List Nat := qa3 q1wt q231 [0, 1, 8, 9, 10, 11, 2]
def q1y8 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1wt, qio, 7, q1ws)
def q1s5 : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1lb : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 8, 3, 11, 15, 17, 2, 2, 2, 2, 2, 2, 9, 4, 10, 5, 14, 16, 9, 9, 9, 9, 9, 9], rfl⟩
def qzc : (Nat × Nat) := (0x2011070440a110803c1c0f0483c140b0482c0a0b070201408048200a030200c1c02028080802, 17)
def qq6 := qa7 qio []
def q1rp : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x202e200001a20d 0x14285334101c0434a07a607980762c75186f886e286d8c5e205d0c3b4037082f001f 9 4 10 3 3 4
def q1sa : (Nat → Nat × Nat) := fun i => qxj 3 10 0x378514e476178684f8 i
def q1vm := qom q1wt 17 (qr3 qio 0x7e0038e0000001c0c0039c0fc0001f 0x6c210822524490510242101cc0411b 17) 6 q1sa
def q11a := q1le q1wt qio 6 1 q1sa
def qse (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d22ca20934c45038f1c6144083040 6 i.val)
def qbe (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d22ca20934c45038f1c6144083040 6 i.val)
def qrl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d23d044e34c0c41421c624a2c8040 6 i.val)
def qc3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d23d044e34c0c41421c624a2c8040 6 i.val)
def qsd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d220a2c934c0841431c639044f040 6 i.val)
def qcg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d20c408534c3d03911c624a20b040 6 i.val)
def qqh (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d20c408534c3d03911c624a20b040 6 i.val)
def qbm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d220a2c934c0841431c639044f040 6 i.val)
def qqs (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d20840c534c20a24b1c63903d1040 6 i.val)
def qas (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d20840c534c20a24b1c63903d1040 6 i.val)
def qrs : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffc30f3, 0), (0x4, 1), (0x200, 5), (0xc00, 6), (0x100, 7)], [(0x8, 1), (0x4000, 5), (0x30000, 6), (0x8000, 7)])], qse, qbe), ([([(0xffffd70c3, 0), (0x8000, 2), (0x20, 4), (0x14, 6), (0x8, 8)], [(0x20000, 2), (0x200, 4), (0x500, 6), (0x800, 8)])], qrl, qc3), ([([(0xffffc30c3, 0), (0x820, 4), (0x208, 5), (0x410, 6), (0x104, 9)], [(0x4000, 9), (0x10000, 12), (0x8000, 13), (0x20000, 14)])], qsd, qcg), ([([(0xffffc30c3, 0), (0x20, 9), (0x10, 12), (0x4, 13), (0x8, 14)], [(0x8200, 4), (0x4100, 5), (0x10400, 6), (0x20800, 9)])], qqh, qbm), ([([(0xffffc36c3, 0), (0x100, 3), (0x20, 9), (0x18, 12), (0x4, 15)], [(0x800, 3), (0x4000, 9), (0x18000, 12), (0x20000, 15)])], qqs, qas)]
def q1ln := q1na qrs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1np : qyg q1wt q1ws 36 q1ln := qaj (by decide +kernel)
def q1dg := qnl q1wt q1ws q1lb (qcf q1ws q1s5) 7 q11a q1ln q1rp qzc q1vm
def q19j (token : Nat) : Bool :=
  let s := q16r qio 6 1 token
  !qdb qq6 s.2.2.1 || q1eq q1wt q1ws q1lb (qcf q1ws q1s5) s ||
  q21q 7 q11a q1ln q1rp 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qki : q15e 0 64 q19j = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qe8 : q15e 64 64 q19j = true := by decide +kernel
theorem qb1 : q15e 0 128 q19j = true := (@qa9 0 64 64 q19j qki qe8)
theorem q1d6 : qjg q1wt q1ws q1lb (qcf q1ws q1s5) qq6 (q21q 7 q11a q1ln q1rp 0) qio 6 1 = true := qb1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz1 : q15e 0 7 q1dg = true := by decide +kernel
theorem q1aw : q15e 0 7 q1dg = true := qz1
theorem q1l7 : q22p q1s5 := show q22p [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ly : q22h 1 q1wt qio q1ws 7 := by
  apply qxp _ _ _ _ q1np _ _ _ (qa6 (by decide) q1q6) q1l7 _ q1d6 q1aw
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1z5 : Nat := 0x34d34d
abbrev q1vf : Nat := q22w &&& q1z5
abbrev qif : List Nat := qa3 q1z5 q231 [0, 1, 2, 6, 8, 9, 3]
def q1ue : (Nat × Nat × List Nat × Nat × Nat) := (1, q1z5, qif, 8, q1vf)
def q1vi : List (Nat × Nat × List Nat × Nat × Nat) := [q1vr, q1xs, q20t, q1sf, q1uf]
def q1fw : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 8, 3, 15, 18, 6, 6, 6, 6, 6, 6, 0, 12, 14, 9, 20, 21, 0, 0, 0, 0, 0, 0], rfl⟩
def q14p : (Nat × Nat) := (0x2a120a0481812000482a0f0703c180f0483c000f0a0201c08060201208060181206000182a030a00c12030000c2802070080002, 23)
def qpu := qa7 qif []
def q1lm : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x8810008618030007e10007c17440000007020000006c26a10006816426210000000000006015655410005210004c30004a1000481423000000000000000385361341000321000301284014 0x2f01c5e668c710183202e02859268a80735e202b628d2650a40d13c9aa6934498808c0d1018e2032842c527cc78c814193293ac6a718a8db149a02a3005054cd0a99416634286804cca079950f31c22c54418a0719b0c9361726a28cd849950832808c5008ca02314026340d26c164d41b1b0132a640ffb41f9683ed207bc40ef5c1daf03ac0073500df941b92836c706b440be78178b82ecd05b2407e340dc38178001f 12 5 12 6 1 5
def q1xp : (Nat → Nat × Nat) := fun i => qxj 6 18 0x1fc0c40b9902e334bc0a2e07d024d2c628a4072a034a41bc09359a4d2606d0310230348c17c06297cca2031e7c1780635618a98629600a98329640a1805d018d1332854d0133284c0fc062a398a0e31c3ccd8e037024d8893520cd8832a20ca0802f024d81935058a04636058d0232a0407c0 i
def q1sp := qom q1z5 23 (qr3 qif 0x1e000003e03c003c07f007001f000001fc000007f 0x1908192242a82230263295124c680804288084089 23) 7 q1xp
def q15u := q1le q1z5 qif 7 1 q1xp
def qr4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d630e4cf4504943552ca0021c3144188049 6 i.val)
def qao (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d630e4cf4504943552ca0021c3144188049 6 i.val)
def qsg : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffcb2cb2, 0), (0x8008, 3), (0x4004, 6), (0x1001, 9)], [(0x40040, 3), (0x100100, 6), (0x200200, 9)])], qr4, qao)]
def q1ca := q1na qsg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1lr : qyg q1z5 q1vf 36 q1ca := qaj (by decide +kernel)
def q1nw := qnl q1z5 q1vf q1fw (qcf q1vf q1vi) 51 q15u q1ca q1lm q14p q1sp
def q10z (token : Nat) : Bool :=
  let s := q16r qif 7 1 token
  !qdb qpu s.2.2.1 || q1eq q1z5 q1vf q1fw (qcf q1vf q1vi) s ||
  q21q 51 q15u q1ca q1lm 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qid : q15e 0 64 q10z = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qf7 : q15e 64 64 q10z = true := by decide +kernel
theorem qc9 : q15e 0 128 q10z = true := (@qa9 0 64 64 q10z qid qf7)
theorem q1hs : qjg q1z5 q1vf q1fw (qcf q1vf q1vi) qpu (q21q 51 q15u q1ca q1lm 0) qif 7 1 = true := qc9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10q : q15e 0 16 q1nw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quw : q15e 16 16 q1nw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv7 : q15e 32 16 q1nw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx8 : q15e 48 3 q1nw = true := by decide +kernel
theorem qrd : q15e 0 51 q1nw = true := (@qa9 0 32 19 q1nw (@qa9 0 16 16 q1nw q10q quw) (@qa9 32 16 3 q1nw qv7 qx8))
theorem q18x : q15e 0 51 q1nw = true := qrd
theorem q1qg : q22p q1vi := qof (qof (qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1e3) q1g2) q1ev) q1cr) q1bo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1gl : q22h 1 q1z5 qif q1vf 8 := by
  apply qxp _ _ _ _ q1lr _ _ _ (qa6 (by decide) q1kp) q1qg _ q1hs q18x
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1vi, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1lq : Nat := 0x3c03cf
abbrev q1d0 : Nat := q22w &&& q1lq
abbrev qem : List Nat := qa3 q1lq q231 [0, 1, 6, 7, 8, 9, 3]
def q1l3 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1lq, qem, 7, q1d0)
def q1oo : List (Nat × Nat × List Nat × Nat × Nat) := [q1xs, q1x5, q215, q1zu, q1zj]
def q18p : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 2, 8, 3, 18, 19, 6, 6, 6, 6, 6, 0, 1, 9, 20, 21, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def que : (Nat × Nat) := (0x2a130a04c2808048200207048182a030480c02030a0080202, 11)
def qhr := qa7 qem []
def q10n : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0xa40840004 0x5c70c1041cc87211c4033 6 3 10 3 1 3
def q1km : (Nat → Nat × Nat) := fun i => qxj 3 13 0x31ca3980418e40710198 i
def q1eo := qom q1lq 11 (qr3 qem 0x18000e183c80080f001f 0x1c4a5c30208a00054045 11) 6 q1km
def qt0 := q1le q1lq qem 6 1 q1km
def qp3 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q12f := q1na qp3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19w : qyg q1lq q1d0 36 q12f := qaj (by decide +kernel)
def q12x := qnl q1lq q1d0 q18p (qcf q1d0 q1oo) 6 qt0 q12f q10n que q1eo
def qt7 (token : Nat) : Bool :=
  let s := q16r qem 6 1 token
  !qdb qhr s.2.2.1 || q1eq q1lq q1d0 q18p (qcf q1d0 q1oo) s ||
  q21q 6 qt0 q12f q10n 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qg9 : q15e 0 64 qt7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa8 : q15e 64 64 qt7 = true := by decide +kernel
theorem q34 : q15e 0 128 qt7 = true := (@qa9 0 64 64 qt7 qg9 qa8)
theorem q18t : qjg q1lq q1d0 q18p (qcf q1d0 q1oo) qhr (q21q 6 qt0 q12f q10n 0) qem 6 1 = true := q34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qur : q15e 0 6 q12x = true := by decide +kernel
theorem qwj : q15e 0 6 q12x = true := qur
theorem q11u : q22p q1oo := qof (qof (qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1gi) q1qc) q1hn) q1n7) q1cr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19i : q22h 1 q1lq qem q1d0 7 := by
  apply qxp _ _ _ _ q19w _ _ _ (qa6 (by decide) q1ez) q11u _ q18t qwj
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1oo, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1b5 : Nat := 0x3cf00f
abbrev q1mn : Nat := q22w &&& q1b5
abbrev qfd : List Nat := qa3 q1b5 q231 [0, 2, 6, 7, 8, 9, 3]
def q1l0 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1b5, qfd, 7, q1mn)
def q1bt : List (Nat × Nat × List Nat × Nat × Nat) := [q20t, q1w7, q1vv, q1zj, q1v4]
def q1ag : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 3, 15, 18, 19, 2, 2, 2, 2, 2, 2, 2, 0, 12, 1, 13, 14, 20, 21, 0, 0, 0, 0, 0], rfl⟩
def quf : (Nat × Nat) := (0x2a130a04c1a130a83c1c0f0683c2a030080c2802070080202, 11)
def qie := qa7 qfd []
def q17s : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x4901040395401084 0x118e101020205c7860f071c38e661c84388033 7 3 10 4 1 3
def q1h8 : (Nat → Nat × Nat) := fun i => qxj 4 14 0x31c81cc0720c78c104078c710c704330 i
def q1hb := qom q1b5 11 (qr3 qfd 0x1c007c007e000007001f 0x1a5248246252000b1009 11) 6 q1h8
def qw9 := q1le q1b5 qfd 6 1 q1h8
def qln : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q182 := q1na qln
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10l : qyg q1b5 q1mn 36 q182 := qaj (by decide +kernel)
def q17e := qnl q1b5 q1mn q1ag (qcf q1mn q1bt) 9 qw9 q182 q17s quf q1hb
def qvt (token : Nat) : Bool :=
  let s := q16r qfd 6 1 token
  !qdb qie s.2.2.1 || q1eq q1b5 q1mn q1ag (qcf q1mn q1bt) s ||
  q21q 9 qw9 q182 q17s 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qdd : q15e 0 64 qvt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbk : q15e 64 64 qvt = true := by decide +kernel
theorem q3k : q15e 0 128 qvt = true := (@qa9 0 64 64 qvt qdd qbk)
theorem q15r : qjg q1b5 q1mn q1ag (qcf q1mn q1bt) qie (q21q 9 qw9 q182 q17s 0) qfd 6 1 = true := q3k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsz : q15e 0 9 q17e = true := by decide +kernel
theorem qwf : q15e 0 9 q17e = true := qsz
theorem q12c : q22p q1bt := qof (qof (qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1gz) q1gi) q1rk) q1jt) q1ev
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q194 : q22h 1 q1b5 qfd q1mn 7 := by
  apply qxp _ _ _ _ q10l _ _ _ (qa6 (by decide) q1jv) q12c _ q15r qwf
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1bt, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1hk : Nat := 0xa69a69
abbrev q1dy : Nat := q22w &&& q1hk
abbrev qdc : List Nat := qa3 q1hk q231 [0, 1, 2, 6, 9, 11, 3]
def q1cc : (Nat × Nat × List Nat × Nat × Nat) := (1, q1hk, qdc, 8, q1dy)
def q1ep (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585945574d240e0c534028824b1c61023d104c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15n : q22h 1 q1hk qdc q1dy 8 := by
  apply q7 q1ep q1gl
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1pr : Nat := 0xaaaaaa
abbrev q1e5 : Nat := q22w &&& q1pr
abbrev qf8 : List Nat := qa3 q1pr q231 [0, 1, 2, 7, 9, 11, 3]
def q1jz : (Nat × Nat × List Nat × Nat × Nat) := (1, q1pr, qf8, 8, q1e5)
def q1du (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da65859455749340e0c530128824b1871023d100d 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13i : q22h 1 q1pr qf8 q1e5 8 := by
  apply q7 q1du q1gl
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1mv : Nat := 0xaeb02b
abbrev q1qk : Nat := q22w &&& q1mv
abbrev qdz : List Nat := qa3 q1mv q231 [0, 2, 6, 7, 9, 11, 3]
def q1k7 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1mv, qdz, 7, q1qk)
def q1p3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585945574d240e0c50402ca2481c61023d134c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18f : q22h 1 q1mv qdz q1qk 7 := by
  apply q7 q1p3 q194
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1j8 : Nat := 0xb40b6d
abbrev q1nb : Nat := q22w &&& q1j8
abbrev qdk : List Nat := qa3 q1j8 q231 [0, 1, 6, 8, 9, 11, 3]
def q1nf : List (Nat × Nat × List Nat × Nat × Nat) := [q1xs, q1yl]
def q1as : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 8, 3, 11, 18, 6, 6, 6, 6, 6, 6, 0, 9, 5, 20, 21, 23, 0, 0, 0, 0, 0, 0], rfl⟩
def qvi : (Nat × Nat) := (0x0, 0)
def qke := qa7 qdk []
def q1ao : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1hm : (Nat → Nat × Nat) := fun _ => (0,0)
def q1o2 := qom q1j8 0 (qr3 qdk 0x0 0x0 0) 6 q1hm
def qvx := q1le q1j8 qdk 6 1 q1hm
def qm8 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q10a := q1na qm8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19y : qyg q1j8 q1nb 36 q10a := qaj (by decide +kernel)
def q12g := qnl q1j8 q1nb q1as (qcf q1nb q1nf) 0 qvx q10a q1ao qvi q1o2
def qyr (token : Nat) : Bool :=
  let s := q16r qdk 6 1 token
  !qdb qke s.2.2.1 || q1eq q1j8 q1nb q1as (qcf q1nb q1nf) s ||
  q21q 0 qvx q10a q1ao 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qej : q15e 0 64 qyr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbf : q15e 64 64 qyr = true := by decide +kernel
theorem q3r : q15e 0 128 qyr = true := (@qa9 0 64 64 qyr qej qbf)
theorem q1a8 : qjg q1j8 q1nb q1as (qcf q1nb q1nf) qke (q21q 0 qvx q10a q1ao 0) qdk 6 1 = true := q3r
theorem qsy : q15e 0 0 q12g = true := rfl
theorem q17j : q22p q1nf := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1b7) q1cr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15b : q22h 1 q1j8 qdk q1nb 7 := by
  apply qxp _ _ _ _ q19y _ _ _ (qa6 (by decide) q1od) q17j _ q1a8 qsy
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1nf, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1h4 : Nat := 0xb6d02d
abbrev q1os : Nat := q22w &&& q1h4
abbrev qf6 : List Nat := qa3 q1h4 q231 [0, 2, 6, 8, 9, 11, 3]
def q1ke : (Nat × Nat × List Nat × Nat × Nat) := (1, q1h4, qf6, 7, q1os)
def q1he : List (Nat × Nat × List Nat × Nat × Nat) := [q20t, q1uh]
def qzt : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 3, 15, 17, 18, 2, 2, 2, 2, 2, 2, 2, 0, 12, 14, 5, 20, 21, 23, 0, 0, 0, 0, 0], rfl⟩
def qup : (Nat × Nat) := (0x0, 0)
def qi5 := qa7 qf6 []
def q11b : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1cu : (Nat → Nat × Nat) := fun _ => (0,0)
def q1bh := qom q1h4 0 (qr3 qf6 0x0 0x0 0) 6 q1cu
def qst := q1le q1h4 qf6 6 1 q1cu
def qpr : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q10r := q1na qpr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10k : qyg q1h4 q1os 36 q10r := qaj (by decide +kernel)
def q19e := qnl q1h4 q1os qzt (qcf q1os q1he) 0 qst q10r q11b qup q1bh
def qv0 (token : Nat) : Bool :=
  let s := q16r qf6 6 1 token
  !qdb qi5 s.2.2.1 || q1eq q1h4 q1os qzt (qcf q1os q1he) s ||
  q21q 0 qst q10r q11b 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qd6 : q15e 0 64 qv0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb0 : q15e 64 64 qv0 = true := by decide +kernel
theorem q3o : q15e 0 128 qv0 = true := (@qa9 0 64 64 qv0 qd6 qb0)
theorem q154 : qjg q1h4 q1os qzt (qcf q1os q1he) qi5 (q21q 0 qst q10r q11b 0) qf6 6 1 = true := q3o
theorem qxr : q15e 0 0 q19e = true := rfl
theorem q10y : q22p q1he := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1ox) q1ev
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q157 : q22h 1 q1h4 qf6 q1os 7 := by
  apply qxp _ _ _ _ q10k _ _ _ (qa6 (by decide) q1ew) q10y _ q154 qxr
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1he, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1mh : Nat := 0xb80bae
abbrev q1qe : Nat := q22w &&& q1mh
abbrev qei : List Nat := qa3 q1mh q231 [0, 1, 7, 8, 9, 11, 3]
def q1nk : (Nat × Nat × List Nat × Nat × Nat) := (1, q1mh, qei, 7, q1qe)
def q1h3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544934503ce34c2ca2481871440c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14s : q22h 1 q1mh qei q1qe 7 := by
  apply q7 q1h3 q15b
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1l5 : Nat := 0xbae02e
abbrev q1ot : Nat := q22w &&& q1l5
abbrev qee : List Nat := qa3 q1l5 q231 [0, 2, 7, 8, 9, 11, 3]
def q1ie : (Nat × Nat × List Nat × Nat × Nat) := (1, q1l5, qee, 7, q1ot)
def q1qu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544934503ce30d2ca2481c61440c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q125 : q22h 1 q1l5 qee q1ot 7 := by
  apply q7 q1qu q157
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1j2 : Nat := 0xd00d34d
abbrev q1i5 : Nat := q22w &&& q1j2
abbrev qga : List Nat := qa3 q1j2 q231 [0, 1, 2, 6, 8, 9, 4]
def q1o1 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1j2, qga, 7, q1i5)
def q1fu : List (Nat × Nat × List Nat × Nat × Nat) := [q1vr, q1sx]
def q14d : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 8, 3, 15, 24, 26, 27, 6, 6, 6, 6, 0, 12, 14, 9, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def qt6 : (Nat × Nat) := (0x486c1c1a0606000180703c180f0483c12080481800060480c0003070080002, 14)
def qkd := qa7 qga []
def q101 : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x7a006a0061590051492c002104 0x3732665070a8814232438385c6880e2b324e5060d861a0434707eb0dc417801f 8 3 10 4 1 3
def q1jr : (Nat → Nat × Nat) := fun i => qxj 4 14 0x3f0ccb328c0dc3323ca0f248071c363c6941c40d0c2f00d041f0 i
def q1mi := qom q1j2 14 (qr3 qga 0x3c008e3104330c038001c000f 0x83a12023455b0283a0415 14) 6 q1jr
def quo := q1le q1j2 qga 6 1 q1jr
def qm1 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q16y := q1na qm1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17q : qyg q1j2 q1i5 36 q16y := qaj (by decide +kernel)
def q17g := qnl q1j2 q1i5 q14d (qcf q1i5 q1fu) 15 quo q16y q101 qt6 q1mi
def qxx (token : Nat) : Bool :=
  let s := q16r qga 6 1 token
  !qdb qkd s.2.2.1 || q1eq q1j2 q1i5 q14d (qcf q1i5 q1fu) s ||
  q21q 15 quo q16y q101 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qeg : q15e 0 64 qxx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qac : q15e 64 64 qxx = true := by decide +kernel
theorem q5p : q15e 0 128 qxx = true := (@qa9 0 64 64 qxx qeg qac)
theorem q10s : qjg q1j2 q1i5 q14d (qcf q1i5 q1fu) qkd (q21q 15 quo q16y q101 0) qga 6 1 = true := q5p
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv4 : q15e 0 15 q17g = true := by decide +kernel
theorem qxd : q15e 0 15 q17g = true := qv4
theorem q10i : q22p q1fu := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1ps) q1bo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ak : q22h 1 q1j2 qga q1i5 7 := by
  apply qxp _ _ _ _ q17q _ _ _ (qa6 (by decide) q1ex) q10i _ q10s qxd
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1fu, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1f9 : Nat := 0xd34034d
abbrev q1js : Nat := q22w &&& q1f9
abbrev qcj : List Nat := qa3 q1f9 q231 [0, 1, 3, 6, 8, 9, 4]
def q1h7 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1f9, qcj, 7, q1js)
def q1q4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c61a65b5d64d140f38d4943152ca0021c3144188049 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q191 : q22h 1 q1f9 qcj q1js 7 := by
  apply q7 q1q4 q1ak
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1q3 : Nat := 0xd34d00d
abbrev q1hj : Nat := q22w &&& q1q3
abbrev qeo : List Nat := qa3 q1q3 q231 [0, 2, 3, 6, 8, 9, 4]
def q1gx : (Nat × Nat × List Nat × Nat × Nat) := (1, q1q3, qeo, 7, q1hj)
def q1gr : List (Nat × Nat × List Nat × Nat × Nat) := [q20t]
def q134 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18, 2, 3, 15, 24, 26, 27, 18, 18, 18, 18, 18, 0, 12, 14, 20, 21, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def qwu : (Nat × Nat) := (0xa86c281a070681818000602a120a0481812000481c0f0603c0003070080002, 14)
def qhg := qa7 qeo []
def q1a5 : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x395401084 0x44174398747fdb72bc1f 7 3 6 3 1 3
def q1gh : (Nat → Nat × Nat) := fun i => qxj 4 10 0xfc370d0d0498ef0d05f0 i
def q1l9 := qom q1q3 14 (qr3 qeo 0x3e0080718031f801e00060007 0x840189219b71803168225 14) 6 q1gh
def qxf := q1le q1q3 qeo 6 1 q1gh
def qn2 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qzj := q1na qn2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzn : qyg q1q3 q1hj 36 qzj := qaj (by decide +kernel)
def q14t := qnl q1q3 q1hj q134 (qcf q1hj q1gr) 8 qxf qzj q1a5 qwu q1l9
def qya (token : Nat) : Bool :=
  let s := q16r qeo 6 1 token
  !qdb qhg s.2.2.1 || q1eq q1q3 q1hj q134 (qcf q1hj q1gr) s ||
  q21q 8 qxf qzj q1a5 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qg0 : q15e 0 64 qya = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb4 : q15e 64 64 qya = true := by decide +kernel
theorem q38 : q15e 0 128 qya = true := (@qa9 0 64 64 qya qg0 qb4)
theorem q19f : qjg q1q3 q1hj q134 (qcf q1hj q1gr) qhg (q21q 8 qxf qzj q1a5 0) qeo 6 1 = true := q38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsp : q15e 0 8 q14t = true := by decide +kernel
theorem qx9 : q15e 0 8 q14t = true := qsp
theorem q14b : q22p q1gr := qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1ev
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17f : q22h 1 q1q3 qeo q1hj 7 := by
  apply qxp _ _ _ _ qzn _ _ _ (qa6 (by decide) q1dn) q14b _ q19f qx9
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1gr, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1ms : Nat := 0xd34d340
abbrev q1ma : Nat := q22w &&& q1ms
abbrev qet : List Nat := qa3 q1ms q231 [1, 2, 3, 6, 8, 9, 4]
def q1ja : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ms, qet, 7, q1ma)
def q1ek (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c61a65b5d630e4cf4504943552ca1c5103081188009 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13u : q22h 1 q1ms qet q1ma 7 := by
  apply q7 q1ek q17f
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1ou : Nat := 0xe38038e
abbrev q1mz : Nat := q22w &&& q1ou
abbrev qdn : List Nat := qa3 q1ou q231 [0, 1, 3, 7, 8, 9, 4]
def q1m5 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ou, qdn, 7, q1mz)
def q1nl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c65a61b5d649140f38d4d43152ca0421831441c8009 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11r : q22h 1 q1ou qdn q1mz 7 := by
  apply q7 q1nl q1ak
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1f4 : Nat := 0x25025965
abbrev q1j3 : Nat := q22w &&& q1f4
abbrev qer : List Nat := qa3 q1f4 q231 [0, 1, 2, 6, 8, 11, 4]
def q1ph : (Nat × Nat × List Nat × Nat × Nat) := (1, q1f4, qer, 5, q1j3)
def q1eh : List (Nat × Nat × List Nat × Nat × Nat) := []
def qyz : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 8, 11, 17, 24, 26, 29, 6, 6, 6, 6, 0, 12, 14, 5, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def qx2 : (Nat × Nat) := (0x181d02874001d070681c11028440002, 7)
def qjn := qa7 qer []
def q175 : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x1 0x35 2 1 6 1 1 1
def q1nu : (Nat → Nat × Nat) := fun i => qxj 1 7 0x6a i
def q1bn := qom q1f4 7 (qr3 qer 0x1e3b090018001 0x110ca330033 7) 4 q1nu
def qu1 := q1le q1f4 qer 4 1 q1nu
def qmr : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q11v := q1na qmr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q185 : qyg q1f4 q1j3 36 q11v := qaj (by decide +kernel)
def q1ac := qnl q1f4 q1j3 qyz (qcf q1j3 q1eh) 1 qu1 q11v q175 qx2 q1bn
def qwt (token : Nat) : Bool :=
  let s := q16r qer 4 1 token
  !qdb qjn s.2.2.1 || q1eq q1f4 q1j3 qyz (qcf q1j3 q1eh) s ||
  q21q 1 qu1 q11v q175 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qg7 : q15e 0 64 qwt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qc8 : q15e 64 64 qwt = true := by decide +kernel
theorem q8q : q15e 0 128 qwt = true := (@qa9 0 64 64 qwt qg7 qc8)
theorem q12a : qjg q1f4 q1j3 qyz (qcf q1j3 q1eh) qjn (q21q 1 qu1 q11v q175 0) qer 4 1 = true := q8q
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvw : q15e 0 1 q1ac = true := by decide +kernel
theorem qxg : q15e 0 1 q1ac = true := qvw
theorem qyw : q22p q1eh := show q22p [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18m : q22h 1 q1f4 qer q1j3 5 := by
  apply qxp _ _ _ _ q185 _ _ _ (qa6 (by decide) q1rh) qyw _ q12a qxg
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1nt : Nat := 0x260269a6
abbrev q1kb : Nat := q22w &&& q1nt
abbrev qes : List Nat := qa3 q1nt q231 [0, 1, 2, 7, 8, 11, 4]
def q1je : (Nat × Nat × List Nat × Nat × Nat) := (1, q1nt, qes, 5, q1kb)
def q1et (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6195d65544d24503ce30d2ca2481871440c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q168 : q22h 1 q1nt qes q1kb 5 := by
  apply q7 q1et q18m
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1dh : Nat := 0x29029a69
abbrev q1i7 : Nat := q22w &&& q1dh
abbrev qgi : List Nat := qa3 q1dh q231 [0, 1, 2, 6, 9, 11, 4]
def q1cv : (Nat × Nat × List Nat × Nat × Nat) := (1, q1dh, qgi, 7, q1i7)
def q1oe (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de71a6dd6585d65544d240e0c534028824b1c61023d104c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q127 : q22h 1 q1dh qgi q1i7 7 := by
  apply q7 q1oe q1ak
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1j4 : Nat := 0x29a40a69
abbrev q1cx : Nat := q22w &&& q1j4
abbrev qfm : List Nat := qa3 q1j4 q231 [0, 1, 3, 6, 9, 11, 4]
def q1pe : (Nat × Nat × List Nat × Nat × Nat) := (1, q1j4, qfm, 7, q1cx)
def q1d5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de71a61d65b5940054c34504973d538d30a20710218b049 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16d : q22h 1 q1j4 qfm q1cx 7 := by
  apply q7 q1d5 q17f
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1oq : Nat := 0x29a69029
abbrev q1m9 : Nat := q22w &&& q1oq
abbrev qct : List Nat := qa3 q1oq q231 [0, 2, 3, 6, 9, 11, 4]
def q1gv : (Nat × Nat × List Nat × Nat × Nat) := (1, q1oq, qct, 7, q1m9)
def q1i2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de71a6dd6585945574d240e0c53402ca2481c61023d104c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11y : q22h 1 q1oq qct q1m9 7 := by
  apply q7 q1i2 q17f
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1e1 : Nat := 0x35035035
abbrev q1er : Nat := q22w &&& q1e1
abbrev qfb : List Nat := qa3 q1e1 q231 [0, 2, 6, 8, 10, 11, 4]
def q1mf : (Nat × Nat × List Nat × Nat × Nat) := (1, q1e1, qfb, 6, q1er)
def q1me (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de6d95d65544d23cd2ca45024e20c75c1da1981440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17r : q22h 1 q1e1 qfb q1er 6 := by
  apply q7 q1me q1ed
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1j0 : Nat := 0x34034034d
abbrev q1no : Nat := q22w &&& q1j0
abbrev qen : List Nat := qa3 q1j0 q231 [0, 1, 3, 6, 8, 9, 5]
def q1k1 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1j0, qen, 8, q1no)
def q1r6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e27dd71b6996175934505543d238d86031e2ca2481c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17p : q22h 1 q1j0 qen q1no 8 := by
  apply q7 q1r6 q1gl
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1o9 : Nat := 0x34034d340
abbrev q1nc : Nat := q22w &&& q1o9
abbrev qdf : List Nat := qa3 q1o9 q231 [1, 2, 3, 6, 8, 9, 5]
def q1qd : (Nat × Nat × List Nat × Nat × Nat) := (1, q1o9, qdf, 7, q1nc)
def q1pd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e27dd71b69961759345025584f34b21480e2871440c204019278c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17l : q22h 1 q1o9 qdf q1nc 7 := by
  apply q7 q1pd q194
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1h9 : Nat := 0x38038038e
abbrev q1ka : Nat := q22w &&& q1h9
abbrev qed : List Nat := qa3 q1h9 q231 [0, 1, 3, 7, 8, 9, 5]
def q1hw : (Nat × Nat × List Nat × Nat × Nat) := (1, q1h9, qed, 8, q1ka)
def q1ee (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e279d71b6996175924505543d338d86031f2ca2481871440c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16x : q22h 1 q1h9 qed q1ka 8 := by
  apply q7 q1ee q1gl
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1kw : Nat := 0x38038e380
abbrev q1jx : Nat := q22w &&& q1kw
abbrev qgl : List Nat := qa3 q1kw q231 [1, 2, 3, 7, 8, 9, 5]
def q1df : (Nat × Nat × List Nat × Nat × Nat) := (1, q1kw, qgl, 7, q1jx)
def q1ft (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e279d71b69961759245025584f30b21480e2861440c20401d37cd 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12b : q22h 1 q1kw qgl q1jx 7 := by
  apply q7 q1ft q194
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1fq : Nat := 0xa40a69a40
abbrev q1e4 : Nat := q22w &&& q1fq
abbrev qcn : List Nat := qa3 q1fq q231 [1, 2, 3, 6, 9, 11, 5]
def q1hg : (Nat × Nat × List Nat × Nat × Nat) := (1, q1fq, qcn, 8, q1e4)
def q1ne (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8a07dd71b69961651340e7a33612884971d51443110cf08118b009 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q186 : q22h 1 q1fq qcn q1e4 8 := by
  apply q7 q1ne q1gl
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1hq : Nat := 0xa80a80aaa
abbrev q1lu : Nat := q22w &&& q1hq
abbrev qfv : List Nat := qa3 q1hq q231 [0, 1, 3, 7, 9, 11, 5]
def q1m8 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1hq, qfv, 7, q1lu)
def q1jq (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8a079d71b6996165124502558433ce2d78c534c2881840801d37c1 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12s : q22h 1 q1hq qfv q1lu 7 := by
  apply q7 q1jq q194
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1g3 : Nat := 0xa80aaaa80
abbrev q1g9 : Nat := q22w &&& q1g3
abbrev qds : List Nat := qa3 q1g3 q231 [1, 2, 3, 7, 9, 11, 5]
def q1jd : (Nat × Nat × List Nat × Nat × Nat) := (1, q1g3, qds, 8, q1g9)
def q1qy (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8a079d71b69961651240e7e33212884d71951443510cf0811cb009 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyx : q22h 1 q1g3 qds q1g9 8 := by
  apply q7 q1qy q1gl
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1p2 : Nat := 0xac0aeb000
abbrev q1de : Nat := q22w &&& q1p2
abbrev qg8 : List Nat := qa3 q1p2 q231 [2, 3, 6, 7, 9, 11, 5]
def q1dq : (Nat × Nat × List Nat × Nat × Nat) := (1, q1p2, qg8, 7, q1de)
def q1fv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8a075c6da65859440e2ca5574d22488637de1c61440c20403d134c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15d : q22h 1 q1p2 qg8 q1de 7 := by
  apply q7 q1fv q194
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1dc : Nat := 0x2fbef
abbrev q1hv : Nat := q22w &&& q1dc
abbrev qfa : List Nat := qa3 q1dc q231 [0, 1, 6, 7, 8, 9, 11, 2]
def q1c7 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1dc, qfa, 8, q1hv)
def q1jw : List (Nat × Nat × List Nat × Nat × Nat) := [q1yr, q1z8, q215, q1rv]
def q17c : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 2, 8, 3, 11, 15, 17, 6, 6, 6, 6, 0, 1, 9, 5, 12, 13, 14, 0, 0, 0, 0, 0], rfl⟩
def qv1 : (Nat × Nat) := (0x70441a11060440a110703c1a0f0603c120f0283c120b0282c1c08048201a070281c02070481812030280c0003070080a02008080002, 24)
def qjh := qa7 qfa []
def q13y : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x1590000294008b80212007980000e26c80186b9002c53600488011200409c87e07 0x640a1a334640437941e1903b33470c99b31c600d1702a54ca3462950c79302944d01001c358a0d63424cd0401c1cc70301028ca8931e0807873340c0a0301010c7020343a4d4c62a2ccd4833418c745035040aaf0fa743e560f3803c920f13c1ec0073 9 3 12 5 1 3
def q1ct : (Nat → Nat × Nat) := fun i => qxj 5 17 0x3e4064d731cb99a640432069702ab87980ca2a63d3029987880d020039007b049a858d1ac541335099524c7926681334398e840d426382010181a080a820e60 i
def q1my := qom q1dc 24 (qr3 qfa 0xff8000f060000f807000180f000700000080007f8000007f 0xee140810a2240148c08810084405022200110148c010a337 24) 7 q1ct
def qxa := q1le q1dc qfa 7 1 q1ct
def qlv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d20900c504020a24b1c63843d134c 6 i.val)
def q4t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585d65544d20900c504020a24b1c63843d134c 6 i.val)
def qlg : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffd06d0, 0), (0x100, 3), (0x20, 9), (0xb, 12), (0x4, 15)], [(0x800, 3), (0x4000, 9), (0xb000, 12), (0x20000, 15)])], qlv, q4t)]
def q193 := q1na qlg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16w : qyg q1dc q1hv 36 q193 := qaj (by decide +kernel)
def q1ay := qnl q1dc q1hv q17c (qcf q1hv q1jw) 30 qxa q193 q13y qv1 q1my
def qxe (token : Nat) : Bool :=
  let s := q16r qfa 7 1 token
  !qdb qjh s.2.2.1 || q1eq q1dc q1hv q17c (qcf q1hv q1jw) s ||
  q21q 30 qxa q193 q13y 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qfx : q15e 0 64 qxe = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qar : q15e 64 64 qxe = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q95 : q15e 128 64 qxe = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4m : q15e 192 64 qxe = true := by decide +kernel
theorem q87 : q15e 0 256 qxe = true := (@qa9 0 128 128 qxe (@qa9 0 64 64 qxe qfx qar) (@qa9 128 64 64 qxe q95 q4m))
theorem q153 : qjg q1dc q1hv q17c (qcf q1hv q1jw) qjh (q21q 30 qxa q193 q13y 0) qfa 7 1 = true := q87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu8 : q15e 0 16 q1ay = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqo : q15e 16 14 q1ay = true := by decide +kernel
theorem qog : q15e 0 30 q1ay = true := (@qa9 0 16 14 q1ay qu8 qqo)
theorem qts : q15e 0 30 q1ay = true := qog
theorem q19d : q22p q1jw := qof (qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1c8) q1hn) q1pp) q1g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13c : q22h 1 q1dc qfa q1hv 8 := by
  apply qxp _ _ _ _ q16w _ _ _ (qa6 (by decide) q1m4) q19d _ q153 qts
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1jw, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def q1nj : Nat := 0xbc0bef
abbrev q1ia : Nat := q22w &&& q1nj
abbrev qe4 : List Nat := qa3 q1nj q231 [0, 1, 6, 7, 8, 9, 11, 3]
def q1nn : (Nat × Nat × List Nat × Nat × Nat) := (1, q1nj, qe4, 8, q1ia)
def q1kt : List (Nat × Nat × List Nat × Nat × Nat) := [q1l3, q1nk]
def q105 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 2, 8, 3, 11, 18, 19, 6, 6, 6, 6, 0, 1, 9, 5, 20, 21, 23, 0, 0, 0, 0, 0], rfl⟩
def qvu : (Nat × Nat) := (0x0, 0)
def qhq := qa7 qe4 []
def q133 : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1ii : (Nat → Nat × Nat) := fun _ => (0,0)
def q1pu := qom q1nj 0 (qr3 qe4 0x0 0x0 0) 7 q1ii
def qy8 := q1le q1nj qe4 7 1 q1ii
def qm5 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q17y := q1na qm5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q121 : qyg q1nj q1ia 36 q17y := qaj (by decide +kernel)
def q13b := qnl q1nj q1ia q105 (qcf q1ia q1kt) 0 qy8 q17y q133 qvu q1pu
def qtd (token : Nat) : Bool :=
  let s := q16r qe4 7 1 token
  !qdb qhq s.2.2.1 || q1eq q1nj q1ia q105 (qcf q1ia q1kt) s ||
  q21q 0 qy8 q17y q133 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qe3 : q15e 0 64 qtd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qau : q15e 64 64 qtd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9t : q15e 128 64 qtd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q62 : q15e 192 64 qtd = true := by decide +kernel
theorem q6m : q15e 0 256 qtd = true := (@qa9 0 128 128 qtd (@qa9 0 64 64 qtd qe3 qau) (@qa9 128 64 64 qtd q9t q62))
theorem qzb : qjg q1nj q1ia q105 (qcf q1ia q1kt) qhq (q21q 0 qy8 q17y q133 0) qe4 7 1 = true := q6m
theorem qxw : q15e 0 0 q13b = true := rfl
theorem qz4 : q22p q1kt := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q14s) q19i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19k : q22h 1 q1nj qe4 q1ia 8 := by
  apply qxp _ _ _ _ q121 _ _ _ (qa6 (by decide) q1nz) qz4 _ qzb qxw
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1kt, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1nd : Nat := 0xbef02f
abbrev q1n0 : Nat := q22w &&& q1nd
abbrev qeb : List Nat := qa3 q1nd q231 [0, 2, 6, 7, 8, 9, 11, 3]
def q1kc : (Nat × Nat × List Nat × Nat × Nat) := (1, q1nd, qeb, 8, q1n0)
def q1ny : List (Nat × Nat × List Nat × Nat × Nat) := [q1k7, q1ie]
def q190 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 3, 15, 17, 18, 19, 2, 2, 2, 2, 2, 2, 0, 12, 1, 13, 14, 5, 20, 21, 23, 0, 0, 0], rfl⟩
def qtu : (Nat × Nat) := (0x0, 0)
def qht := qa7 qeb []
def q1al : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1dj : (Nat → Nat × Nat) := fun _ => (0,0)
def q1bw := qom q1nd 0 (qr3 qeb 0x0 0x0 0) 7 q1dj
def qvz := q1le q1nd qeb 7 1 q1dj
def qnc : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q10g := q1na qnc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q145 : qyg q1nd q1n0 36 q10g := qaj (by decide +kernel)
def q180 := qnl q1nd q1n0 q190 (qcf q1n0 q1ny) 0 qvz q10g q1al qtu q1bw
def qxh (token : Nat) : Bool :=
  let s := q16r qeb 7 1 token
  !qdb qht s.2.2.1 || q1eq q1nd q1n0 q190 (qcf q1n0 q1ny) s ||
  q21q 0 qvz q10g q1al 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qfp : q15e 0 64 qxh = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbu : q15e 64 64 qxh = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4q : q15e 128 64 qxh = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6k : q15e 192 64 qxh = true := by decide +kernel
theorem q7g : q15e 0 256 qxh = true := (@qa9 0 128 128 qxh (@qa9 0 64 64 qxh qfp qbu) (@qa9 128 64 64 qxh q4q q6k))
theorem q1ai : qjg q1nd q1n0 q190 (qcf q1n0 q1ny) qht (q21q 0 qvz q10g q1al 0) qeb 7 1 = true := q7g
theorem qyl : q15e 0 0 q180 = true := rfl
theorem q111 : q22p q1ny := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q125) q18f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10m : q22h 1 q1nd qeb q1n0 8 := by
  apply qxp _ _ _ _ q145 _ _ _ (qa6 (by decide) q1oh) q111 _ q1ai qyl
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1ny, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1ks : Nat := 0xbefbc0
abbrev q1bq : Nat := q22w &&& q1ks
abbrev qgf : List Nat := qa3 q1ks q231 [1, 2, 6, 7, 8, 9, 11, 3]
def q1i0 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ks, qgf, 8, q1bq)
def q1gf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585165574d240a1440c220124b1c63803d134c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q170 : q22h 1 q1ks qgf q1bq 8 := by
  apply q7 q1gf q19k
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1e8 : Nat := 0xd34d34d
abbrev q1co : Nat := q22w &&& q1e8
abbrev qg1 : List Nat := qa3 q1e8 q231 [0, 1, 2, 3, 6, 8, 9, 4]
def q1di : (Nat × Nat × List Nat × Nat × Nat) := (1, q1e8, qg1, 9, q1co)
def q1qz : List (Nat × Nat × List Nat × Nat × Nat) := [q1ue, q1o1, q1h7, q1gx, q1ja]
def q16q : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 2, 8, 3, 15, 24, 26, 27, 6, 6, 6, 0, 12, 14, 20, 9, 21, 0, 0, 0, 0, 0, 0], rfl⟩
def qvs : (Nat × Nat) := (0x2a1b0486c281a07068001a0606000180a84828120604800120703c180f0483c28080482000080a0181206000181c030000c1c02048080002, 25)
def qhy := qa7 qg1 []
def q14n : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x2330000000212000008054c000004c51200101000f134885000000000011004 0x618a31334d4ca15628500a11628e64db793465939764cc8d0b0340d8cdb333458139304c481090040364f0c02aa40a0a9322189c902a1c0a0ec43accda63342c10860401310c3c410810810403c1fe006f1417c003f 10 4 12 5 1 4
def q1nh : (Nat → Nat × Nat) := fun i => qxj 5 17 0x193a0c51864c8027418a28051404c8021418a22081007f06219a4f1a054c0423499280a8ec4e802838201817c18861c41082104100207e0 i
def q1mt := qom q1e8 25 (qr3 qg1 0xfe0000600e060e00e0e0fc0e001e000000e000000fc000001f 0x6082908c249281cd129a182400a2c051001484144129 25) 8 q1nh
def qu0 := q1le q1e8 qg1 8 1 q1nh
def qnw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c61a65b5d630e4cf4504943552ca0021c3144188049 6 i.val)
def q3f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c61a65b5d630e4cf4504943552ca0021c3144188049 6 i.val)
def qo0 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xff6cb2cb2, 0), (0x1008008, 3), (0x4004, 6), (0x1001, 9)], [(0x8040040, 3), (0x100100, 6), (0x200200, 9)])], qnw, q3f)]
def q11c := q1na qo0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11d : qyg q1e8 q1co 36 q11c := qaj (by decide +kernel)
def qzr := qnl q1e8 q1co q16q (qcf q1co q1qz) 26 qu0 q11c q14n qvs q1mt
def qxb (token : Nat) : Bool :=
  let s := q16r qg1 8 1 token
  !qdb qhy s.2.2.1 || q1eq q1e8 q1co q16q (qcf q1co q1qz) s ||
  q21q 26 qu0 q11c q14n 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qd1 : q15e 0 64 qxb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbs : q15e 64 64 qxb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3h : q15e 128 64 qxb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6a : q15e 192 64 qxb = true := by decide +kernel
theorem q5c : q15e 0 256 qxb = true := (@qa9 0 128 128 qxb (@qa9 0 64 64 qxb qd1 qbs) (@qa9 128 64 64 qxb q3h q6a))
theorem q16z : qjg q1e8 q1co q16q (qcf q1co q1qz) qhy (q21q 26 qu0 q11c q14n 0) qg1 8 1 = true := q5c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyb : q15e 0 16 qzr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsc : q15e 16 10 qzr = true := by decide +kernel
theorem qpk : q15e 0 26 qzr = true := (@qa9 0 16 10 qzr qyb qsc)
theorem quy : q15e 0 26 qzr = true := qpk
theorem q15q : q22p q1qz := qof (qof (qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q13u) q17f) q191) q1ak) q1gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14j : q22h 1 q1e8 qg1 q1co 9 := by
  apply qxp _ _ _ _ q11d _ _ _ (qa6 (by decide) q1c3) q15q _ q16z quy
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1qz, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1io : Nat := 0xe38e38e
abbrev q1gu : Nat := q22w &&& q1io
abbrev qf1 : List Nat := qa3 q1io q231 [0, 1, 2, 3, 7, 8, 9, 4]
def q1gt : (Nat × Nat × List Nat × Nat × Nat) := (1, q1io, qf1, 9, q1gu)
def q1if (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6195d65544934503ce30d2ca2481871440c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10x : q22h 1 q1io qf1 q1gu 9 := by
  apply q7 q1if q14j
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1r2 : Nat := 0x29a69a69
abbrev q1p6 : Nat := q22w &&& q1r2
abbrev qdh : List Nat := qa3 q1r2 q231 [0, 1, 2, 3, 6, 9, 11, 4]
def q1fs : (Nat × Nat × List Nat × Nat × Nat) := (1, q1r2, qdh, 9, q1p6)
def q1fl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de71a6dd6585945574d240e0c534028824b1c61023d104c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q162 : q22h 1 q1r2 qdh q1p6 9 := by
  apply q7 q1fl q14j
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1q9 : Nat := 0xb6db6d
abbrev q1dv : Nat := q22w &&& q1q9
abbrev qdv : List Nat := qa3 q1q9 q231 [0, 1, 2, 6, 8, 9, 11, 3]
def q1c0 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1q9, qdv, 9, q1dv)
def q1kn : List (Nat × Nat × List Nat × Nat × Nat) := [q1ue, q1cc]
def q19z : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 8, 3, 15, 11, 17, 18, 6, 6, 6, 6, 0, 12, 14, 9, 5, 20, 21, 23, 0, 0, 0, 0], rfl⟩
def qvd : (Nat × Nat) := (0x0, 0)
def qip := qa7 qdv []
def q1aa : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1en : (Nat → Nat × Nat) := fun _ => (0,0)
def q1p7 := qom q1q9 0 (qr3 qdv 0x0 0x0 0) 8 q1en
def quh := q1le q1q9 qdv 8 1 q1en
def qm2 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q12y := q1na qm2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14y : qyg q1q9 q1dv 36 q12y := qaj (by decide +kernel)
def q14w := qnl q1q9 q1dv q19z (qcf q1dv q1kn) 0 quh q12y q1aa qvd q1p7
def qw4 (token : Nat) : Bool :=
  let s := q16r qdv 8 1 token
  !qdb qip s.2.2.1 || q1eq q1q9 q1dv q19z (qcf q1dv q1kn) s ||
  q21q 0 quh q12y q1aa 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcz : q15e 0 64 qw4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qan : q15e 64 64 qw4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8z : q15e 128 64 qw4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3d : q15e 192 64 qw4 = true := by decide +kernel
theorem q5n : q15e 0 256 qw4 = true := (@qa9 0 128 128 qw4 (@qa9 0 64 64 qw4 qcz qan) (@qa9 128 64 64 qw4 q8z q3d))
theorem q19u : qjg q1q9 q1dv q19z (qcf q1dv q1kn) qip (q21q 0 quh q12y q1aa 0) qdv 8 1 = true := q5n
theorem qwa : q15e 0 0 q14w = true := rfl
theorem q148 : q22p q1kn := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q15n) q1gl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q169 : q22h 1 q1q9 qdv q1dv 9 := by
  apply qxp _ _ _ _ q14y _ _ _ (qa6 (by decide) q1i3) q148 _ q19u qwa
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1kn, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1b2 : Nat := 0xd75d75
abbrev q1gg : Nat := q22w &&& q1b2
abbrev qe2 : List Nat := qa3 q1b2 q231 [0, 1, 2, 6, 8, 10, 11, 3]
def q1hr : (Nat × Nat × List Nat × Nat × Nat) := (1, q1b2, qe2, 8, q1gg)
def q1jm : List (Nat × Nat × List Nat × Nat × Nat) := []
def q15s : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 8, 11, 17, 18, 6, 6, 6, 6, 6, 6, 0, 12, 14, 4, 10, 16, 5, 20, 22, 23, 0, 0], rfl⟩
def qw7 : (Nat × Nat) := (0x2e120b04828120604800120b84420110704418110284408110b82c140b0282c2808070201408060181406000182802080080a02020080002, 25)
def ql3 := qa7 qe2 []
def q10b : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x148c00000001024003c2000e8400324000c05612a1000a0521012 0x72c4c52334120346ec42ae9426f6414f3368e3294e31d2e0350f02a0e01dacc400c0340a31c48634496280904008034063284563405040020340201c0332801040110fd800f62b0f5200f3870ee4b0ed600eb100df840de0d0dd240dba00be0b0bd270bb070774006f0405f0003f 11 5 12 5 3 5
def q1n2 : (Nat → Nat × Nat) := fun i => qxj 5 15 0x1a48fd01be00a9c0eb8dd0068c2f418e2840406881dc194184028be0ca020e0840087e0 i
def q1h1 := qom q1b2 25 (qr3 qe2 0xf8000003fe00000000000071ff8007003f0000007fc000001f 0xe41208422a01108a29442061018805089c0a2000228010c827 25) 7 q1n2
def qy2 := q1le q1b2 qe2 7 1 q1n2
def qlk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da65831054e4d14963d435718a2481cb0040c2045 6 i.val)
def q9b (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da65831054e4d14963d435718a2481cb0040c2045 6 i.val)
def qq7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585165574d20843c534020a24b1c63900d104c 6 i.val)
def q8g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585165574d20843c534020a24b1c63900d104c 6 i.val)
def qpc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da65839054c4d10843c034520a2461cb5160d2057 6 i.val)
def q5f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6580045454c24963d735418a24b1c83100d104e 6 i.val)
def qq5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6580045454c24963d735418a24b1c83100d104e 6 i.val)
def q4a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da65839054c4d10843c034520a2461cb5160d2057 6 i.val)
def qpg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6581445404c24503cc34e2ca2461c85d60d2054 6 i.val)
def q6z (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6581445404c24503cc34e2ca2461c85d60d2054 6 i.val)
def qp4 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfff28a79e, 0), (0x20000, 1), (0x41, 5), (0x14000, 6), (0x1000, 11)], [(0x40000, 1), (0x820, 5), (0x500000, 6), (0x800000, 11)])], qlk, q9b), ([([(0xfff6ca6ca, 0), (0x100100, 3), (0x20, 9), (0x11, 12), (0x4, 15)], [(0x800800, 3), (0x4000, 9), (0x11000, 12), (0x20000, 15)])], qq7, q8g), ([([(0xfff28a68a, 0), (0x20000, 1), (0x40, 2), (0x100, 3), (0x10000, 6), (0x20, 7), (0x1000, 8), (0x4000, 9), (0x10, 12), (0x1, 14), (0x4, 15)], [(0x800, 5), (0x100000, 15), (0x40000, 16), (0x400000, 18), (0x800000, 23)])], qpc, q5f), ([([(0xfff28a68a, 0), (0x40, 5), (0x20, 15), (0x4, 16), (0x10, 18), (0x1, 23)], [(0x40000, 1), (0x100, 2), (0x800, 3), (0x400000, 6), (0x1000, 7), (0x100000, 8), (0x800000, 9), (0x10000, 12), (0x4000, 14), (0x20000, 15)])], qq5, q4a), ([([(0xfff2bae8a, 0), (0x1040, 2), (0x4, 16), (0x30, 18), (0x1, 20)], [(0x4100, 2), (0x40000, 16), (0xc00000, 18), (0x100000, 20)])], qpg, q6z)]
def q171 := q1na qp4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16k : qyg q1b2 q1gg 36 q171 := qaj (by decide +kernel)
def qzi := qnl q1b2 q1gg q15s (qcf q1gg q1jm) 19 qy2 q171 q10b qw7 q1h1
def qyu (token : Nat) : Bool :=
  let s := q16r qe2 7 1 token
  !qdb ql3 s.2.2.1 || q1eq q1b2 q1gg q15s (qcf q1gg q1jm) s ||
  q21q 19 qy2 q171 q10b 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgd : q15e 0 64 qyu = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcc : q15e 64 64 qyu = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7e : q15e 128 64 qyu = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5s : q15e 192 64 qyu = true := by decide +kernel
theorem q83 : q15e 0 256 qyu = true := (@qa9 0 128 128 qyu (@qa9 0 64 64 qyu qgd qcc) (@qa9 128 64 64 qyu q7e q5s))
theorem q16j : qjg q1b2 q1gg q15s (qcf q1gg q1jm) ql3 (q21q 19 qy2 q171 q10b 0) qe2 7 1 = true := q83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtp : q15e 0 16 qzi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqu : q15e 16 3 qzi = true := by decide +kernel
theorem qpj : q15e 0 19 qzi = true := (@qa9 0 16 3 qzi qtp qqu)
theorem qu3 : q15e 0 19 qzi = true := qpj
theorem q100 : q22p q1jm := show q22p [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz6 : q22h 1 q1b2 qe2 q1gg 8 := by
  apply qxp _ _ _ _ q16k _ _ _ (qa6 (by decide) q1j6) q100 _ q16j qu3
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q1ib : Nat := 0xf3c03cf
abbrev q1i6 : Nat := q22w &&& q1ib
abbrev qe7 : List Nat := qa3 q1ib q231 [0, 1, 3, 6, 7, 8, 9, 4]
def q1ki : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ib, qe7, 8, q1i6)
def q1lz : List (Nat × Nat × List Nat × Nat × Nat) := [q1l3, q1h7, q1m5, q215, q1yy, q1tb, q1s3]
def q13q : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 7, 19, 2, 8, 3, 24, 25, 26, 27, 6, 0, 1, 20, 9, 21, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def qvc : (Nat × Nat) := (0x2a1b0486c281a008642a130084c28120a02012080081c12060000c0002, 13)
def qjt := qa7 qe7 []
def q158 : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x19 0x728067 3 1 10 1 1 1
def q1q5 : (Nat → Nat × Nat) := fun i => qxj 2 12 0xca119c i
def q1fo := qom q1ib 13 (qr3 qe7 0xf0060088623880220700078003 0x64508c0288001d58102828b 13) 7 q1q5
def qv5 := q1le q1ib qe7 7 1 q1q5
def qoi : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q14q := q1na qoi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16l : qyg q1ib q1i6 36 q14q := qaj (by decide +kernel)
def q146 := qnl q1ib q1i6 q13q (qcf q1i6 q1lz) 2 qv5 q14q q158 qvc q1fo
def qwc (token : Nat) : Bool :=
  let s := q16r qe7 7 1 token
  !qdb qjt s.2.2.1 || q1eq q1ib q1i6 q13q (qcf q1i6 q1lz) s ||
  q21q 2 qv5 q14q q158 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qe0 : q15e 0 64 qwc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qaw : q15e 64 64 qwc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3p : q15e 128 64 qwc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q51 : q15e 192 64 qwc = true := by decide +kernel
theorem q5z : q15e 0 256 qwc = true := (@qa9 0 128 128 qwc (@qa9 0 64 64 qwc qe0 qaw) (@qa9 128 64 64 qwc q3p q51))
theorem q16s : qjg q1ib q1i6 q13q (qcf q1i6 q1lz) qjt (q21q 2 qv5 q14q q158 0) qe7 7 1 = true := q5z
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv6 : q15e 0 2 q146 = true := by decide +kernel
theorem qvr : q15e 0 2 q146 = true := qv6
theorem q11k : q22p q1lz := qof (qof (qof (qof (qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1b3) q1bv) q1jl) q1hn) q11r) q191) q19i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13s : q22h 1 q1ib qe7 q1i6 8 := by
  apply qxp _ _ _ _ q16l _ _ _ (qa6 (by decide) q1cj) q11k _ q16s qvr
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1lz, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1o3 : Nat := 0xf3cf00f
abbrev q1hd : Nat := q22w &&& q1o3
abbrev qco : List Nat := qa3 q1o3 q231 [0, 2, 3, 6, 7, 8, 9, 4]
def q1iv : List (Nat × Nat × List Nat × Nat × Nat) := [q1l0, q1gx, q1tb]
def q17n : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18, 19, 2, 3, 15, 24, 25, 26, 27, 18, 18, 18, 0, 12, 1, 13, 14, 20, 21, 0, 0, 0, 0, 0], rfl⟩
def qu7 : (Nat × Nat) := (0xa86c281a070681a19008641818000602a130a04c1a130084c28120703c1a0f0603c2a030080c00030a0081c02008080002, 22)
def qk8 := qa7 qco []
def q1au : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x33504542 0xb8a0808101c303a20450378067 5 2 11 3 1 2
def q1h0 : (Nat → Nat × Nat) := fun i => qxj 3 14 0xc51437803a40e20224338 i
def q1lw := qom q1o3 22 (qr3 qco 0xfe0002003f060003c6780006100007c00000e000007f 0x2040406098306192206024706448344e1028833 22) 7 q1h0
def qyk := q1le q1o3 qco 7 1 q1h0
def qop : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qzx := q1na qop
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15p : qyg q1o3 q1hd 36 qzx := qaj (by decide +kernel)
def q14i := qnl q1o3 q1hd q17n (qcf q1hd q1iv) 6 qyk qzx q1au qu7 q1lw
def quc (token : Nat) : Bool :=
  let s := q16r qco 7 1 token
  !qdb qk8 s.2.2.1 || q1eq q1o3 q1hd q17n (qcf q1hd q1iv) s ||
  q21q 6 qyk qzx q1au 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qd5 : q15e 0 64 quc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbr : q15e 64 64 quc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4z : q15e 128 64 quc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q77 : q15e 192 64 quc = true := by decide +kernel
theorem q92 : q15e 0 256 quc = true := (@qa9 0 128 128 quc (@qa9 0 64 64 quc qd5 qbr) (@qa9 128 64 64 quc q4z q77))
theorem q18w : qjg q1o3 q1hd q17n (qcf q1hd q1iv) qk8 (q21q 6 qyk qzx q1au 0) qco 7 1 = true := q92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qul : q15e 0 6 q14i = true := by decide +kernel
theorem qwb : q15e 0 6 q14i = true := qul
theorem q1ah : q22p q1iv := qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1bv) q17f) q194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19g : q22h 1 q1o3 qco q1hd 8 := by
  apply qxp _ _ _ _ q15p _ _ _ (qa6 (by decide) q1b9) q1ah _ q18w qwb
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1iv, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q1l1 : Nat := 0x1d01d75d
abbrev q1ji : Nat := q22w &&& q1l1
abbrev qcy : List Nat := qa3 q1l1 q231 [0, 1, 2, 6, 8, 9, 10, 4]
def q1kj : List (Nat × Nat × List Nat × Nat × Nat) := [q1o1, q1ry, q1vy]
def q10t : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 8, 3, 15, 24, 26, 27, 6, 6, 6, 6, 0, 12, 14, 9, 4, 10, 16, 28, 0, 0, 0, 0], rfl⟩
def qub : (Nat × Nat) := (0xe06c121b0006c381a0706838180606000180803c1c0f0603c120f0702014080601814060001812030200c1c02020080002, 22)
def qhc := qa7 qcy []
def q156 : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x290001240000001605 0x531c4841301c26421b41133e084258bf40be38bd28bb003f 7 3 11 4 1 3
def q1ei : (Nat → Nat × Nat) := fun i => qxj 4 15 0x17e0c72420c8be017a007185d864216822cf8421083f0 i
def q1qm := qom q1l1 22 (qr3 qcy 0xff000000000e0f0606030707038003c00000f800001f 0x9400025214a401040212042322842ba844015408402b 22) 7 q1ei
def qxc := q1le q1l1 qcy 7 1 q1ei
def qpd : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q192 := q1na qpd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17o : qyg q1l1 q1ji 36 q192 := qaj (by decide +kernel)
def q116 := qnl q1l1 q1ji q10t (qcf q1ji q1kj) 12 qxc q192 q156 qub q1qm
def qy3 (token : Nat) : Bool :=
  let s := q16r qcy 7 1 token
  !qdb qhc s.2.2.1 || q1eq q1l1 q1ji q10t (qcf q1ji q1kj) s ||
  q21q 12 qxc q192 q156 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qfe : q15e 0 64 qy3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcb : q15e 64 64 qy3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4x : q15e 128 64 qy3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6b : q15e 192 64 qy3 = true := by decide +kernel
theorem q8e : q15e 0 256 qy3 = true := (@qa9 0 128 128 qy3 (@qa9 0 64 64 qy3 qfe qcb) (@qa9 128 64 64 qy3 q4x q6b))
theorem q19t : qjg q1l1 q1ji q10t (qcf q1ji q1kj) qhc (q21q 12 qxc q192 q156 0) qcy 7 1 = true := q8e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt5 : q15e 0 12 q116 = true := by decide +kernel
theorem qti : q15e 0 12 q116 = true := qt5
theorem q18c : q22p q1kj := qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1fh) q1il) q1ak
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzp : q22h 1 q1l1 qcy q1ji 8 := by
  apply qxp _ _ _ _ q17o _ _ _ (qa6 (by decide) q1g1) q18c _ q19t qti
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1kj, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q1ni : Nat := 0x1d75d01d
abbrev q1qn : Nat := q22w &&& q1ni
abbrev qdo : List Nat := qa3 q1ni q231 [0, 2, 3, 6, 8, 9, 10, 4]
def q1dw : List (Nat × Nat × List Nat × Nat × Nat) := [q1gx, q211, q1vz]
def q14x : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18, 2, 3, 15, 24, 26, 27, 18, 18, 18, 18, 18, 0, 12, 14, 20, 21, 4, 16, 22, 28, 0, 0, 0], rfl⟩
def quz : (Nat × Nat) := (0xe06c2a1b0e068281a0706838180606000180b0482a120a0481812000482c0f0a83c200f0703c2c030a80c08030b0082802070080802, 24)
def qkk := qa7 qdo []
def q15o : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x79006a6100594a00410000002b05 0x6e3c6341581c4010401c4b28381c2b281e4116350e2a70bf50be30bd20bb003f 8 3 11 4 1 3
def q1iw : (Nat → Nat × Nat) := fun i => qxj 4 15 0x2fc31e6b41b03962f8194381c8038e2f419428bb0c8238d4715083f0 i
def q1jk := qom q1ni 24 (qr3 qdo 0xff0000000000c007f038000f07f80000f80000078000007f 0xa40000a4855940422018208603180050e66c0a1182010811 24) 7 q1iw
def qtb := q1le q1ni qdo 7 1 q1iw
def qoj : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q19c := q1na qoj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ar : qyg q1ni q1qn 36 q19c := qaj (by decide +kernel)
def q195 := qnl q1ni q1qn q14x (qcf q1qn q1dw) 15 qtb q19c q15o quz q1jk
def qy5 (token : Nat) : Bool :=
  let s := q16r qdo 7 1 token
  !qdb qkk s.2.2.1 || q1eq q1ni q1qn q14x (qcf q1qn q1dw) s ||
  q21q 15 qtb q19c q15o 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qfo : q15e 0 64 qy5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qae : q15e 64 64 qy5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9y : q15e 128 64 qy5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8l : q15e 192 64 qy5 = true := by decide +kernel
theorem q4r : q15e 0 256 qy5 = true := (@qa9 0 128 128 qy5 (@qa9 0 64 64 qy5 qfo qae) (@qa9 128 64 64 qy5 q9y q8l))
theorem q14a : qjg q1ni q1qn q14x (qcf q1qn q1dw) qkk (q21q 15 qtb q19c q15o 0) qdo 7 1 = true := q4r
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy1 : q15e 0 15 q195 = true := by decide +kernel
theorem qtf : q15e 0 15 q195 = true := qy1
theorem qyy : q22p q1dw := qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1m3) q1pv) q17f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q131 : q22h 1 q1ni qdo q1qn 8 := by
  apply qxp _ _ _ _ q1ar _ _ _ (qa6 (by decide) q1cz) qyy _ q14a qtf
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1dw, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q1pf : Nat := 0x1d75d740
abbrev q1nv : Nat := q22w &&& q1pf
abbrev qcv : List Nat := qa3 q1pf q231 [1, 2, 3, 6, 8, 9, 10, 4]
def q1fd : (Nat × Nat × List Nat × Nat × Nat) := (1, q1pf, qcv, 8, q1nv)
def q1n5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c61a65b5d030e4cf4564943552c71440c204a188009 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzo : q22h 1 q1pf qcv q1nv 8 := by
  apply q7 q1n5 q131
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1fi : Nat := 0x2baeb02b
abbrev q1cg : Nat := q22w &&& q1fi
abbrev qf9 : List Nat := qa3 q1fi q231 [0, 2, 3, 6, 7, 9, 11, 4]
def q1ig : (Nat × Nat × List Nat × Nat × Nat) := (1, q1fi, qf9, 8, q1cg)
def q1ls (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de71a6dd6585945574d240e0c50402ca2481c61023d134c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q179 : q22h 1 q1fi qf9 q1cg 8 := by
  apply q7 q1ls q19g
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1re : Nat := 0x2d02db6d
abbrev q1mg : Nat := q22w &&& q1re
abbrev qfn : List Nat := qa3 q1re q231 [0, 1, 2, 6, 8, 9, 11, 4]
def q1ho : (Nat × Nat × List Nat × Nat × Nat) := (1, q1re, qfn, 8, q1mg)
def q1ix : List (Nat × Nat × List Nat × Nat × Nat) := [q1o1, q1cv]
def q117 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 8, 3, 15, 11, 17, 24, 26, 27, 29, 6, 0, 12, 14, 9, 5, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def qy7 : (Nat × Nat) := (0x0, 0)
def qh7 := qa7 qfn []
def q13g : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1em : (Nat → Nat × Nat) := fun _ => (0,0)
def q1go := qom q1re 0 (qr3 qfn 0x0 0x0 0) 7 q1em
def qyq := q1le q1re qfn 7 1 q1em
def qoo : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q19q := q1na qoo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12q : qyg q1re q1mg 36 q19q := qaj (by decide +kernel)
def q12t := qnl q1re q1mg q117 (qcf q1mg q1ix) 0 qyq q19q q13g qy7 q1go
def qx7 (token : Nat) : Bool :=
  let s := q16r qfn 7 1 token
  !qdb qh7 s.2.2.1 || q1eq q1re q1mg q117 (qcf q1mg q1ix) s ||
  q21q 0 qyq q19q q13g 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qep : q15e 0 64 qx7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qaa : q15e 64 64 qx7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q82 : q15e 128 64 qx7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4v : q15e 192 64 qx7 = true := by decide +kernel
theorem q3l : q15e 0 256 qx7 = true := (@qa9 0 128 128 qx7 (@qa9 0 64 64 qx7 qep qaa) (@qa9 128 64 64 qx7 q82 q4v))
theorem qzf : qjg q1re q1mg q117 (qcf q1mg q1ix) qh7 (q21q 0 qyq q19q q13g 0) qfn 7 1 = true := q3l
theorem qxq : q15e 0 0 q12t = true := rfl
theorem q14m : q22p q1ix := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q127) q1ak
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13m : q22h 1 q1re qfn q1mg 8 := by
  apply qxp _ _ _ _ q12q _ _ _ (qa6 (by decide) q1dz) q14m _ qzf qxq
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1ix, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1r9 : Nat := 0x2db40b6d
abbrev q1qo : Nat := q22w &&& q1r9
abbrev qel : List Nat := qa3 q1r9 q231 [0, 1, 3, 6, 8, 9, 11, 4]
def q1mq : List (Nat × Nat × List Nat × Nat × Nat) := [q1h7, q1pe]
def q10u : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 2, 8, 3, 11, 24, 26, 27, 29, 6, 6, 0, 20, 9, 21, 5, 23, 0, 0, 0, 0, 0, 0], rfl⟩
def qux : (Nat × Nat) := (0x0, 0)
def qiz := qa7 qel []
def q18v : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1fb : (Nat → Nat × Nat) := fun _ => (0,0)
def q1q7 := qom q1r9 0 (qr3 qel 0x0 0x0 0) 7 q1fb
def qsm := q1le q1r9 qel 7 1 q1fb
def qpl : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q11g := q1na qpl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q147 : qyg q1r9 q1qo 36 q11g := qaj (by decide +kernel)
def q10j := qnl q1r9 q1qo q10u (qcf q1qo q1mq) 0 qsm q11g q18v qux q1q7
def qx1 (token : Nat) : Bool :=
  let s := q16r qel 7 1 token
  !qdb qiz s.2.2.1 || q1eq q1r9 q1qo q10u (qcf q1qo q1mq) s ||
  q21q 0 qsm q11g q18v 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qd8 : q15e 0 64 qx1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbw : q15e 64 64 qx1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7d : q15e 128 64 qx1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6e : q15e 192 64 qx1 = true := by decide +kernel
theorem q4p : q15e 0 256 qx1 = true := (@qa9 0 128 128 qx1 (@qa9 0 64 64 qx1 qd8 qbw) (@qa9 128 64 64 qx1 q7d q6e))
theorem q13v : qjg q1r9 q1qo q10u (qcf q1qo q1mq) qiz (q21q 0 qsm q11g q18v 0) qel 7 1 = true := q4p
theorem qsl : q15e 0 0 q10j = true := rfl
theorem q14u : q22p q1mq := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q16d) q191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q113 : q22h 1 q1r9 qel q1qo 8 := by
  apply qxp _ _ _ _ q147 _ _ _ (qa6 (by decide) q1bd) q14u _ q13v qsl
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1mq, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1mp : Nat := 0x2db6d02d
abbrev q1pt : Nat := q22w &&& q1mp
abbrev qfi : List Nat := qa3 q1mp q231 [0, 2, 3, 6, 8, 9, 11, 4]
def q1g5 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1mp, qfi, 8, q1pt)
def q1hf : List (Nat × Nat × List Nat × Nat × Nat) := [q1gx, q1gv]
def q10f : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18, 2, 3, 15, 17, 24, 26, 27, 29, 18, 18, 18, 0, 12, 14, 20, 21, 5, 23, 0, 0, 0, 0, 0], rfl⟩
def qt4 : (Nat × Nat) := (0x0, 0)
def qjc := qa7 qfi []
def q198 : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1rc : (Nat → Nat × Nat) := fun _ => (0,0)
def q1ql := qom q1mp 0 (qr3 qfi 0x0 0x0 0) 7 q1rc
def qxs := q1le q1mp qfi 7 1 q1rc
def qmq : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q123 := q1na qmq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1a1 : qyg q1mp q1pt 36 q123 := qaj (by decide +kernel)
def q18h := qnl q1mp q1pt q10f (qcf q1pt q1hf) 0 qxs q123 q198 qt4 q1ql
def qwr (token : Nat) : Bool :=
  let s := q16r qfi 7 1 token
  !qdb qjc s.2.2.1 || q1eq q1mp q1pt q10f (qcf q1pt q1hf) s ||
  q21q 0 qxs q123 q198 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qe1 : q15e 0 64 qwr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbl : q15e 64 64 qwr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9o : q15e 128 64 qwr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4i : q15e 192 64 qwr = true := by decide +kernel
theorem q74 : q15e 0 256 qwr = true := (@qa9 0 128 128 qwr (@qa9 0 64 64 qwr qe1 qbl) (@qa9 128 64 64 qwr q9o q4i))
theorem qz9 : qjg q1mp q1pt q10f (qcf q1pt q1hf) qjc (q21q 0 qxs q123 q198 0) qfi 7 1 = true := q74
theorem qsj : q15e 0 0 q18h = true := rfl
theorem qzh : q22p q1hf := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q11y) q17f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11l : q22h 1 q1mp qfi q1pt 8 := by
  apply qxp _ _ _ _ q1a1 _ _ _ (qa6 (by decide) q1gs) qzh _ qz9 qsj
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1hf, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1el : Nat := 0x2e02ebae
abbrev q1pj : Nat := q22w &&& q1el
abbrev qf4 : List Nat := qa3 q1el q231 [0, 1, 2, 7, 8, 9, 11, 4]
def q1cf : (Nat × Nat × List Nat × Nat × Nat) := (1, q1el, qf4, 8, q1pj)
def q1lo (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6195d65544d24503ce30d2ca2481871440c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19x : q22h 1 q1el qf4 q1pj 8 := by
  apply q7 q1lo q13m
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1d1 : Nat := 0x2eb80bae
abbrev q1jo : Nat := q22w &&& q1d1
abbrev qgb : List Nat := qa3 q1d1 q231 [0, 1, 3, 7, 8, 9, 11, 4]
def q1py : (Nat × Nat × List Nat × Nat × Nat) := (1, q1d1, qgb, 8, q1jo)
def q1ic (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6195d65544934503ce34c2ca2481871440c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1ax : q22h 1 q1d1 qgb q1jo 8 := by
  apply q7 q1ic q113
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1ds : Nat := 0x35035d75
abbrev q1nm : Nat := q22w &&& q1ds
abbrev qgh : List Nat := qa3 q1ds q231 [0, 1, 2, 6, 8, 10, 11, 4]
def q1p5 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ds, qgh, 7, q1nm)
def q1ol : List (Nat × Nat × List Nat × Nat × Nat) := [q1vc, q1mf, q1ph]
def q17m : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 2, 8, 11, 17, 24, 26, 29, 6, 6, 6, 6, 0, 12, 14, 4, 10, 16, 5, 28, 0, 0, 0, 0], rfl⟩
def qw2 : (Nat × Nat) := (0xe0740a1d0e0681c1a0e0602011070441811028441806000182002070080a02020080002, 16)
def qgu := qa7 qgh []
def q13w : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x90a31002127c800001d25600000000000d8000b2248002047114805 0x35668a8344814240d0e030731abc129f8a0e6516b31c594e0ca3363a98354414a00a0d0335e362f1552cdaa653431d281a920a8803a33280c140ac9020681818098f098a81068a07d303ac01b470ba003d 10 4 11 5 1 4
def q1jf : (Nat → Nat × Nat) := fun i => qxj 5 16 0x6950fa006ad0692052d050dc50e650e032d0ea0c54806a8054803a80ba065066485c541030363c2068107a0 i
def q1kz := qom q1ds 16 (qr3 qgh 0xf800c7800000301f086007800060001f 0xa8004084ac12120801611758000040a7 16) 6 q1jf
def qtj := q1le q1ds qgh 6 1 q1jf
def qnt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c6dd6585d65544d20843c534020a24b1c63900d104c 6 i.val)
def q9j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c6dd6585d65544d20843c534020a24b1c63900d104c 6 i.val)
def qon : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfdbfca6ca, 0), (0x4000100, 3), (0x20, 9), (0x11, 12), (0x4, 15)], [(0x20000800, 3), (0x4000, 9), (0x11000, 12), (0x20000, 15)])], qnt, q9j)]
def q166 := q1na qon
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12k : qyg q1ds q1nm 36 q166 := qaj (by decide +kernel)
def q14e := qnl q1ds q1nm q17m (qcf q1nm q1ol) 22 qtj q166 q13w qw2 q1kz
def qsv (token : Nat) : Bool :=
  let s := q16r qgh 6 1 token
  !qdb qgu s.2.2.1 || q1eq q1ds q1nm q17m (qcf q1nm q1ol) s ||
  q21q 22 qtj q166 q13w 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qdu : q15e 0 64 qsv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb2 : q15e 64 64 qsv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7q : q15e 128 64 qsv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4k : q15e 192 64 qsv = true := by decide +kernel
theorem q4l : q15e 0 256 qsv = true := (@qa9 0 128 128 qsv (@qa9 0 64 64 qsv qdu qb2) (@qa9 128 64 64 qsv q7q q4k))
theorem q150 : qjg q1ds q1nm q17m (qcf q1nm q1ol) qgu (q21q 22 qtj q166 q13w 0) qgh 6 1 = true := q4l
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtw : q15e 0 16 q14e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs5 : q15e 16 6 q14e = true := by decide +kernel
theorem qp0 : q15e 0 22 q14e = true := (@qa9 0 16 6 q14e qtw qs5)
theorem qxk : q15e 0 22 q14e = true := qp0
theorem q10v : q22p q1ol := qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q18m) q17r) q1ed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15c : q22h 1 q1ds qgh q1nm 7 := by
  apply qxp _ _ _ _ q12k _ _ _ (qa6 (by decide) q1cl) q10v _ q150 qxk
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1ol, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q1k6 : Nat := 0x35d40d75
abbrev q1iu : Nat := q22w &&& q1k6
abbrev qf5 : List Nat := qa3 q1k6 q231 [0, 1, 3, 6, 8, 10, 11, 4]
def q1ml : (Nat × Nat × List Nat × Nat × Nat) := (1, q1k6, qf5, 7, q1iu)
def q1d2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de61c6da65d5534503ce49635431718a2481cb0040c2045 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzu : q22h 1 q1k6 qf5 q1iu 7 := by
  apply q7 q1d2 q15c
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1ns : Nat := 0x35d75035
abbrev q1qi : Nat := q22w &&& q1ns
abbrev qge : List Nat := qa3 q1ns q231 [0, 2, 3, 6, 8, 10, 11, 4]
def q1gc : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ns, qge, 8, q1qi)
def q1pc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de6d95533cd5d62d429245024e20c75c1da1981440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16i : q22h 1 q1ns qge q1qi 8 := by
  apply q7 q1pc qz6
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1im : Nat := 0x35d75d40
abbrev q1mk : Nat := q22w &&& q1im
abbrev qdj : List Nat := qa3 q1im q231 [1, 2, 3, 6, 8, 10, 11, 4]
def q1k8 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1im, qdj, 7, q1mk)
def q1jc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de61c6dd65a5533cd24749615711418a0cb08831005100e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13h : q22h 1 q1im qdj q1mk 7 := by
  apply q7 q1jc q15c
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1p9 : Nat := 0x39039e79
abbrev q1or : Nat := q22w &&& q1p9
abbrev qch : List Nat := qa3 q1p9 q231 [0, 1, 2, 6, 9, 10, 11, 4]
def q1rj : (Nat × Nat × List Nat × Nat × Nat) := (1, q1p9, qch, 8, q1or)
def q1bc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c6dd6585d65544d23840c534020a24b1c60903d104c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q108 : q22h 1 q1p9 qch q1or 8 := by
  apply q7 q1bc qzp
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1h6 : Nat := 0x39e40e79
abbrev q1pa : Nat := q22w &&& q1h6
abbrev qdx : List Nat := qa3 q1h6 q231 [0, 1, 3, 6, 9, 10, 11, 4]
def q1ff : (Nat × Nat × List Nat × Nat × Nat) := (1, q1h6, qdx, 8, q1pa)
def q1da (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c61d65b5040054c34564974153ce34c20708a18b049 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q103 : q22h 1 q1h6 qdx q1pa 8 := by
  apply q7 q1da q131
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1ri : Nat := 0x75d740740
abbrev q1ce : Nat := q22w &&& q1ri
abbrev qd9 : List Nat := qa3 q1ri q231 [1, 3, 4, 6, 8, 9, 10, 5]
def q1g7 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ri, qd9, 8, q1ce)
def q1gn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8df7595d345c61a41b3e27a03a13564943152c71440c204a188009 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q155 : q22h 1 q1ri qd9 q1ce 8 := by
  apply q7 q1gn q131
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1c1 : Nat := 0xb40b6d02d
abbrev q1k0 : Nat := q22w &&& q1c1
abbrev qdt : List Nat := qa3 q1c1 q231 [0, 2, 3, 6, 8, 9, 11, 5]
def q1ld : (Nat × Nat × List Nat × Nat × Nat) := (1, q1c1, qdt, 8, q1k0)
def q1jh : List (Nat × Nat × List Nat × Nat × Nat) := [q1ke, q1zq, q1w2]
def q15z : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18, 2, 3, 15, 17, 33, 18, 18, 18, 18, 18, 18, 0, 12, 14, 20, 21, 5, 23, 30, 32, 35, 0, 0], rfl⟩
def qtv : (Nat × Nat) := (0x0, 0)
def qi1 := qa7 qdt []
def q1aj : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1dd : (Nat → Nat × Nat) := fun _ => (0,0)
def q1es := qom q1c1 0 (qr3 qdt 0x0 0x0 0) 7 q1dd
def qwm := q1le q1c1 qdt 7 1 q1dd
def qp9 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q19m := q1na qp9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz5 : qyg q1c1 q1k0 36 q19m := qaj (by decide +kernel)
def q1aq := qnl q1c1 q1k0 q15z (qcf q1k0 q1jh) 0 qwm q19m q1aj qtv q1es
def qvm (token : Nat) : Bool :=
  let s := q16r qdt 7 1 token
  !qdb qi1 s.2.2.1 || q1eq q1c1 q1k0 q15z (qcf q1k0 q1jh) s ||
  q21q 0 qwm q19m q1aj 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qde : q15e 0 64 qvm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbx : q15e 64 64 qvm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6h : q15e 128 64 qvm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5b : q15e 192 64 qvm = true := by decide +kernel
theorem q66 : q15e 0 256 qvm = true := (@qa9 0 128 128 qvm (@qa9 0 64 64 qvm qde qbx) (@qa9 128 64 64 qvm q6h q5b))
theorem q188 : qjg q1c1 q1k0 q15z (qcf q1k0 q1jh) qi1 (q21q 0 qwm q19m q1aj 0) qdt 7 1 = true := q66
theorem qun : q15e 0 0 q1aq = true := rfl
theorem q1am : q22p q1jh := qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1f1) q1jj) q157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q174 : q22h 1 q1c1 qdt q1k0 8 := by
  apply qxp _ _ _ _ qz5 _ _ _ (qa6 (by decide) q1qf) q1am _ q188 qun
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1jh, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q1n1 : Nat := 0xb80bae02e
abbrev q1c5 : Nat := q22w &&& q1n1
abbrev qgg : List Nat := qa3 q1n1 q231 [0, 2, 3, 7, 8, 9, 11, 5]
def q1kd : (Nat × Nat × List Nat × Nat × Nat) := (1, q1n1, qgg, 8, q1c5)
def q1hy (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e286079f75c6da6585d65544934503ce30d2ca2481c61440c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15j : q22h 1 q1n1 qgg q1c5 8 := by
  apply q7 q1hy q174
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1it : Nat := 0xe79039e40
abbrev q1r5 : Nat := q22w &&& q1it
abbrev qdw : List Nat := qa3 q1it q231 [1, 2, 4, 6, 9, 10, 11, 5]
def q1l2 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1it, qdw, 8, q1r5)
def q1dr (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x81f6995d655c6dd5184d238d20716286311e0ca24b0860503d100c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzg : q22h 1 q1it qdw q1r5 8 := by
  apply q7 q1dr qzp
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1lc : Nat := 0xe79e79000
abbrev q1b6 : Nat := q22w &&& q1lc
abbrev qef : List Nat := qa3 q1lc q231 [2, 3, 4, 6, 9, 10, 11, 5]
def q1nq : (Nat × Nat × List Nat × Nat × Nat) := (1, q1lc, qef, 8, q1b6)
def q1g8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x81f69951339c6dd3582d655729226286321e1c61440c20503d100c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19o : q22h 1 q1lc qef q1b6 8 := by
  apply q7 q1g8 q131
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1m7 : Nat := 0xf3c03cf00
abbrev q1ro : Nat := q22w &&& q1m7
abbrev qf2 : List Nat := qa3 q1m7 q231 [1, 2, 4, 8, 9, 10, 11, 5]
def q1qx : (Nat × Nat × List Nat × Nat × Nat) := (1, q1m7, qf2, 8, q1ro)
def q1i8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x7de6585d655c6dd51a4d234c1c61628631200ca24b0880503d100e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13f : q22h 1 q1m7 qf2 q1ro 8 := by
  apply q7 q1i8 qzp
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1h2 : Nat := 0xbefbef
abbrev q1i9 : Nat := q22w &&& q1h2
abbrev qg4 : List Nat := qa3 q1h2 q231 [0, 1, 2, 6, 7, 8, 9, 11, 3]
def q1kv : (Nat × Nat × List Nat × Nat × Nat) := (1, q1h2, qg4, 10, q1i9)
def q1n4 : List (Nat × Nat × List Nat × Nat × Nat) := [q1c0, q1jz, q1c7, q1nn, q1i0, q1l0, q1k7, q1y4, q1yy, q1sw]
def q13t : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 2, 8, 3, 15, 11, 17, 18, 19, 6, 6, 0, 12, 1, 13, 14, 9, 5, 20, 21, 23, 0, 0], rfl⟩
def qvp : (Nat × Nat) := (0x2e130a84c28130684c2e11070441a11028442e0f0a83c280f0703c1a0f0483c0a0f0b82c120b0282c2a080a0201c08048201a070081c12060b80c2a030480c0a030080c2802070081202028080202, 35)
def ql8 := qa7 qg4 []
def qza : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0xb27af3ad2a67a249d59a30009739619428e68a48918548418047e20007d17a37910007817446d76946816536146010005e25b35a15915635510005415224c642a3d50003b23a10000000003910003453040002d30000002852622422312210000002021d31941721520001411040f10000d20b2083053005 0xcdc404d934c2628c83404a3344832842040c73344532841034b3628330344d94c4c940b4634c6340443344004032028c593445628bd31c3d034c4c404a94c44634ba31c3a04047934456283903447940ac3282903438028456403703448941469354462aaa32a360342602a416283f31c3d0283901c3801c4164033634b0328370283c01c3f63530629b031e3b01e3831c3c0103c3343d640373283b0103831c3833439635296293731eab01e42941349354062aad32a3e31c3a02a3601c33628ae3283031c2901c2f31c336342e3282c034ae6342e328a7034270102f31c2f328a8028309342e31c2b034a801ca80102c31ca701c2b0102801c28328299342701c34c4032628313282d31c2a0402601c4ec4dcbc414b936a5636b5628c33404933643328350402503622936a09359f9342062a1f6282294c1e6281d6341d640206411f6401e6361c6351b63423941219379a9351a62a186361662a156281663515634133341101e1001c0f0120e0101331e0d01e0f0340e0280f0120e0101131e1031c0d034179351462a123340c02a8231c020408731c050280401c8762b0832b0731f0301e840108432a040110563603010099370631c0202a816280a33601040241e78b1e6191e50b1e3000e7 12 4 12 7 1 4
def q1e7 : (Nat → Nat × Nat) := fun i => qxj 7 19 0x189a9653264a04c9364b29928cd92ca0c49408f26b119022b15443284b282d99020b15366357e638d9901d99a3c01076054d98d5b99a3831e6e038d81012e202663466c5098ca1349a2e3285e638b8c71318e2b010560809a4d139942801c4e038980d928f380941352988a4dcd3209b64036c6c6d900eb1a9b63436c5468794031b1893518c6a558d0ab150c31e2666830c78698e0d0121c020380d068150c1e30066c064dc11958731f0e638098d81808840100605408100087380 i
def q1p0 := qom q1h2 35 (qr3 qg4 0x7800000000f01c000001fc00f800000f00ff800018000000008001ffc000000007fe000000003ff 0x74709831089834048480894961090c0600c0904018210000000002c301402000121242008120863 35) 9 q1e7
def qxm := q1le q1h2 qg4 9 1 q1e7
def qn5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585165574d20900c504020a24b1c63843d134c 6 i.val)
def q5m (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6da6585165574d20900c504020a24b1c63843d134c 6 i.val)
def qlx : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfff6d06d0, 0), (0x100100, 3), (0x20, 9), (0xb, 12), (0x4, 15)], [(0x800800, 3), (0x4000, 9), (0xb000, 12), (0x20000, 15)])], qn5, q5m)]
def q1av := q1na qlx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz8 : qyg q1h2 q1i9 36 q1av := qaj (by decide +kernel)
def q18n := qnl q1h2 q1i9 q13t (qcf q1i9 q1n4) 79 qxm q1av qza qvp q1p0
def qvv (token : Nat) : Bool :=
  let s := q16r qg4 9 1 token
  !qdb ql8 s.2.2.1 || q1eq q1h2 q1i9 q13t (qcf q1i9 q1n4) s ||
  q21q 79 qxm q1av qza 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qfj : q15e 0 64 qvv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qc5 : q15e 64 64 qvv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41 : q15e 128 64 qvv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6c : q15e 192 64 qvv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5h : q15e 256 64 qvv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3a : q15e 320 64 qvv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4h : q15e 384 64 qvv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94 : q15e 448 64 qvv = true := by decide +kernel
theorem q4b : q15e 0 512 qvv = true := (@qa9 0 256 256 qvv (@qa9 0 128 128 qvv (@qa9 0 64 64 qvv qfj qc5) (@qa9 128 64 64 qvv q41 q6c)) (@qa9 256 128 128 qvv (@qa9 256 64 64 qvv q5h q3a) (@qa9 384 64 64 qvv q4h q94)))
theorem q139 : qjg q1h2 q1i9 q13t (qcf q1i9 q1n4) ql8 (q21q 79 qxm q1av qza 0) qg4 9 1 = true := q4b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qws : q15e 0 16 q18n = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs8 : q15e 16 16 q18n = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqe : q15e 32 16 q18n = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqf : q15e 48 16 q18n = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs1 : q15e 64 15 q18n = true := by decide +kernel
theorem qlf : q15e 0 79 q18n = true := (@qa9 0 32 47 q18n (@qa9 0 16 16 q18n qws qs8) (@qa9 32 16 31 q18n qqe (@qa9 48 16 15 q18n qqf qs1)))
theorem qx4 : q15e 0 79 q18n = true := qlf
theorem q19h : q22p q1n4 := qof (qof (qof (qof (qof (qof (qof (qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1mo) q1jl) q1q2) q18f) q194) q170) q19k) q13c) q13i) q169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1a4 : q22h 1 q1h2 qg4 q1i9 10 := by
  apply qxp _ _ _ _ qz8 _ _ _ (qa6 (by decide) q1bg) q19h _ q139 qx4
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1n4, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1oy : Nat := 0x2db6db6d
abbrev q1mw : Nat := q22w &&& q1oy
abbrev qcw : List Nat := qa3 q1oy q231 [0, 1, 2, 3, 6, 8, 9, 11, 4]
def q1ju : (Nat × Nat × List Nat × Nat × Nat) := (1, q1oy, qcw, 10, q1mw)
def q1j1 : List (Nat × Nat × List Nat × Nat × Nat) := [q1di, q1fs]
def qz0 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 2, 8, 3, 15, 11, 17, 24, 26, 27, 29, 0, 12, 14, 20, 9, 21, 5, 23, 0, 0, 0, 0], rfl⟩
def qtn : (Nat × Nat) := (0x0, 0)
def qj9 := qa7 qcw []
def q15y : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1q8 : (Nat → Nat × Nat) := fun _ => (0,0)
def q1o7 := qom q1oy 0 (qr3 qcw 0x0 0x0 0) 9 q1q8
def qwz := q1le q1oy qcw 9 1 q1q8
def qpb : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q149 := q1na qpb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10e : qyg q1oy q1mw 36 q149 := qaj (by decide +kernel)
def q11s := qnl q1oy q1mw qz0 (qcf q1mw q1j1) 0 qwz q149 q15y qtn q1o7
def qt3 (token : Nat) : Bool :=
  let s := q16r qcw 9 1 token
  !qdb qj9 s.2.2.1 || q1eq q1oy q1mw qz0 (qcf q1mw q1j1) s ||
  q21q 0 qwz q149 q15y 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qfr : q15e 0 64 qt3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qak : q15e 64 64 qt3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4w : q15e 128 64 qt3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3z : q15e 192 64 qt3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q32 : q15e 256 64 qt3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9w : q15e 320 64 qt3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6n : q15e 384 64 qt3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q81 : q15e 448 64 qt3 = true := by decide +kernel
theorem q5y : q15e 0 512 qt3 = true := (@qa9 0 256 256 qt3 (@qa9 0 128 128 qt3 (@qa9 0 64 64 qt3 qfr qak) (@qa9 128 64 64 qt3 q4w q3z)) (@qa9 256 128 128 qt3 (@qa9 256 64 64 qt3 q32 q9w) (@qa9 384 64 64 qt3 q6n q81)))
theorem q13e : qjg q1oy q1mw qz0 (qcf q1mw q1j1) qj9 (q21q 0 qwz q149 q15y 0) qcw 9 1 = true := q5y
theorem qwv : q15e 0 0 q11s = true := rfl
theorem q197 : q22p q1j1 := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q162) q14j
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18q : q22h 1 q1oy qcw q1mw 10 := by
  apply qxp _ _ _ _ q10e _ _ _ (qa6 (by decide) q1j7) q197 _ q13e qwv
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1j1, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1cq : Nat := 0x2f02fbef
abbrev q1r4 : Nat := q22w &&& q1cq
abbrev qcp : List Nat := qa3 q1cq q231 [0, 1, 2, 6, 7, 8, 9, 11, 4]
def q1j9 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1cq, qcp, 9, q1r4)
def q1pl : List (Nat × Nat × List Nat × Nat × Nat) := [q1c7, q1ho, q1cf, q1s3, q1wl, q1je]
def q17u : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 2, 8, 3, 15, 11, 17, 24, 25, 26, 27, 0, 12, 1, 13, 14, 9, 5, 0, 0, 0, 0, 0], rfl⟩
def qtx : (Nat × Nat) := (0xa1d0486c1c1a048681a19008641c11060440a110703c1a0f0483c120b0282c1c080482012070480c0a030000c0002, 21)
def qh0 := qa7 qcp []
def q19a : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x143988020600710018400002883201 0x36505928133404998499312c802634b9a01cca0a68023321c9a8989f7882b936a1a0c4d01466e8333319910ca4265000e7 9 4 12 4 1 4
def q1fz : (Nat → Nat × Nat) := fun i => qxj 4 16 0x941c940c936133716409333132873321340532919352627232810e70 i
def q1rr := qom q1cq 21 (qr3 qcp 0x1f8000838c0203838c00c2180100000001f800003e00000f 0x80842280ce089080184000100195b1014067109087 21) 8 q1fz
def qum := q1le q1cq qcp 8 1 q1fz
def qor (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c6dd6585d65544d20900c504020a24b1c63843d134c 6 i.val)
def q2z (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c6dd6585d65544d20900c504020a24b1c63843d134c 6 i.val)
def qnb : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfdbfd06d0, 0), (0x4000100, 3), (0x20, 9), (0xb, 12), (0x4, 15)], [(0x20000800, 3), (0x4000, 9), (0xb000, 12), (0x20000, 15)])], qor, q2z)]
def q11w := q1na qnb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q173 : qyg q1cq q1r4 36 q11w := qaj (by decide +kernel)
def q126 := qnl q1cq q1r4 q17u (qcf q1r4 q1pl) 14 qum q11w q19a qtx q1rr
def qwh (token : Nat) : Bool :=
  let s := q16r qcp 8 1 token
  !qdb qh0 s.2.2.1 || q1eq q1cq q1r4 q17u (qcf q1r4 q1pl) s ||
  q21q 14 qum q11w q19a 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qff : q15e 0 64 qwh = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qav : q15e 64 64 qwh = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3j : q15e 128 64 qwh = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8y : q15e 192 64 qwh = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4j : q15e 256 64 qwh = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q76 : q15e 320 64 qwh = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8h : q15e 384 64 qwh = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q72 : q15e 448 64 qwh = true := by decide +kernel
theorem q8b : q15e 0 512 qwh = true := (@qa9 0 256 256 qwh (@qa9 0 128 128 qwh (@qa9 0 64 64 qwh qff qav) (@qa9 128 64 64 qwh q3j q8y)) (@qa9 256 128 128 qwh (@qa9 256 64 64 qwh q4j q76) (@qa9 384 64 64 qwh q8h q72)))
theorem q177 : qjg q1cq q1r4 q17u (qcf q1r4 q1pl) qh0 (q21q 14 qum q11w q19a 0) qcp 8 1 = true := q8b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwy : q15e 0 14 q126 = true := by decide +kernel
theorem qta : q15e 0 14 q126 = true := qwy
theorem qzl : q22p q1pl := qof (qof (qof (qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q168) q1k5) q1b3) q19x) q13m) q13c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18g : q22h 1 q1cq qcp q1r4 9 := by
  apply qxp _ _ _ _ q173 _ _ _ (qa6 (by decide) q1bj) qzl _ q177 qta
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1pl, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1rl : Nat := 0x2fbc0bef
abbrev q1l6 : Nat := q22w &&& q1rl
abbrev qex : List Nat := qa3 q1rl q231 [0, 1, 3, 6, 7, 8, 9, 11, 4]
def q1do : (Nat × Nat × List Nat × Nat × Nat) := (1, q1rl, qex, 9, q1l6)
def q1hu : List (Nat × Nat × List Nat × Nat × Nat) := [q1ki, q1py]
def q178 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 7, 19, 2, 8, 3, 11, 24, 25, 26, 27, 0, 1, 20, 9, 21, 5, 23, 0, 0, 0, 0, 0], rfl⟩
def qtc : (Nat × Nat) := (0x0, 0)
def qja := qa7 qex []
def q13z : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1qv : (Nat → Nat × Nat) := fun _ => (0,0)
def q1e0 := qom q1rl 0 (qr3 qex 0x0 0x0 0) 8 q1qv
def qxv := q1le q1rl qex 8 1 q1qv
def qps : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1ae := q1na qps
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q164 : qyg q1rl q1l6 36 q1ae := qaj (by decide +kernel)
def q176 := qnl q1rl q1l6 q178 (qcf q1l6 q1hu) 0 qxv q1ae q13z qtc q1e0
def qw8 (token : Nat) : Bool :=
  let s := q16r qex 8 1 token
  !qdb qja s.2.2.1 || q1eq q1rl q1l6 q178 (qcf q1l6 q1hu) s ||
  q21q 0 qxv q1ae q13z 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qfz : q15e 0 64 qw8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qab : q15e 64 64 qw8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4u : q15e 128 64 qw8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6u : q15e 192 64 qw8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8v : q15e 256 64 qw8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3e : q15e 320 64 qw8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9r : q15e 384 64 qw8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6y : q15e 448 64 qw8 = true := by decide +kernel
theorem q9g : q15e 0 512 qw8 = true := (@qa9 0 256 256 qw8 (@qa9 0 128 128 qw8 (@qa9 0 64 64 qw8 qfz qab) (@qa9 128 64 64 qw8 q4u q6u)) (@qa9 256 128 128 qw8 (@qa9 256 64 64 qw8 q8v q3e) (@qa9 384 64 64 qw8 q9r q6y)))
theorem q16a : qjg q1rl q1l6 q178 (qcf q1l6 q1hu) qja (q21q 0 qxv q1ae q13z 0) qex 8 1 = true := q9g
theorem qv3 : q15e 0 0 q176 = true := rfl
theorem q183 : q22p q1hu := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1ax) q13s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q196 : q22h 1 q1rl qex q1l6 9 := by
  apply qxp _ _ _ _ q164 _ _ _ (qa6 (by decide) q1oj) q183 _ q16a qv3
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1hu, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1pz : Nat := 0x2fbefbc0
abbrev q1bl : Nat := q22w &&& q1pz
abbrev qfw : List Nat := qa3 q1pz q231 [1, 2, 3, 6, 7, 8, 9, 11, 4]
def q1md : (Nat × Nat × List Nat × Nat × Nat) := (1, q1pz, qfw, 9, q1bl)
def q1qt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c6dd6585165574d240a1440c220124b1c63803d134c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q167 : q22h 1 q1pz qfw q1bl 9 := by
  apply q7 q1qt q196
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1ck : Nat := 0x35d75d75
abbrev q1mu : Nat := q22w &&& q1ck
abbrev qd2 : List Nat := qa3 q1ck q231 [0, 1, 2, 3, 6, 8, 10, 11, 4]
def q1dp : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ck, qd2, 9, q1mu)
def q1kq : List (Nat × Nat × List Nat × Nat × Nat) := [q1hr, q1gc, q1p5, q1ml, q1k8]
def q17b : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 2, 8, 11, 17, 24, 26, 29, 6, 6, 6, 0, 12, 14, 20, 4, 10, 16, 22, 5, 23, 28, 0], rfl⟩
def qtg : (Nat × Nat) := (0xe0742e1d02874381a07068001a0e06018180b8482c120a0481812000482011070441811028442808000183802070080a02020080002, 24)
def qjm := qa7 qd2 []
def q17w : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x9429210000008a40007c70000007630007220007016844520000004210003e226c2221e20000001a20000001620a6005 0x5c3341c034776403cc4c1c6343b3341b03439c4117935196367631e7131c560425104017c403634016040320281401012010313343331c13040110343df4e3ef4d9ec429dc411e9421d9417a642786407562a706285534e5034c5a342583401a0421804015036100340d9402b31e0b0422ec432cc428cc414e9436c9424c9410e937ac9360c9356a62a4a3420a036a364c0304ca53340503406334050340362b0203608937a4642a16400734204042010400f0fd200ed400dd090bd0007d 12 5 12 5 3 5
def q1fp : (Nat → Nat × Nat) := fun i => qxj 5 17 0x4a1425060c69b034d821418db20810c40b020580da002140408808480d2206900fd049baa501b26aa042581b282f4126e1342099a140d0a084162b101b0810020fa0 i
def q1gm := qom q1ck 24 (qr3 qd2 0xff0000e007800000001c005f03f82000f80000078000006000001f 0x92001060808492441208224805192140e0400917080000002408a7 24) 8 q1fp
def qwp := q1le q1ck qd2 8 1 q1fp
def qmu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de61c6da65d31054e4d14963d435718a2481cb0040c2045 6 i.val)
def q42 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de61c6da65d31054e4d14963d435718a2481cb0040c2045 6 i.val)
def qlm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c6dd6585165574d20843c534020a24b1c63900d104c 6 i.val)
def q9s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c6dd6585165574d20843c534020a24b1c63900d104c 6 i.val)
def qo1 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c6d865d39054c4d10843c034520a2461cb5160d2057 6 i.val)
def q7u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de61c6dd65a0045454c24963d735418a24b1c83100d104e 6 i.val)
def qp5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de61c6dd65a0045454c24963d735418a24b1c83100d104e 6 i.val)
def q6r (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c6d865d39054c4d10843c034520a2461cb5160d2057 6 i.val)
def qm0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6d865a1445404c24503cc34e2ca2461c85d60d2054 6 i.val)
def q5d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de75c6d865a1445404c24503cc34e2ca2461c85d60d2054 6 i.val)
def qoc : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfde28a79e, 0), (0x20000, 1), (0x1000041, 5), (0x14000, 6), (0x1000, 11)], [(0x40000, 1), (0x20000820, 5), (0x500000, 6), (0x800000, 11)])], qmu, q42), ([([(0xfdb6ca6ca, 0), (0x4100100, 3), (0x20, 9), (0x11, 12), (0x4, 15)], [(0x20800800, 3), (0x4000, 9), (0x11000, 12), (0x20000, 15)])], qlm, q9s), ([([(0xfda28a68a, 0), (0x20000, 1), (0x1000040, 2), (0x4000100, 3), (0x10000, 6), (0x20, 7), (0x1000, 8), (0x4000, 9), (0x10, 12), (0x1, 14), (0x4, 15)], [(0x20000800, 5), (0x100000, 15), (0x40000, 16), (0x400000, 18), (0x800000, 23)])], qo1, q7u), ([([(0xfda28a68a, 0), (0x1000040, 5), (0x20, 15), (0x4, 16), (0x10, 18), (0x1, 23)], [(0x40000, 1), (0x4000100, 2), (0x20000800, 3), (0x400000, 6), (0x1000, 7), (0x100000, 8), (0x800000, 9), (0x10000, 12), (0x4000, 14), (0x20000, 15)])], qp5, q6r), ([([(0xffa2bae8a, 0), (0x1001040, 2), (0x4, 16), (0x30, 18), (0x1, 20)], [(0x4004100, 2), (0x40000, 16), (0xc00000, 18), (0x100000, 20)])], qm0, q5d)]
def qz3 := q1na qoc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17x : qyg q1ck q1mu 36 qz3 := qaj (by decide +kernel)
def q12d := qnl q1ck q1mu q17b (qcf q1mu q1kq) 31 qwp qz3 q17w qtg q1gm
def qyf (token : Nat) : Bool :=
  let s := q16r qd2 8 1 token
  !qdb qjm s.2.2.1 || q1eq q1ck q1mu q17b (qcf q1mu q1kq) s ||
  q21q 31 qwp qz3 q17w 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgk : q15e 0 64 qyf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qag : q15e 64 64 qyf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q49 : q15e 128 64 qyf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5l : q15e 192 64 qyf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9k : q15e 256 64 qyf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6f : q15e 320 64 qyf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8a : q15e 384 64 qyf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6p : q15e 448 64 qyf = true := by decide +kernel
theorem q9v : q15e 0 512 qyf = true := (@qa9 0 256 256 qyf (@qa9 0 128 128 qyf (@qa9 0 64 64 qyf qgk qag) (@qa9 128 64 64 qyf q49 q5l)) (@qa9 256 128 128 qyf (@qa9 256 64 64 qyf q9k q6f) (@qa9 384 64 64 qyf q8a q6p)))
theorem q17d : qjg q1ck q1mu q17b (qcf q1mu q1kq) qjm (q21q 31 qwp qz3 q17w 0) qd2 8 1 = true := q9v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyt : q15e 0 16 q12d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrz : q15e 16 15 q12d = true := by decide +kernel
theorem qoa : q15e 0 31 q12d = true := (@qa9 0 16 15 q12d qyt qrz)
theorem qtk : q15e 0 31 q12d = true := qoa
theorem q11h : q22p q1kq := qof (qof (qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q13h) qzu) q15c) q16i) qz6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14o : q22h 1 q1ck qd2 q1mu 9 := by
  apply qxp _ _ _ _ q17x _ _ _ (qa6 (by decide) q1bz) q11h _ q17d qtk
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1kq, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1dx : Nat := 0x3df7d03d
abbrev q1eg : Nat := q22w &&& q1dx
abbrev qg6 : List Nat := qa3 q1dx q231 [0, 2, 3, 6, 8, 9, 10, 11, 4]
def q1bb : (Nat × Nat × List Nat × Nat × Nat) := (1, q1dx, qg6, 9, q1eg)
def q1rb : List (Nat × Nat × List Nat × Nat × Nat) := [q1g5, q1gc]
def q1a7 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18, 2, 3, 15, 17, 24, 26, 27, 29, 18, 18, 18, 0, 12, 14, 20, 21, 4, 16, 22, 5, 23, 28, 0], rfl⟩
def qsq : (Nat × Nat) := (0x0, 0)
def qij := qa7 qg6 []
def q11j : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1hl : (Nat → Nat × Nat) := fun _ => (0,0)
def q1oa := qom q1dx 0 (qr3 qg6 0x0 0x0 0) 8 q1hl
def qx0 := q1le q1dx qg6 8 1 q1hl
def qmd : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1ad := q1na qmd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16m : qyg q1dx q1eg 36 q1ad := qaj (by decide +kernel)
def q14r := qnl q1dx q1eg q1a7 (qcf q1eg q1rb) 0 qx0 q1ad q11j qsq q1oa
def qxl (token : Nat) : Bool :=
  let s := q16r qg6 8 1 token
  !qdb qij s.2.2.1 || q1eq q1dx q1eg q1a7 (qcf q1eg q1rb) s ||
  q21q 0 qx0 q1ad q11j 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcx : q15e 0 64 qxl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qaf : q15e 64 64 qxl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8n : q15e 128 64 qxl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q71 : q15e 192 64 qxl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61 : q15e 256 64 qxl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7r : q15e 320 64 qxl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q47 : q15e 384 64 qxl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q86 : q15e 448 64 qxl = true := by decide +kernel
theorem q7v : q15e 0 512 qxl = true := (@qa9 0 256 256 qxl (@qa9 0 128 128 qxl (@qa9 0 64 64 qxl qcx qaf) (@qa9 128 64 64 qxl q8n q71)) (@qa9 256 128 128 qxl (@qa9 256 64 64 qxl q61 q7r) (@qa9 384 64 64 qxl q47 q86)))
theorem q17a : qjg q1dx q1eg q1a7 (qcf q1eg q1rb) qij (q21q 0 qx0 q1ad q11j 0) qg6 8 1 = true := q7v
theorem qvl : q15e 0 0 q14r = true := rfl
theorem q1ab : q22p q1rb := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q16i) q11l
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q161 : q22h 1 q1dx qg6 q1eg 9 := by
  apply qxp _ _ _ _ q16m _ _ _ (qa6 (by decide) q1f6) q1ab _ q17a qvl
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1rb, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1li : Nat := 0x75d75d740
abbrev q1hi : Nat := q22w &&& q1li
abbrev qev : List Nat := qa3 q1li q231 [1, 2, 3, 4, 6, 8, 9, 10, 5]
def q1n9 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1li, qev, 9, q1hi)
def q1p4 : List (Nat × Nat × List Nat × Nat × Nat) := [q1fd, q1g7, q1qd, q1zc, q1vg]
def q16t : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 24, 8, 26, 15, 27, 33, 6, 6, 6, 6, 12, 14, 20, 9, 21, 10, 16, 22, 28, 30, 32, 34], rfl⟩
def qsr : (Nat × Nat) := (0x1108440210f0842a2104884381b0a86c121b10068381a0b0682a1a0a0683c180e0603c120b0482812100202a080a02014080f0181406, 24)
def qjz := qa7 qev []
def q1an : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x88602000007c40070da2001820015300141000000011300000000e307401 0x113284ccd070104cd011336380d4c01128074601038cd0301030cd0a31d08040a62820c7470401807043150c100201c624d9793559909534150cd9233540cd0f31d34104b01d2404c501204044007d 10 4 12 5 1 4
def q1lf : (Nat → Nat × Nat) := fun i => qxj 5 17 0x126c19350b2104d04266c1340999a84cda2668131d099a381042668c01d0b142804c263a6040300e18048262a2040100e0804420fa0 i
def q1ej := qom q1li 24 (qr3 qev 0xf80000000000ff000000f83c0007c307fe000001c000000000003f 0xe085228462851b10104088682005020442001238d8000000090005 24) 8 q1lf
def qtq := q1le q1li qev 8 1 q1lf
def qma : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1af := q1na qma
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16n : qyg q1li q1hi 36 q1af := qaj (by decide +kernel)
def q18k := qnl q1li q1hi q16t (qcf q1hi q1p4) 25 qtq q1af q1an qsr q1ej
def qsn (token : Nat) : Bool :=
  let s := q16r qev 8 1 token
  !qdb qjz s.2.2.1 || q1eq q1li q1hi q16t (qcf q1hi q1p4) s ||
  q21q 25 qtq q1af q1an 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qg2 : q15e 0 64 qsn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qad : q15e 64 64 qsn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8m : q15e 128 64 qsn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5w : q15e 192 64 qsn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q97 : q15e 256 64 qsn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7x : q15e 320 64 qsn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q73 : q15e 384 64 qsn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9h : q15e 448 64 qsn = true := by decide +kernel
theorem q35 : q15e 0 512 qsn = true := (@qa9 0 256 256 qsn (@qa9 0 128 128 qsn (@qa9 0 64 64 qsn qg2 qad) (@qa9 128 64 64 qsn q8m q5w)) (@qa9 256 128 128 qsn (@qa9 256 64 64 qsn q97 q7x) (@qa9 384 64 64 qsn q73 q9h)))
theorem q19s : qjg q1li q1hi q16t (qcf q1hi q1p4) qjz (q21q 25 qtq q1af q1an 0) qev 8 1 = true := q35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx5 : q15e 0 16 q18k = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr0 : q15e 16 9 q18k = true := by decide +kernel
theorem qoe : q15e 0 25 q18k = true := (@qa9 0 16 9 q18k qx5 qr0)
theorem qyv : q15e 0 25 q18k = true := qoe
theorem q15i : q22p q1p4 := qof (qof (qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1db) q1ih) q17l) q155) qzo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10h : q22h 1 q1li qev q1hi 9 := by
  apply qxp _ _ _ _ q16n _ _ _ (qa6 (by decide) q1ga) q15i _ q19s qyv
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1p4, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1n8 : Nat := 0xb40b6db6d
abbrev q1la : Nat := q22w &&& q1n8
abbrev qd4 : List Nat := qa3 q1n8 q231 [0, 1, 2, 3, 6, 8, 9, 11, 5]
def q1om : (Nat × Nat × List Nat × Nat × Nat) := (1, q1n8, qd4, 10, q1la)
def q1f2 : List (Nat × Nat × List Nat × Nat × Nat) := [q1c0, q1k1, q1hg]
def q11n : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 2, 8, 3, 15, 11, 17, 33, 6, 6, 6, 0, 12, 14, 20, 9, 21, 5, 23, 30, 32, 35, 0], rfl⟩
def qyp : (Nat × Nat) := (0x0, 0)
def qiu := qa7 qd4 []
def q12l : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1ob : (Nat → Nat × Nat) := fun _ => (0,0)
def q1dt := qom q1n8 0 (qr3 qd4 0x0 0x0 0) 9 q1ob
def qua := q1le q1n8 qd4 9 1 q1ob
def qpf : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q135 := q1na qpf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qze : qyg q1n8 q1la 36 q135 := qaj (by decide +kernel)
def q16c := qnl q1n8 q1la q11n (qcf q1la q1f2) 0 qua q135 q12l qyp q1dt
def qw3 (token : Nat) : Bool :=
  let s := q16r qd4 9 1 token
  !qdb qiu s.2.2.1 || q1eq q1n8 q1la q11n (qcf q1la q1f2) s ||
  q21q 0 qua q135 q12l 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qdq : q15e 0 64 qw3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qby : q15e 64 64 qw3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7i : q15e 128 64 qw3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7z : q15e 192 64 qw3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3i : q15e 256 64 qw3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8f : q15e 320 64 qw3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q88 : q15e 384 64 qw3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6x : q15e 448 64 qw3 = true := by decide +kernel
theorem q7h : q15e 0 512 qw3 = true := (@qa9 0 256 256 qw3 (@qa9 0 128 128 qw3 (@qa9 0 64 64 qw3 qdq qby) (@qa9 128 64 64 qw3 q7i q7z)) (@qa9 256 128 128 qw3 (@qa9 256 64 64 qw3 q3i q8f) (@qa9 384 64 64 qw3 q88 q6x)))
theorem q12w : qjg q1n8 q1la q11n (qcf q1la q1f2) qiu (q21q 0 qua q135 q12l 0) qd4 9 1 = true := q7h
theorem qvo : q15e 0 0 q16c = true := rfl
theorem q16p : q22p q1f2 := qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q186) q17p) q169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q144 : q22h 1 q1n8 qd4 q1la 10 := by
  apply qxp _ _ _ _ qze _ _ _ (qa6 (by decide) q1hc) q16p _ q12w qvo
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1f2, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q1po : Nat := 0xb6db6d02d
abbrev q1lv : Nat := q22w &&& q1po
abbrev qeu : List Nat := qa3 q1po q231 [0, 2, 3, 4, 6, 8, 9, 11, 5]
def q1dk : (Nat × Nat × List Nat × Nat × Nat) := (1, q1po, qeu, 9, q1lv)
def q1rs : List (Nat × Nat × List Nat × Nat × Nat) := [q1g5, q1ld]
def q14h : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18, 24, 2, 26, 3, 15, 27, 17, 29, 33, 18, 18, 0, 12, 14, 20, 21, 5, 23, 30, 32, 35, 0, 0], rfl⟩
def qxy : (Nat × Nat) := (0x0, 0)
def qld := qa7 qeu []
def q1b0 : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1m2 : (Nat → Nat × Nat) := fun _ => (0,0)
def q1r7 := qom q1po 0 (qr3 qeu 0x0 0x0 0) 8 q1m2
def qu2 := q1le q1po qeu 8 1 q1m2
def qn3 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q11z := q1na qn3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18a : qyg q1po q1lv 36 q11z := qaj (by decide +kernel)
def q172 := qnl q1po q1lv q14h (qcf q1lv q1rs) 0 qu2 q11z q1b0 qxy q1r7
def qx6 (token : Nat) : Bool :=
  let s := q16r qeu 8 1 token
  !qdb qld s.2.2.1 || q1eq q1po q1lv q14h (qcf q1lv q1rs) s ||
  q21q 0 qu2 q11z q1b0 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcm : q15e 0 64 qx6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbj : q15e 64 64 qx6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9m : q15e 128 64 qx6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q79 : q15e 192 64 qx6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7p : q15e 256 64 qx6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6l : q15e 320 64 qx6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4g : q15e 384 64 qx6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5v : q15e 448 64 qx6 = true := by decide +kernel
theorem q60 : q15e 0 512 qx6 = true := (@qa9 0 256 256 qx6 (@qa9 0 128 128 qx6 (@qa9 0 64 64 qx6 qcm qbj) (@qa9 128 64 64 qx6 q9m q79)) (@qa9 256 128 128 qx6 (@qa9 256 64 64 qx6 q7p q6l) (@qa9 384 64 64 qx6 q4g q5v)))
theorem q13k : qjg q1po q1lv q14h (qcf q1lv q1rs) qld (q21q 0 qu2 q11z q1b0 0) qeu 8 1 = true := q60
theorem qv2 : q15e 0 0 q172 = true := rfl
theorem q11q : q22p q1rs := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q174) q11l
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q106 : q22h 1 q1po qeu q1lv 9 := by
  apply qxp _ _ _ _ q18a _ _ _ (qa6 (by decide) q1ll) q11q _ q13k qv2
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1rs, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1jp : Nat := 0xbc0bef02f
abbrev q1eu : Nat := q22w &&& q1jp
abbrev qd3 : List Nat := qa3 q1jp q231 [0, 2, 3, 6, 7, 8, 9, 11, 5]
def q1mc : (Nat × Nat × List Nat × Nat × Nat) := (1, q1jp, qd3, 9, q1eu)
def q1n6 : List (Nat × Nat × List Nat × Nat × Nat) := [q1kc, q1kd, q1dq]
def q10w : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18, 19, 2, 3, 15, 17, 33, 18, 18, 18, 18, 18, 0, 12, 1, 13, 14, 20, 21, 5, 23, 30, 31, 32], rfl⟩
def qwe : (Nat × Nat) := (0x0, 0)
def qj3 := qa7 qd3 []
def q18b : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1r3 : (Nat → Nat × Nat) := fun _ => (0,0)
def q1hp := qom q1jp 0 (qr3 qd3 0x0 0x0 0) 8 q1r3
def qtm := q1le q1jp qd3 8 1 q1r3
def qlq : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q14z := q1na qlq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18s : qyg q1jp q1eu 36 q14z := qaj (by decide +kernel)
def qzd := qnl q1jp q1eu q10w (qcf q1eu q1n6) 0 qtm q14z q18b qwe q1hp
def qt1 (token : Nat) : Bool :=
  let s := q16r qd3 8 1 token
  !qdb qj3 s.2.2.1 || q1eq q1jp q1eu q10w (qcf q1eu q1n6) s ||
  q21q 0 qtm q14z q18b 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qea : q15e 0 64 qt1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qce : q15e 64 64 qt1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67 : q15e 128 64 qt1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4o : q15e 192 64 qt1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8u : q15e 256 64 qt1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63 : q15e 320 64 qt1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7l : q15e 384 64 qt1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5u : q15e 448 64 qt1 = true := by decide +kernel
theorem q3x : q15e 0 512 qt1 = true := (@qa9 0 256 256 qt1 (@qa9 0 128 128 qt1 (@qa9 0 64 64 qt1 qea qce) (@qa9 128 64 64 qt1 q67 q4o)) (@qa9 256 128 128 qt1 (@qa9 256 64 64 qt1 q8u q63) (@qa9 384 64 64 qt1 q7l q5u)))
theorem q10d : qjg q1jp q1eu q10w (qcf q1eu q1n6) qj3 (q21q 0 qtm q14z q18b 0) qd3 8 1 = true := q3x
theorem qvb : q15e 0 0 qzd = true := rfl
theorem q14l : q22p q1n6 := qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q15d) q15j) q10m
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzv : q22h 1 q1jp qd3 q1eu 9 := by
  apply qxp _ _ _ _ q18s _ _ _ (qa6 (by decide) q1rd) q14l _ q10d qvb
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1n6, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q1fm : Nat := 0xe79e40e79
abbrev q1gy : Nat := q22w &&& q1fm
abbrev qd7 : List Nat := qa3 q1fm q231 [0, 1, 3, 4, 6, 9, 10, 11, 5]
def q1k9 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1fm, qd7, 9, q1gy)
def q1bp (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8228637de69c6dd6585165574d24440c54003ca24b38634c207081 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11i : q22h 1 q1fm qd7 q1gy 9 := by
  apply q7 q1bp q10h
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1b1 : Nat := 0x2fbefbef
abbrev q1ey : Nat := q22w &&& q1b1
abbrev qfk : List Nat := qa3 q1b1 q231 [0, 1, 2, 3, 6, 7, 8, 9, 11, 4]
def q1ra : (Nat × Nat × List Nat × Nat × Nat) := (1, q1b1, qfk, 11, q1ey)
def q1of : List (Nat × Nat × List Nat × Nat × Nat) := [q1kv, q1ju, q1gt, q1j9, q1do, q1md, q1ig]
def q163 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 7, 19, 2, 8, 3, 15, 11, 17, 24, 25, 0, 12, 1, 13, 14, 20, 9, 21, 5, 23, 0, 0], rfl⟩
def qsk : (Nat × Nat) := (0x2e1d028742a1b0486c281a070681a19008642e130a84c28130684c0213070441811028441c0f0603c120f0b82c120b0282c12080481c0a030000c0002, 27)
def ql4 := qa7 qfk []
def q17i : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x3300a4601 0x5c4d4c4ca34c2c41bf4d3c42934c133401cf 7 3 12 3 1 3
def q1gj : (Nat → Nat × Nat) := fun i => qxj 3 15 0x31366264c4238828cd08e78 i
def q1gq := qom q1b1 27 (qr3 qfk 0x3fc000060038e03000e0c18000440fe004000000000f8000000fc0000007c0000007 0x60408a430402b018490000c60000001203a8e01000c2d8004000ac2084827 27) 10 q1gj
def qt8 := q1le q1b1 qfk 10 1 q1gj
def qq0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c6dd6585165574d20900c504020a24b1c63843d134c 6 i.val)
def q8o (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c6dd6585165574d20900c504020a24b1c63843d134c 6 i.val)
def qlp : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfdb6d06d0, 0), (0x4100100, 3), (0x20, 9), (0xb, 12), (0x4, 15)], [(0x20800800, 3), (0x4000, 9), (0xb000, 12), (0x20000, 15)])], qq0, q8o)]
def q120 := q1na qlp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q199 : qyg q1b1 q1ey 36 q120 := qaj (by decide +kernel)
def q151 := qnl q1b1 q1ey q163 (qcf q1ey q1of) 6 qt8 q120 q17i qsk q1gq
def qu6 (token : Nat) : Bool :=
  let s := q16r qfk 10 1 token
  !qdb ql4 s.2.2.1 || q1eq q1b1 q1ey q163 (qcf q1ey q1of) s ||
  q21q 6 qt8 q120 q17i 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qg5 : q15e 0 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qax : q15e 64 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3u : q15e 128 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40 : q15e 192 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7w : q15e 256 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64 : q15e 320 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9u : q15e 384 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36 : q15e 448 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5e : q15e 512 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7j : q15e 576 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9x : q15e 640 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7s : q15e 704 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8s : q15e 768 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8c : q15e 832 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4y : q15e 896 64 qu6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93 : q15e 960 64 qu6 = true := by decide +kernel
theorem q5j : q15e 0 1024 qu6 = true := (@qa9 0 512 512 qu6 (@qa9 0 256 256 qu6 (@qa9 0 128 128 qu6 (@qa9 0 64 64 qu6 qg5 qax) (@qa9 128 64 64 qu6 q3u q40)) (@qa9 256 128 128 qu6 (@qa9 256 64 64 qu6 q7w q64) (@qa9 384 64 64 qu6 q9u q36))) (@qa9 512 256 256 qu6 (@qa9 512 128 128 qu6 (@qa9 512 64 64 qu6 q5e q7j) (@qa9 640 64 64 qu6 q9x q7s)) (@qa9 768 128 128 qu6 (@qa9 768 64 64 qu6 q8s q8c) (@qa9 896 64 64 qu6 q4y q93))))
theorem q15v : qjg q1b1 q1ey q163 (qcf q1ey q1of) ql4 (q21q 6 qt8 q120 q17i 0) qfk 10 1 = true := q5j
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quk : q15e 0 6 q151 = true := by decide +kernel
theorem qtr : q15e 0 6 q151 = true := quk
theorem q17v : q22p q1of := qof (qof (qof (qof (qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q179) q167) q196) q18g) q10x) q18q) q1a4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12e : q22h 1 q1b1 qfk q1ey 11 := by
  apply qxp _ _ _ _ q199 _ _ _ (qa6 (by decide) q1l4) q17v _ q15v qtr
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1of, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1ht : Nat := 0x3df7df7d
abbrev q1cn : Nat := q22w &&& q1ht
abbrev qe9 : List Nat := qa3 q1ht q231 [0, 1, 2, 3, 6, 8, 9, 10, 11, 4]
def q1mr : (Nat × Nat × List Nat × Nat × Nat) := (1, q1ht, qe9, 11, q1cn)
def q1kr : List (Nat × Nat × List Nat × Nat × Nat) := [q1ju, q1c0, q1dp, q1bb, q1fd, q1rj, q1ff, q1y8, q1xz]
def q14k : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 2, 8, 3, 15, 11, 17, 24, 26, 27, 29, 0, 12, 14, 20, 9, 21, 4, 10, 16, 22, 5, 23], rfl⟩
def quq : (Nat × Nat) := (0x381d0b8740a1d00074381b0a86c121b0e068281a07068181a0e06018180486000180b8482c120a84828120704818120284800120b84420110704418110284400110a83c280f0803c1c0f0603c120f0b82c2a0b0502c120b0282c000b0a8202808070201808050201806050181206000182e030a80c12030200c00030b8082802070081802020080002, 61)
def qhz := qa7 qe9 []
def q1a2 : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x9028f18b48a10008918720000000008437c80007b17927817717610007517327126a76826356126015f15965545410005134c54a24914453f53e13b33a10003643330003212e42c20002b10002a12732610000002512231c61481220000000f30e10000000b3065006 0xbd6283d0283c028bf334bb3283f04c3b0284003440028413343f0403d6403c6343b040c39584494c43940be640ba6344234c3e0583a03438940b7c4137936366403101c323283233533641313283463430028ab94c2d9402b9349f63427340223281f04c9e6281e0402d958a994c299349d6341d04c263341c040253341b0402b9582a94c2994024340213281a04ca6640266289532815040140342664c25640130402764da46412462990328100408f3280f0400e04022658a164c216348b3340b04c1e6341c62819328150340f01c1831c1e64c1b62817328140281c64c1b634130340e01c18328120280d010183401934117329110280c0121431c1201c1434012035153411331d1101c0d01c0d0400f34c0e3280c0281f64d1d6351a62916328100340b01e2e959a894d2c941289358a634233402032a0a04c86c5806c4007c5806c4c033340232883958039400262885c5908c4d05c4104936013363937faf37e3537d2f37b093770017f 12 4 12 7 1 4
def q1bf : (Nat → Nat × Nat) := fun i => qxj 7 19 0x4a63a94074698e8cd1f814400407e0b0e9901db1a3b04076068e8dfc04a0389366ec80d8df4031a306416266ac8ca188143037b012b22a5616ca08a95853298a65014c9a8a64d48c98959012b14a434014cb0858d109950a64d16c98798d45b261b63436c522cd04b9a0183292e6502cd0489a01431d2206a48070881a0b34c186503010068140c01e1609828ddc062681c580d8981b1040c9b0194004c5008cd808bf80 i
def q1mb := qom q1ht 61 (qr3 qe9 0x3fff800000000001e00003f03f0000000000000000000007000003f0001f000780000001f007e003ffc0000078000001fe000000000000000fff0000000000000007fff0000000000000007ff 0x2244000000000000c0020a2022004208910808104050410302200215204c000300c10a00c00302054145081148454481e106186031800340c70e00d003008100000981620060040c3003008c3 61) 10 q1bf
def qu5 := q1le q1ht qe9 10 1 q1bf
def qm3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c6dd6585165574d20840c534020a24b1c63903d104c 6 i.val)
def q4f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e28607de69c6dd6585165574d20840c534020a24b1c63903d104c 6 i.val)
def qpv : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfdb6c26c2, 0), (0x4100100, 3), (0x20, 9), (0x19, 12), (0x4, 15)], [(0x20800800, 3), (0x4000, 9), (0x19000, 12), (0x20000, 15)])], qm3, q4f)]
def q152 := q1na qpv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16h : qyg q1ht q1cn 36 q152 := qaj (by decide +kernel)
def q18z := qnl q1ht q1cn q14k (qcf q1cn q1kr) 69 qu5 q152 q1a2 quq q1mb
def qwo (token : Nat) : Bool :=
  let s := q16r qe9 10 1 token
  !qdb qhz s.2.2.1 || q1eq q1ht q1cn q14k (qcf q1cn q1kr) s ||
  q21q 69 qu5 q152 q1a2 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qez : q15e 0 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qc1 : q15e 64 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3m : q15e 128 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q54 : q15e 192 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9e : q15e 256 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8p : q15e 320 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6g : q15e 384 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8w : q15e 448 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6d : q15e 512 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7m : q15e 576 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5q : q15e 640 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q53 : q15e 704 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58 : q15e 768 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6t : q15e 832 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3g : q15e 896 64 qwo = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q44 : q15e 960 64 qwo = true := by decide +kernel
theorem q9d : q15e 0 1024 qwo = true := (@qa9 0 512 512 qwo (@qa9 0 256 256 qwo (@qa9 0 128 128 qwo (@qa9 0 64 64 qwo qez qc1) (@qa9 128 64 64 qwo q3m q54)) (@qa9 256 128 128 qwo (@qa9 256 64 64 qwo q9e q8p) (@qa9 384 64 64 qwo q6g q8w))) (@qa9 512 256 256 qwo (@qa9 512 128 128 qwo (@qa9 512 64 64 qwo q6d q7m) (@qa9 640 64 64 qwo q5q q53)) (@qa9 768 128 128 qwo (@qa9 768 64 64 qwo q58 q6t) (@qa9 896 64 64 qwo q3g q44))))
theorem q129 : qjg q1ht q1cn q14k (qcf q1cn q1kr) qhz (q21q 69 qu5 q152 q1a2 0) qe9 10 1 = true := q9d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt2 : q15e 0 16 q18z = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr9 : q15e 16 16 q18z = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsa : q15e 32 16 q18z = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrb : q15e 48 16 q18z = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqj : q15e 64 5 q18z = true := by decide +kernel
theorem qq2 : q15e 0 69 q18z = true := (@qa9 0 32 37 q18z (@qa9 0 16 16 q18z qt2 qr9) (@qa9 32 16 21 q18z qsa (@qa9 48 16 5 q18z qrb qqj)))
theorem qte : q15e 0 69 q18z = true := qq2
theorem q17z : q22p q1kr := qof (qof (qof (qof (qof (qof (qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1px) q1ly) q103) q108) qzo) q161) q14o) q169) q18q
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19l : q22h 1 q1ht qe9 q1cn 11 := by
  apply qxp _ _ _ _ q16h _ _ _ (qa6 (by decide) q1l8) q17z _ q129 qte
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1kr, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1k4 : Nat := 0xbc0befbef
abbrev q1lj : Nat := q22w &&& q1k4
abbrev qey : List Nat := qa3 q1k4 q231 [0, 1, 2, 3, 6, 7, 8, 9, 11, 5]
def q1oc : (Nat × Nat × List Nat × Nat × Nat) := (1, q1k4, qey, 11, q1lj)
def q1ea : List (Nat × Nat × List Nat × Nat × Nat) := [q1kv, q1om, q1mc, q1hw, q1jd, q1c7, q1nn, q1i0, q1df, q1m8, q1yy, q1sw, q20g, q1vb]
def q15k : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 7, 19, 2, 8, 3, 15, 11, 17, 33, 6, 0, 12, 1, 13, 14, 20, 9, 21, 5, 23, 30, 31], rfl⟩
def qxo : (Nat × Nat) := (0x4621100842a210708412210f84c2e130a84c28130684c0213118442e11070441a11028442a0f0a03c1c0f0603c120f1182c2e0b0482c0a0b100202808048203e070481c2e030a80c12030280c00031180840020a0081c02028080202, 41)
def qhv := qa7 qey []
def q15t : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0xf21ee4e95ddcdb2d47d22cc6cb1c56bc9b93b81af9ae1ad1aa3a91a54000a41a31000a2197b9520009230009118c582a7f37a57737527417040006f16e16776520006416315f45e15955815445310000005120005010000004e24d10004c14394214110000004013b52fc2a52820002442312122011e20001d11b21830001710001610001511140b601a001 0x35034b8640b76343804c37034b36349362a5532a330401302a5bf4d5ac4d59c4c57935ba640b96369462a5432a4e04c36036320341102a533284a04cd7f5857c40b1640c96345232849058310408831c0801c55c4c536348931c4204c1b0340701c41040d3c4c539349a334c03284004c1a034d4f4d54c425264296342bd3348231c3d04c160420201c4f934a3334c7328a43284f94238941339404c6424a629a9334a832a8e31e4201ec53289e3284c62a9d32ac431c4101c4a9349f334463284001c249403f0101e935c793729935486374762ba962ac5337c43364632b4531f4431e3e012413288401041628980283f01c3f02a4293640336970363e0288301050c433ac414e9364d6434b642496379c336433288d31e3d01e34934ac3342a3283893633934a5336a03342932837934ae3342832827334a63282633438c4c3794c253402e328223342132835c413494133940203343032a9031e1b01e1f3281a01c30628a6640a5c4cae94c256402e628a2640ac941a09402c6362063419012226282762a24629216281e31e266282794026640249402263521634180101ec402ac4129c40289412562a23629206281f3291d31e17012860101801c180281b9341a3341903417028850103bf4d3af4c39c4d3693632934316352f3422d3362b3341c3288f31e1601e13c40103400e3348b31c0901c0c31c0801c13c4c1293c0b31c0701c0601010c4c05010040100ec41030100c9408bc410b93608934060340402808940069400493509c4107936050360302814f4d11c420f3420d3340a31c0201cd8f4d58c425694395642bc6348162a5132a3c04c150420102a001cf 12 4 12 7 1 4
def q1d9 : (Nat → Nat × Nat) := fun i => qxj 7 19 0xf4db389b67132ce2101c40af28607132ae2152934a6c8548ca80e21bd9429f26cf590deb154c6427b269298ddeb1bc462b8865710c7e218f443287b26cf98a2099b3e02a7e050f8079e82601f4d2de985b134b6263794c6f26c5b1059ca0b394067268598d4b314303422cc50b8cd8b31b2c3342d88277100eca09d9404cc80998a8eca0246293ac6a858d10b141d3293b88078c78e994169342e6685c0d0b814180282e03c581080fa682c4c252784b1081626103420588238cd014a00c936166380b1041ca00893607280180d81c9a8402806038080a808e780 i
def q1b8 := qom q1k4 41 (qr3 qey 0x3e000000000003e0f0000f800f803e0000000380fc1f80003000000000000007e0000000000ffc0000000001ff00000000007ff 0x3104011206104320d04a2290089158028423030070118800200200002000402388c2230408231800010200024520000420100c3 41) 10 q1d9
def qy9 := q1le q1k4 qey 10 1 q1d9
def qnm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8228637de75c6da6585165574d20900c504020a24b1c63843d134c 6 i.val)
def q9z (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8228637de75c6da6585165574d20900c504020a24b1c63843d134c 6 i.val)
def qos : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0x6ff6d06d0, 0), (0x100100100, 3), (0x20, 9), (0xb, 12), (0x4, 15)], [(0x800800800, 3), (0x4000, 9), (0xb000, 12), (0x20000, 15)])], qnm, q9z)]
def q10o := q1na qos
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q107 : qyg q1k4 q1lj 36 q10o := qaj (by decide +kernel)
def q19n := qnl q1k4 q1lj q15k (qcf q1lj q1ea) 92 qy9 q10o q15t qxo q1b8
def qve (token : Nat) : Bool :=
  let s := q16r qey 10 1 token
  !qdb qhv s.2.2.1 || q1eq q1k4 q1lj q15k (qcf q1lj q1ea) s ||
  q21q 92 qy9 q10o q15t 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qe5 : q15e 0 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbo : q15e 64 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q69 : q15e 128 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q78 : q15e 192 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q99 : q15e 256 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7o : q15e 320 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q80 : q15e 384 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3s : q15e 448 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5r : q15e 512 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa1 : q15e 576 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9c : q15e 640 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3n : q15e 704 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7t : q15e 768 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3y : q15e 832 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7f : q15e 896 64 qve = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7a : q15e 960 64 qve = true := by decide +kernel
theorem q90 : q15e 0 1024 qve = true := (@qa9 0 512 512 qve (@qa9 0 256 256 qve (@qa9 0 128 128 qve (@qa9 0 64 64 qve qe5 qbo) (@qa9 128 64 64 qve q69 q78)) (@qa9 256 128 128 qve (@qa9 256 64 64 qve q99 q7o) (@qa9 384 64 64 qve q80 q3s))) (@qa9 512 256 256 qve (@qa9 512 128 128 qve (@qa9 512 64 64 qve q5r qa1) (@qa9 640 64 64 qve q9c q3n)) (@qa9 768 128 128 qve (@qa9 768 64 64 qve q7t q3y) (@qa9 896 64 64 qve q7f q7a))))
theorem q17k : qjg q1k4 q1lj q15k (qcf q1lj q1ea) qhv (q21q 92 qy9 q10o q15t 0) qey 10 1 = true := q90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw6 : q15e 0 16 q19n = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqt : q15e 16 16 q19n = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqg : q15e 32 16 q19n = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsb : q15e 48 16 q19n = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qql : q15e 64 16 q19n = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrm : q15e 80 12 q19n = true := by decide +kernel
theorem qmf : q15e 0 92 q19n = true := (@qa9 0 48 44 q19n (@qa9 0 16 32 q19n qw6 (@qa9 16 16 16 q19n qqt qqg)) (@qa9 48 16 28 q19n qsb (@qa9 64 16 12 q19n qql qrm)))
theorem qvh : q15e 0 92 q19n = true := qmf
theorem q11t : q22p q1ea := qof (qof (qof (qof (qof (qof (qof (qof (qof (qof (qof (qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1by) q1b4) q1mo) q1jl) q12s) q12b) q170) q19k) q13c) qyx) q16x) qzv) q144) q1a4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1a6 : q22h 1 q1k4 qey q1lj 11 := by
  apply qxp _ _ _ _ q107 _ _ _ (qa6 (by decide) q1bk) q11t _ q17k qvh
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1ea, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1j5 : Nat := 0xf7df7d03d
abbrev q1oi : Nat := q22w &&& q1j5
abbrev qg3 : List Nat := qa3 q1j5 q231 [0, 2, 3, 4, 6, 8, 9, 10, 11, 5]
def q1bi : (Nat × Nat × List Nat × Nat × Nat) := (1, q1j5, qg3, 10, q1oi)
def q1fj : List (Nat × Nat × List Nat × Nat × Nat) := [q1bb, q1dk, q1nq]
def q12u : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18, 24, 2, 26, 3, 15, 27, 17, 29, 33, 18, 18, 0, 12, 14, 20, 21, 4, 16, 22, 28, 5, 23, 30], rfl⟩
def qss : (Nat × Nat) := (0x0, 0)
def qhe := qa7 qg3 []
def q18i : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1e6 : (Nat → Nat × Nat) := fun _ => (0,0)
def q1cs := qom q1j5 0 (qr3 qg3 0x0 0x0 0) 9 q1e6
def qw0 := q1le q1j5 qg3 9 1 q1e6
def qp6 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q14c := q1na qp6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1a0 : qyg q1j5 q1oi 36 q14c := qaj (by decide +kernel)
def q1a3 := qnl q1j5 q1oi q12u (qcf q1oi q1fj) 0 qw0 q14c q18i qss q1cs
def qwd (token : Nat) : Bool :=
  let s := q16r qg3 9 1 token
  !qdb qhe s.2.2.1 || q1eq q1j5 q1oi q12u (qcf q1oi q1fj) s ||
  q21q 0 qw0 q14c q18i 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcr : q15e 0 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb3 : q15e 64 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q89 : q15e 128 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4c : q15e 192 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8x : q15e 256 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q31 : q15e 320 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8k : q15e 384 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33 : q15e 448 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9a : q15e 512 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30 : q15e 576 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8t : q15e 640 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7y : q15e 704 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8r : q15e 768 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91 : q15e 832 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q70 : q15e 896 64 qwd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6s : q15e 960 64 qwd = true := by decide +kernel
theorem q5a : q15e 0 1024 qwd = true := (@qa9 0 512 512 qwd (@qa9 0 256 256 qwd (@qa9 0 128 128 qwd (@qa9 0 64 64 qwd qcr qb3) (@qa9 128 64 64 qwd q89 q4c)) (@qa9 256 128 128 qwd (@qa9 256 64 64 qwd q8x q31) (@qa9 384 64 64 qwd q8k q33))) (@qa9 512 256 256 qwd (@qa9 512 128 128 qwd (@qa9 512 64 64 qwd q9a q30) (@qa9 640 64 64 qwd q8t q7y)) (@qa9 768 128 128 qwd (@qa9 768 64 64 qwd q8r q91) (@qa9 896 64 64 qwd q70 q6s))))
theorem q160 : qjg q1j5 q1oi q12u (qcf q1oi q1fj) qhe (q21q 0 qw0 q14c q18i 0) qg3 9 1 = true := q5a
theorem qyh : q15e 0 0 q1a3 = true := rfl
theorem q15l : q22p q1fj := qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q19o) q106) q161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q140 : q22h 1 q1j5 qg3 q1oi 10 := by
  apply qxp _ _ _ _ q1a0 _ _ _ (qa6 (by decide) q1gd) q15l _ q160 qyh
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1fj, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q1r0 : Nat := 0xbefbefbef
abbrev q1rm : Nat := q22w &&& q1r0
abbrev qgc : List Nat := qa3 q1r0 q231 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 5]
def q1d3 : (Nat × Nat × List Nat × Nat × Nat) := (1, q1r0, qgc, 12, q1rm)
def q1q1 : List (Nat × Nat × List Nat × Nat × Nat) := [q1ra, q1oc]
def q11p : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 24, 7, 19, 25, 2, 8, 26, 3, 15, 27, 0, 12, 1, 13, 14, 20, 9, 21, 5, 23, 30, 31], rfl⟩
def qx3 : (Nat × Nat) := (0x0, 0)
def qj4 := qa7 qgc []
def q11x : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1lx : (Nat → Nat × Nat) := fun _ => (0,0)
def q1ng := qom q1r0 0 (qr3 qgc 0x0 0x0 0) 11 q1lx
def qwx := q1le q1r0 qgc 11 1 q1lx
def qnx : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q15g := q1na qnx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17h : qyg q1r0 q1rm 36 q15g := qaj (by decide +kernel)
def q13x := qnl q1r0 q1rm q11p (qcf q1rm q1q1) 0 qwx q15g q11x qx3 q1ng
def qyn (token : Nat) : Bool :=
  let s := q16r qgc 11 1 token
  !qdb qj4 s.2.2.1 || q1eq q1r0 q1rm q11p (qcf q1rm q1q1) s ||
  q21q 0 qwx q15g q11x 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgm : q15e 0 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbb : q15e 64 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3b : q15e 128 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8i : q15e 192 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q39 : q15e 256 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4s : q15e 320 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6q : q15e 384 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q43 : q15e 448 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q85 : q15e 512 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5k : q15e 576 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5i : q15e 640 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6o : q15e 704 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa0 : q15e 768 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7c : q15e 832 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96 : q15e 896 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6j : q15e 960 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1v : q15e 1024 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1w : q15e 1088 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1x : q15e 1152 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27 : q15e 1216 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qh : q15e 1280 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2x : q15e 1344 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2y : q15e 1408 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10 : q15e 1472 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11 : q15e 1536 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1c : q15e 1600 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2w : q15e 1664 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv : q15e 1728 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qj : q15e 1792 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1g : q15e 1856 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2f : q15e 1920 64 qyn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1q : q15e 1984 64 qyn = true := by decide +kernel
theorem q56 : q15e 0 2048 qyn = true := (@qa9 0 1024 1024 qyn (@qa9 0 512 512 qyn (@qa9 0 256 256 qyn (@qa9 0 128 128 qyn (@qa9 0 64 64 qyn qgm qbb) (@qa9 128 64 64 qyn q3b q8i)) (@qa9 256 128 128 qyn (@qa9 256 64 64 qyn q39 q4s) (@qa9 384 64 64 qyn q6q q43))) (@qa9 512 256 256 qyn (@qa9 512 128 128 qyn (@qa9 512 64 64 qyn q85 q5k) (@qa9 640 64 64 qyn q5i q6o)) (@qa9 768 128 128 qyn (@qa9 768 64 64 qyn qa0 q7c) (@qa9 896 64 64 qyn q96 q6j)))) (@qa9 1024 512 512 qyn (@qa9 1024 256 256 qyn (@qa9 1024 128 128 qyn (@qa9 1024 64 64 qyn q1v q1w) (@qa9 1152 64 64 qyn q1x q27)) (@qa9 1280 128 128 qyn (@qa9 1280 64 64 qyn qh q2x) (@qa9 1408 64 64 qyn q2y q10))) (@qa9 1536 256 256 qyn (@qa9 1536 128 128 qyn (@qa9 1536 64 64 qyn q11 q1c) (@qa9 1664 64 64 qyn q2w qv)) (@qa9 1792 128 128 qyn (@qa9 1792 64 64 qyn qj q1g) (@qa9 1920 64 64 qyn q2f q1q)))))
theorem q18r : qjg q1r0 q1rm q11p (qcf q1rm q1q1) qj4 (q21q 0 qwx q15g q11x 0) qgc 11 1 = true := q56
theorem qvq : q15e 0 0 q13x = true := rfl
theorem q12r : q22p q1q1 := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1a6) q12e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16b : q22h 1 q1r0 qgc q1rm 12 := by
  apply qxp _ _ _ _ q17h _ _ _ (qa6 (by decide) q1lp) q12r _ q18r qvq
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1q1, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1fk : Nat := 0xf7df7df7d
abbrev q1ku : Nat := q22w &&& q1fk
abbrev qft : List Nat := qa3 q1fk q231 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 5]
def q1o0 : List (Nat × Nat × List Nat × Nat × Nat) := [q1mr, q1om, q1bi, q1n9, q1k9, q1l2, q1qx, q20a, q1zc]
def qzw : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 24, 2, 8, 26, 3, 15, 27, 11, 17, 29, 0, 12, 14, 20, 9, 21, 4, 10, 16, 22, 28, 5], rfl⟩
def qtl : (Nat × Nat) := (0x4621100843c210a8841c2104884002111874381d0b8742a1d02874381b0486c401a0e0682a1a070683c180e0603c120b8482c120a8482812070481812028480012118442811080441c110284400110803c1c0f0603c120f1182c2e0b0502c120b0282c40080502012080f01814060481818030280c08030000c40020b8082a02060080802, 59)
def qkv := qa7 qft []
def q15f : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0xa94a099e29779258e483b7f40007d27c10007757166d40006a36916816356210005f35b45565145014c44b14654514414040003e20003a43820003710003613332b82740002522410002041e20001c21931811710000001521230d501c001 0xc664ca064046058200407b26476f4c72c4cec964c8658a26405e0644404c1e040ea9585c058f726476f4c70c4ce896468940da6405a064e6958c264c9c634580581a034e495864934d663456058f326472f4c70c4ce296462940c064cd464098634540644004c180346ac4c6694cbe64c160346af58649401402866f5864940bc64038040120286d25968c4e6294eba64e3604e1003446f585cc4058940b034c5cc405694052334aa3405032842f5858c4056940a83404e334506342ac4caa9345063430f4db0c42529424e642492595ef4e5ac4e5494ea634e4c34046f4c4294cac34c303402e34046f583e6582c34c8e3342a33442f583c65838634283348c3288a3288831c3ec403c640b4340863283864034340acf582cc4cb4358343342ec402a6402ec4c2ac4c312582cc40286404956444f4c4094c3a664366403234c263408433420f4c1c94c166400e34c20f581a940146341cf581ac40126340c340146400a34014c4c0833416f4d12642063420a334083280ac4c083340ef580c64006334232591ef4e1894e106400434ef95657925a74f5a6ec5ae09646094ca465aca64c826404a0642405a02040002ff 12 4 13 6 1 4
def q1d4 : (Nat → Nat × Nat) := fun i => qxj 6 19 0x24c9ec96817a676f5a05e99c3133862d03259c5eb1ab13b17ac64940c929d8a53017a74cc40b989d33102b4a05694e99285398d283214e340980c80d59137ac46f4c4deb10a53136203c64078cc899901c32026334686989c96146262ec4051898a990141a02605a064b213d6107a704f58358806a53827a692c4c28c844990027ac066400d89820cd0419a0634e0808008bfc0 i
def q1m0 := qom q1fk 59 (qr3 qft 0x1fc000000000000007c0001f87c000000000000000000fe0c00001e003c000078000001c07c0000ffe000070000fff800000000000000ff800000000000000ffc000000000000007ff000000000000001ff 0x1c20450080212042054010510640440044890088224411424810002224089004818510100408800a0a0900491004488000000000106087820080018100080c3380040810100000099b000108000c30080e1 59) 11 q1d4
def qww := q1le q1fk qft 11 1 q1d4
def qni (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8228637de69c6dd6585165574d20840c534020a24b1c63903d104c 6 i.val)
def q46 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8228637de69c6dd6585165574d20840c534020a24b1c63903d104c 6 i.val)
def qlw : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0x6db6c26c2, 0), (0x104100100, 3), (0x20, 9), (0x19, 12), (0x4, 15)], [(0x820800800, 3), (0x4000, 9), (0x19000, 12), (0x20000, 15)])], qni, q46)]
def q142 := q1na qlw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q110 : qyg q1fk q1ku 36 q142 := qaj (by decide +kernel)
def q109 := qnl q1fk q1ku qzw (qcf q1ku q1o0) 62 qww q142 q15f qtl q1m0
def qvk (token : Nat) : Bool :=
  let s := q16r qft 11 1 token
  !qdb qkv s.2.2.1 || q1eq q1fk q1ku qzw (qcf q1ku q1o0) s ||
  q21q 62 qww q142 q15f 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qe6 : q15e 0 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qai : q15e 64 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4n : q15e 128 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4d : q15e 192 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3c : q15e 256 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6v : q15e 320 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8j : q15e 384 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7b : q15e 448 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8d : q15e 512 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q68 : q15e 576 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q37 : q15e 640 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q75 : q15e 704 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9p : q15e 768 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9f : q15e 832 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q59 : q15e 896 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9l : q15e 960 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28 : q15e 1024 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qi : q15e 1088 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2l : q15e 1152 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw : q15e 1216 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2p : q15e 1280 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26 : q15e 1344 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qf : q15e 1408 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17 : q15e 1472 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24 : q15e 1536 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1h : q15e 1600 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql : q15e 1664 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2g : q15e 1728 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2k : q15e 1792 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs : q15e 1856 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25 : q15e 1920 64 qvk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp : q15e 1984 64 qvk = true := by decide +kernel
theorem q65 : q15e 0 2048 qvk = true := (@qa9 0 1024 1024 qvk (@qa9 0 512 512 qvk (@qa9 0 256 256 qvk (@qa9 0 128 128 qvk (@qa9 0 64 64 qvk qe6 qai) (@qa9 128 64 64 qvk q4n q4d)) (@qa9 256 128 128 qvk (@qa9 256 64 64 qvk q3c q6v) (@qa9 384 64 64 qvk q8j q7b))) (@qa9 512 256 256 qvk (@qa9 512 128 128 qvk (@qa9 512 64 64 qvk q8d q68) (@qa9 640 64 64 qvk q37 q75)) (@qa9 768 128 128 qvk (@qa9 768 64 64 qvk q9p q9f) (@qa9 896 64 64 qvk q59 q9l)))) (@qa9 1024 512 512 qvk (@qa9 1024 256 256 qvk (@qa9 1024 128 128 qvk (@qa9 1024 64 64 qvk q28 qi) (@qa9 1152 64 64 qvk q2l qw)) (@qa9 1280 128 128 qvk (@qa9 1280 64 64 qvk q2p q26) (@qa9 1408 64 64 qvk qf q17))) (@qa9 1536 256 256 qvk (@qa9 1536 128 128 qvk (@qa9 1536 64 64 qvk q24 q1h) (@qa9 1664 64 64 qvk ql q2g)) (@qa9 1792 128 128 qvk (@qa9 1792 64 64 qvk q2k qs) (@qa9 1920 64 64 qvk q25 qp)))))
theorem qzs : qjg q1fk q1ku qzw (qcf q1ku q1o0) qkv (q21q 62 qww q142 q15f 0) qft 11 1 = true := q65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxt : q15e 0 16 q109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrh : q15e 16 16 q109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqd : q15e 32 16 q109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqx : q15e 48 14 q109 = true := by decide +kernel
theorem qpi : q15e 0 62 q109 = true := (@qa9 0 32 30 q109 (@qa9 0 16 16 q109 qxt qrh) (@qa9 32 16 14 q109 qqd qqx))
theorem qvf : q15e 0 62 q109 = true := qpi
theorem q128 : q22p q1o0 := qof (qof (qof (qof (qof (qof (qof (qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q1ih) q1kk) q13f) qzg) q11i) q10h) q140) q144) q19l
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15w : q22h 1 q1fk qft q1ku 12 := by
  apply qxp _ _ _ _ q110 _ _ _ (qa6 (by decide) q1gp) q128 _ qzs qvf
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1o0, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1on : Nat := 0xfbefbefbe
abbrev q1lh : Nat := q22w &&& q1on
abbrev qdm : List Nat := qa3 q1on q231 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 5]
def q1jb : (Nat × Nat × List Nat × Nat × Nat) := (1, q1on, qdm, 12, q1lh)
def q1kh (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q21l 0x8e286079f75c6da6195d65544934503ce30d2ca2481871440c2001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12m : q22h 1 q1on qdm q1lh 12 := by
  apply q7 q1kh q15w
  · decide +kernel
  · decide +kernel
  · exact qb6 (by decide +kernel)
def q1gb : Nat := 0xfffffffff
abbrev q1hz : Nat := q22w &&& q1gb
abbrev qcs : List Nat := qa3 q1gb q231 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def q1g4 : List (Nat × Nat × List Nat × Nat × Nat) := [q1d3, q1jb]
def q11f : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 18, 24, 7, 19, 25, 2, 8, 26, 3, 15, 27, 0, 12, 1, 13, 14, 20, 9, 21, 4, 10, 16, 22], rfl⟩
def qxu : (Nat × Nat) := (0x0, 0)
def qhw := qa7 qcs []
def q124 : (Nat → Nat → Option (Nat × Nat)) :=
  qfq 0x0 0x0 2 1 1 1 1 1
def q1ci : (Nat → Nat × Nat) := fun _ => (0,0)
def q1ba := qom q1gb 0 (qr3 qcs 0x0 0x0 0) 12 q1ci
def qwn := q1le q1gb qcs 12 1 q1ci
def qn0 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1ap := q1na qn0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16f : qyg q1gb q1hz 36 q1ap := qaj (by decide +kernel)
def q122 := qnl q1gb q1hz q11f (qcf q1hz q1g4) 0 qwn q1ap q124 qxu q1ba
def qyd (token : Nat) : Bool :=
  let s := q16r qcs 12 1 token
  !qdb qhw s.2.2.1 || q1eq q1gb q1hz q11f (qcf q1hz q1g4) s ||
  q21q 0 qwn q1ap q124 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qfh : q15e 0 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qca : q15e 64 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50 : q15e 128 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6i : q15e 192 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57 : q15e 256 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84 : q15e 320 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6w : q15e 384 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q98 : q15e 448 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5t : q15e 512 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4e : q15e 576 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9i : q15e 640 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5g : q15e 704 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q55 : q15e 768 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5o : q15e 832 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3v : q15e 896 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9n : q15e 960 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt : q15e 1024 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2t : q15e 1088 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz : q15e 1152 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12 : q15e 1216 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy : q15e 1280 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19 : q15e 1344 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1e : q15e 1408 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx : q15e 1472 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23 : q15e 1536 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qm : q15e 1600 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14 : q15e 1664 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo : q15e 1728 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2c : q15e 1792 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1o : q15e 1856 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15 : q15e 1920 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1d : q15e 1984 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1n : q15e 2048 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1i : q15e 2112 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu : q15e 2176 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2j : q15e 2240 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2b : q15e 2304 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16 : q15e 2368 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2h : q15e 2432 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1f : q15e 2496 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2r : q15e 2560 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18 : q15e 2624 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29 : q15e 2688 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2u : q15e 2752 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1l : q15e 2816 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b : q15e 2880 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1u : q15e 2944 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1p : q15e 3008 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1s : q15e 3072 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1y : q15e 3136 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1m : q15e 3200 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2o : q15e 3264 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20 : q15e 3328 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2m : q15e 3392 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2i : q15e 3456 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq : q15e 3520 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2s : q15e 3584 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1r : q15e 3648 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1t : q15e 3712 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21 : q15e 3776 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr : q15e 3840 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1j : q15e 3904 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qk : q15e 3968 64 qyd = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1k : q15e 4032 64 qyd = true := by decide +kernel
theorem q7n : q15e 0 4096 qyd = true := (@qa9 0 2048 2048 qyd (@qa9 0 1024 1024 qyd (@qa9 0 512 512 qyd (@qa9 0 256 256 qyd (@qa9 0 128 128 qyd (@qa9 0 64 64 qyd qfh qca) (@qa9 128 64 64 qyd q50 q6i)) (@qa9 256 128 128 qyd (@qa9 256 64 64 qyd q57 q84) (@qa9 384 64 64 qyd q6w q98))) (@qa9 512 256 256 qyd (@qa9 512 128 128 qyd (@qa9 512 64 64 qyd q5t q4e) (@qa9 640 64 64 qyd q9i q5g)) (@qa9 768 128 128 qyd (@qa9 768 64 64 qyd q55 q5o) (@qa9 896 64 64 qyd q3v q9n)))) (@qa9 1024 512 512 qyd (@qa9 1024 256 256 qyd (@qa9 1024 128 128 qyd (@qa9 1024 64 64 qyd qt q2t) (@qa9 1152 64 64 qyd qz q12)) (@qa9 1280 128 128 qyd (@qa9 1280 64 64 qyd qy q19) (@qa9 1408 64 64 qyd q1e qx))) (@qa9 1536 256 256 qyd (@qa9 1536 128 128 qyd (@qa9 1536 64 64 qyd q23 qm) (@qa9 1664 64 64 qyd q14 qo)) (@qa9 1792 128 128 qyd (@qa9 1792 64 64 qyd q2c q1o) (@qa9 1920 64 64 qyd q15 q1d))))) (@qa9 2048 1024 1024 qyd (@qa9 2048 512 512 qyd (@qa9 2048 256 256 qyd (@qa9 2048 128 128 qyd (@qa9 2048 64 64 qyd q1n q1i) (@qa9 2176 64 64 qyd qu q2j)) (@qa9 2304 128 128 qyd (@qa9 2304 64 64 qyd q2b q16) (@qa9 2432 64 64 qyd q2h q1f))) (@qa9 2560 256 256 qyd (@qa9 2560 128 128 qyd (@qa9 2560 64 64 qyd q2r q18) (@qa9 2688 64 64 qyd q29 q2u)) (@qa9 2816 128 128 qyd (@qa9 2816 64 64 qyd q1l q1b) (@qa9 2944 64 64 qyd q1u q1p)))) (@qa9 3072 512 512 qyd (@qa9 3072 256 256 qyd (@qa9 3072 128 128 qyd (@qa9 3072 64 64 qyd q1s q1y) (@qa9 3200 64 64 qyd q1m q2o)) (@qa9 3328 128 128 qyd (@qa9 3328 64 64 qyd q20 q2m) (@qa9 3456 64 64 qyd q2i qq))) (@qa9 3584 256 256 qyd (@qa9 3584 128 128 qyd (@qa9 3584 64 64 qyd q2s q1r) (@qa9 3712 64 64 qyd q1t q21)) (@qa9 3840 128 128 qyd (@qa9 3840 64 64 qyd qr q1j) (@qa9 3968 64 64 qyd qk q1k))))))
theorem q16e : qjg q1gb q1hz q11f (qcf q1hz q1g4) qhw (q21q 0 qwn q1ap q124 0) qcs 12 1 = true := q7n
theorem qw5 : q15e 0 0 q122 = true := rfl
theorem q10c : q22p q1g4 := qof (qof (show q22p [] from fun _ h => False.elim (List.not_mem_nil h)) q12m) q16b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14v : q22h 1 q1gb qcs q1hz 13 := by
  apply qxp _ _ _ _ q16f _ _ _ (qa6 (by decide) q1ch) q10c _ q16e qw5
  · unfold q22s; decide +kernel
  · unfold q22s; decide +kernel
  · unfold qt9; decide +kernel
  · exact qnv (by decide +kernel)
  · exact qe (by decide +kernel)
  · exact q2d (by decide +kernel)
  · decide +kernel
  · simp only [q1g4, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qf3 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [10, 20]⟩, ⟨.not, [22]⟩, ⟨.and, [21, 23]⟩], 24⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtt : PEqualNP.MetaComplexity.FanInTwo qf3 := by
  intro g hg
  simp only [qf3, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3q : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 qf3 := by
  have h : ∀ j : Fin qf3.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt qf3 j.val).inputs, i < 12 + j.val := by
    decide
  intro j hj
  exact h ⟨j, hj⟩
end PEqualNP.Outside.V_meta_124978__k13_aux
open PEqualNP.Outside.V_meta_124978__k13_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124978__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9379416524 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9379416524 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  constructor
  · refine ⟨qf3, qtt, q3q, by decide, by decide, ?_⟩
    decide +kernel
  · intro C hfan _ hnot hrep
    by_contra hlt
    have hle : C.size ≤ 12 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
    let raw : List (BitVec (6 * 6)) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
    let target : BitVec (6 * 6) := 0x22f0e89cc
    let stock : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820, 0xfc0000000]
    have checked : q22h 1 (q1d7 (6 * 6)) stock target.toNat 13 :=
      qs9 (by decide +kernel) (by decide +kernel) (by decide +kernel) q14v
    have root := q8 (raw := raw.map BitVec.toNat) (by decide +kernel) checked
    exact qiv raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
      ⟨C, hfan, hnot, hle, hrep⟩
