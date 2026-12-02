import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124846__k13_aux
def q1q1 (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def qk7 (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := q1q1 packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)
def qr6 (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem qg1 {start count i : Nat} {check : Nat → Bool}
    (h : qr6 start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && qr6 (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem q43 {start left right : Nat} {check : Nat → Bool}
    (a : qr6 start left check = true)
    (b : qr6 (start + left) right check = true) :
    qr6 start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && qr6 (start + 1) (left + right) check) = true
    change (check start && qr6 (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
def qq7 (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def qxy (base : List Nat) (fuel remNot token : Nat) :
    (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, remNot, qq7 base token, [])
def qo8 (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def qog (mask token : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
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
      some (fuel - 1, nextRem, qo8 w rest, (w, x, y) :: history)
def qrt (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep
def qwd (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed
def qih (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (qwd mask stock seen word)) words) []
def qcf (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then qwd mask stock (qwd mask stock seen a) b else seen))
    history start
def qe3 (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  qcf mask stock history (qih mask stock words)
def q14u (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def qpe (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if q14u mask word then count + 1 else count) words
def qlm (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w
def q6j (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  qlm mask bank a && qlm mask bank b && (w == a &&& b || w == a ||| b)
def qcd (mask : Nat) (bank : List Nat) (w a : Nat) : Bool :=
  qlm mask bank a && (w == mask ^^^ a)
def q5u (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : (List Nat × Nat) :=
  List.rec (motive := fun _ => List Nat → (List Nat × Nat)) (fun _ => ([], 0))
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !qlm mask bank v then
        if q6j mask bank v (a &&& mask) (b &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2)
        else if qcd mask bank v (a &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2 + 1)
        else next bank
      else next bank) recipes bank
def qfx (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - qpe mask ws
     if remaining < lower then
       let start := qih mask stock ws
       if start.length + remaining < lower then
         let needed := qcf mask stock history start
         if needed.length + remaining < lower then
           let r := q5u mask needed history.reverse stock
           (r.2 + remNot ≤ boundNb) && (r.1.length + remaining < lower) &&
             ws.all (fun w => qlm mask (r.1 ++ stock) (w &&& mask))
         else false
       else false
     else false)
def qdb (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => qfx target state bound || later) bounds
def qcb (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def qe9 (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a b, qcb mask bank a ∧ qcb mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)
def qja (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a, qcb mask bank a ∧ out = mask ^^^ a
def q10y (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  qja mask bank out ∨ qe9 mask bank out
def qiq (mask : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | _, [] => True
  | 0, w :: ws => qe9 mask roots w ∧ qiq mask (w :: roots) 0 ws
  | nb + 1, w :: ws =>
      (qe9 mask roots w ∧ qiq mask (w :: roots) (nb + 1) ws) ∨
      (qja mask roots w ∧ qiq mask (w :: roots) nb ws)
def q1pv (nb mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, qiq mask roots nb values →
    qcb mask (values ++ roots) target → minimum ≤ values.length
def q1pa (bounds : List (Nat × Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, q1pv bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1
theorem qfn (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem q4p {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, qcb mask big x)
    (av : qcb mask small w) : qcb mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
theorem q3o {mask : Nat} {roots values : List Nat} {nb1 nb2 : Nat}
    (hle : nb1 ≤ nb2) (h : qiq mask roots nb1 values) :
    qiq mask roots nb2 values := by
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
theorem q4d {nb mask : Nat} {roots : List Nat} {target m1 m2 : Nat}
    (hle : m1 ≤ m2) (h : q1pv nb mask roots target m2) :
    q1pv nb mask roots target m1 :=
  fun values build hit => Nat.le_trans hle (h values build hit)
theorem qfi {bound : (Nat × Nat × List Nat × Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    (old : q1pa bounds)
    (new : q1pv bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1) :
    q1pa (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def q14w (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j
theorem qlq {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, qcb n bank (f v))
    {values : List Nat} (h : qiq m roots nb values) :
    qiq n bank nb (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, qcb n bank (f v))
      (h : qcb m roots v) : qcb n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  have stepSup {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qcb n bank (f u)) :
      ∀ w ∈ v :: roots, qcb n (f v :: bank) (f w) := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact q4p (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (src _ hw)
  have mapMono {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qcb n bank (f u))
      (gm : qe9 m roots v) : qe9 n bank (f v) := by
    rcases gm with ⟨a, b, ha, hb, eq | eq⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inl (eq ▸ meet a b)⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inr (eq ▸ join a b)⟩
  have mapNot {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qcb n bank (f u))
      (gn : qja m roots v) : qja n bank (f v) := by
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
theorem qyf {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, qcb n bank (f v))
    (bound : q1pv nb n bank (f goal) minimum) :
    q1pv nb m roots goal minimum := by
  intro values build hit
  suffices qcb n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (qlq f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact q4p (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)
theorem qa2 {mask nb : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, qcb mask big w) (build : qiq mask small nb values) :
    qiq mask big nb values := by
  simpa using qlq id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply build
theorem qfv {nb mask goal minimum : Nat} {old new : List Nat}
    (lower : q1pv nb mask old goal minimum) (supply : ∀ w ∈ new, qcb mask old w) :
    q1pv nb mask new goal minimum := by
  apply qyf id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower
def qmo (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask
def q1oh (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b
theorem qfz (d : Bool) (a b : Nat) : q1oh d a b = q1oh d b a := by
  cases d <;> simp [q1oh, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Nat}
def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ qmo mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ qmo mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ qmo mask a ∧ qmo mask b ∧ a ≠ b ∧
      q1oh d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (q1oh d a b) U))
theorem LiveWord.stop {target : Nat} (hp : qmo mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qmo mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : qmo mask a) (hb : qmo mask b) (hab : a ≠ b)
    (hfresh : q1oh d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q1oh d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : qmo mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qmo mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : qmo mask a) (hb : qmo mask b) (hab : a ≠ b)
      (hfresh : q1oh d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q1oh d a b) U)),
      motive k t (insert (q1oh d a b) U) tail →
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
theorem q7j {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, qmo mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem qea {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : q1oh d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def q1ij (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬qmo mask w
def qgk (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  ∃ a ∈ ws, qmo mask a ∧ w = mask ^^^ a
def q96 (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ qmo mask a ∧ qmo mask b ∧
    a ≠ b ∧ out = q1oh d a b
theorem qgl {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q1ij mask w z ∨ q96 mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ LiveWord mask target k' t S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := q7j h z hm
      rcases hz with hr | ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (q1oh d a b)
        have ht : LiveWord mask target k t (insert (q1oh d a b) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : q1oh d a b ∉ insert a (insert b U) := by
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
theorem qhx {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q1ij mask w z ∨ qgk mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ t' ≤ t + 1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := q7j h z hm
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
def q1p7 (mask word : Nat) : Prop := word &&& mask = word
theorem q41 {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, q1p7 mask w) (aw : qcb mask bank word) :
    q1p7 mask word := by
  rcases aw with rfl | rfl | hw
  · simp [q1p7]
  · simp [q1p7]
  · exact all _ hw
theorem qnx {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q1p7 mask w) (g : q10y mask bank out) :
    q1p7 mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have ma := q41 all ha
    unfold q1p7 at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := q41 all ha
    have mb := q41 all hb
    simp only [q1p7] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := q41 all ha
    have mb := q41 all hb
    unfold q1p7 at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
theorem q5t {bank : List Nat}
    (all : ∀ w ∈ bank, q1p7 mask w) (d : Bool) {a b : Nat}
    (ha : qcb mask bank a) (hb : qcb mask bank b) :
    q1ij mask bank (q1oh d a b) ∨ q96 mask bank (q1oh d a b) := by
  have c0 : q1ij mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q1ij mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : qcb mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ qmo mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := q41 all ha
  have mb : b &&& mask = b := q41 all hb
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
  · rw [qfz]
    cases d
    · exact Or.inl (by simpa [q1oh] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q1oh, hz] using c0)
      · exact Or.inl (by simpa [q1oh, hm] using cm)
      · exact Or.inl (by simpa [q1oh, q1ij] using (Or.inl hv : q1ij mask bank b))
  · rw [hma, qfz]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q1oh, hz] using c0)
      · exact Or.inl (by simpa [q1oh, hm] using cm)
      · exact Or.inl (by simpa [q1oh, mb, q1ij] using (Or.inl hv : q1ij mask bank b))
    · exact Or.inl (by simpa [q1oh, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [q1oh] using c0)
    · exact Or.inl (by simpa [q1oh, q1ij] using (Or.inl ha' : q1ij mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [q1oh, ma, q1ij] using (Or.inl ha' : q1ij mask bank a))
    · exact Or.inl (by simpa [q1oh, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [q1oh, q1ij] using (Or.inl ha' : q1ij mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem q1l {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q1p7 mask w) (gate : qe9 mask bank out) :
    q1ij mask bank out ∨ q96 mask bank out := by
  rcases gate with ⟨a, b, ha, hb, h | h⟩
  · subst out; exact q5t all false ha hb
  · subst out; exact q5t all true ha hb
theorem q3x {bank : List Nat} {out : Nat}
    (gate : qja mask bank out) :
    q1ij mask bank out ∨ qgk mask bank out := by
  have c0 : q1ij mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q1ij mask bank mask := Or.inr fun h => h.2 rfl
  rcases gate with ⟨a, ha, rfl⟩
  by_cases zh : a = 0
  · subst zh; exact Or.inl (by simpa using cm)
  by_cases mh : a = mask
  · subst mh; exact Or.inl (by simpa using c0)
  exact Or.inr ⟨a, (ha.resolve_left zh).resolve_left mh, ⟨zh, mh⟩, rfl⟩
theorem q1j {roots values : List Nat} {nb : Nat}
    (all : ∀ w ∈ roots, q1p7 mask w) (builds : qiq mask roots nb values)
    (hit : qcb mask (values ++ roots) target) (p : qmo mask target) :
    ∃ k t S, k ≤ values.length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots nb with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have ht : qcb mask (ws ++ w :: roots) target :=
      Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    have stepMono {nb' : Nat} (gm : qe9 mask roots w)
        (tl : qiq mask (w :: roots) nb' ws) (hle : nb' ≤ nb) :
        ∃ k t S, k ≤ (w :: ws).length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ u ∈ S, u ∈ roots := by
      have next : ∀ v ∈ w :: roots, q1p7 mask v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact qnx all (Or.inr gm)
        · exact all _ hv
      obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
      have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
      obtain ⟨k', S', hk', hl, hsub⟩ := qgl live (q1l all gm) available
      exact ⟨k', t, S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
    cases nb with
    | zero =>
      exact stepMono builds.1 builds.2 (Nat.le_refl 0)
    | succ nb =>
      rcases builds with ⟨gm, tl⟩ | ⟨gn, tl⟩
      · exact stepMono gm tl (Nat.le_refl _)
      · have next : ∀ v ∈ w :: roots, q1p7 mask v := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact qnx all (Or.inl gn)
          · exact all _ hv
        obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
        have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
        obtain ⟨k', t', S', hk', htn, hl, hsub⟩ := qhx live (q3x gn) available
        exact ⟨k', t', S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
theorem q9z {x w : Nat} {ws : List Nat} :
    x ∈ qo8 w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [qo8]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: qo8 w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem q4h {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (qo8 w ws).Nodup := by
  induction ws with
  | nil => simp [qo8]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: qo8 w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [q9z, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem q9r (w : Nat) (ws : List Nat) :
    (qo8 w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [q9z]
theorem qg8 {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
theorem q3w {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    qrt a b op keep % 4 = keep ∧
    qrt a b op keep / 4 % 3 = op ∧
    qrt a b op keep / (4 * 3 * 64) = a ∧
    qrt a b op keep / (4 * 3) % 64 = b := by
  unfold qrt
  omega
def q10s (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w
theorem qrl {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (q10s save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem qnz (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ q10s save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem q1hm {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (q10s (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [q10s, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [q10s, hw, qg8 nd, eq]
theorem qhk {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (q10s (decide (b ∈ U)) b (q10s (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := q1hm nd eq
  rw [x] at h
  exact q1hm (qrl nd _ _) h
theorem q1ks {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem qnp {mask fuel remNot a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hr : remNot ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : qmo mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    qog mask (qrt a a 2 keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot - 1, qo8 (mask ^^^ x) (q10s (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := q3w (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [qog, ke, op, aa, bb, hx]
  simp [hf, hr, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, q10s]
theorem qht {mask fuel remNot a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : qmo mask (q1oh d x y)) (fresh : q1oh d x y ∉ ws) :
    qog mask (qrt a b (if d then 1 else 0) keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot, qo8 (q1oh d x y)
        (q10s (keep.testBit 1) y (q10s (keep.testBit 0) x ws)),
        (q1oh d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := q3w (a := a) hb64 oh hk
  simp only [qog, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, q10s, q1oh, qmo]
def qo4 (mask : Nat) (target : Nat)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.2.1.Nodup ∧ ∃ k, k ≤ state.1 ∧ LiveWord mask target k state.2.1 state.2.2.1.toFinset
def q144 (mask : Nat) (state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.2.1.length ∧
    ((a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    qog mask (qrt a b op keep) state = some child
theorem qd1 {mask fuel u k : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k u (insert (mask ^^^ x) U)) :
    ∃ child, q144 mask (fuel, u + 1, ws, history) child ∧ qo4 mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := q1ks xm
  have p := q7j tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by unfold keep; cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := q10s save x ws
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, u, qo8 (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, Nat.succ_ne_zero u, keepLt⟩, ?_⟩, ?_⟩
  · have eq := qnp (fuel := fuel) (remNot := u + 1) (history := history) ha (by omega)
      (by omega) (Nat.succ_ne_zero u) keepLt hx p fn
    rw [keepBit] at eq
    simpa [child] using eq
  · refine ⟨q4h (qrl nd save x) (fun h => fn (qnz save x ws _ h)),
      k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k u (qo8 (mask ^^^ x) rest).toFinset
    rw [q9r, q1hm nd he]
    exact tail
theorem q5a {mask fuel remNot k : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : q1oh d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k remNot (insert (q1oh d x y) U)) :
    ∃ child, q144 mask (fuel, remNot, ws, history) child ∧ qo4 mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := q1ks xm
  have hy : ws.getD b 0 = y := q1ks ym
  let v := q1oh d x y
  have p := q7j tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep; cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := q10s saveY y (q10s saveX x ws)
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, remNot, qo8 v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := qht (fuel := fuel) (remNot := remNot) (history := history) d hab hb (by omega)
      (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨q4h (qrl (qrl nd saveX x) saveY y)
      (fun h => fn (qnz saveX x ws _ (qnz saveY y _ _ h))), k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k remNot (qo8 v rest).toFinset
    rw [q9r, qhk nd xy he]
    exact tail
theorem qg4 {mask : Nat} {target : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.2.1.length ≤ 64) (h : qo4 mask target state) :
    (state.2.1 = 0 ∧ target ∈ state.2.2.1) ∨
      ∃ child, q144 mask state child ∧ qo4 mask target child := by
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
    · exact qd1 nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← q1ks xm, same, q1ks ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact q5a nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : q1oh d y x ∉ insert y (insert x U) := by
        rw [qfz d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k remNot (insert (q1oh d y x) U) := by
        rw [qfz d y x]; exact tail
      exact q5a nd width cap eq' xy.symm (by omega) fresh' tail'
theorem q40 (base : List Nat) (token : Nat) : (qq7 base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then qq7 ws (token >>> 1)
      else w :: qq7 ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem qry (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (qq7 base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [qq7]⟩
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
    · change (if code &&& 1 == 0 then qq7 ws (code >>> 1)
        else w :: qq7 ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem qoa {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : q14w i j mask)
    (all : ∀ w ∈ S, q14w i j w) : q14w i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [q14w, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [q14w, q1oh, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem q81 {i : Nat} (mt : q1p7 mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def q1d9 (rows : Nat) : Nat := 2 ^ rows - 1
theorem q1ph (v : BitVec rows) : (~~~v).toNat = q1d9 rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem q4q (bank : List (BitVec rows)) (i : Nat) :
    qcb (q1d9 rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def qnr (m g : Nat) : Nat → Nat → Finset Nat → Prop
  | 0, _, s => g ∈ s
  | n + 1, 0, s => qnr m g n 0 s ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qnr m g n 0 (insert (q1oh d a b) s))
  | n + 1, t + 1, s => qnr m g n (t + 1) s ∨
      (∃ a ∈ s, qnr m g n t (insert (m ^^^ a) s)) ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qnr m g n (t + 1) (insert (q1oh d a b) s))
theorem qi1 {m g : Nat} {n t : Nat} {s q : Finset Nat} (sub : s ⊆ q)
    (h : qnr m g n t s) : qnr m g n t q := by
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
theorem qay {m g : Nat} {n t1 t2 : Nat} {s : Finset Nat} (hle : t1 ≤ t2)
    (h : qnr m g n t1 s) : qnr m g n t2 s := by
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
abbrev qlb (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m
def q1o5 (m : Nat) (s : Finset Nat) := s.filter (qlb m)
def qdm (m : Nat) (s : Finset Nat) := s.image fun w => w &&& m
theorem q1qk {m a : Nat} {s : Finset Nat} (ha : a ∉ s) :
    (q1o5 m (insert a s)).card = (q1o5 m s).card + (if qlb m a then 1 else 0) := by
  by_cases f : qlb m a <;> simp [q1o5, Finset.filter_insert, f, ha]
theorem q1qn (m a : Nat) (s : Finset Nat) :
    (q1o5 m (insert a s)).card ≤ (q1o5 m s).card + (if qlb m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [q1qk old]
theorem q1qh (m a : Nat) (s : Finset Nat) :
    qdm m (insert a s) = insert (a &&& m) (qdm m s) := Finset.image_insert ..
theorem q1p8 {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem qqh (m a b : Nat) (d : Bool) :
    q1oh d a b &&& m = q1oh d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [q1oh, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem q1qg {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    qlb m (mask ^^^ a) ↔ qlb m a := by
  unfold qlb
  rw [q1p8 sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
theorem q1qc {m a b : Nat} {d : Bool} (ha : qlb m a) (hb : qlb m b) :
    qlb m (q1oh d a b) := by
  unfold qlb at *
  rw [qqh]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [q1oh, ha, hb]
theorem qtk {m a b : Nat} {d : Bool} (h : qlb m a ∨ qlb m b) :
    q1oh d a b &&& m = 0 ∨ q1oh d a b &&& m = m ∨
      q1oh d a b &&& m = a &&& m ∨ q1oh d a b &&& m = b &&& m := by
  rw [qqh]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := qfn m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha | ha) | (hb | hb) <;> cases d <;>
    simp [q1oh, *, top1, top2, right1, right2]
def q56 (m : Nat) (s : Finset Nat) := insert 0 (insert m (qdm m s))
theorem qdt {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat)
    (submask : mask &&& m = m) (properGoal : ¬ qlb m goal) :
    ∃ n, n + (q1o5 m s).card ≤ k ∧ qnr m (goal &&& m) n t (q56 m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0, ?_, ?_⟩
    · simp only [q1o5, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ q56 m {goal}
      simp [q56, qdm]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n, cap, built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [q1qk nn] at cap
    have card := q1qn m a u
    have old : a &&& m ∈ q56 m (insert a u) := by simp [q56, q1qh]
    by_cases f : qlb m a
    · have ff := (q1qg submask a).mpr f
      simp only [f, ff, ite_true] at cap card
      refine ⟨n, by omega, qay (Nat.le_succ t) (qi1 ?_ built)⟩
      intro w hw
      simp only [q56, q1qh, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (q1qg submask a).mp f
      simp only [f, nf, ite_false] at cap card
      refine ⟨n + 1, by omega, Or.inr (Or.inl ⟨_, old, qi1 ?_ built⟩)⟩
      intro w hw
      simp only [q56, q1qh, Finset.mem_insert] at hw ⊢
      rw [q1p8 submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := q1oh d a b
    obtain ⟨n, cap, built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (q1o5 m (insert v u)).card ≤ k at cap
    rw [q1qk nn] at cap
    have ca := q1qn m a (insert b u)
    have cb := q1qn m b u
    by_cases simple : qlb m a ∨ qlb m b
    · have budget : n + (q1o5 m (insert a (insert b u))).card ≤ k + 1 := by
        by_cases fa : qlb m a <;> by_cases fb : qlb m b <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | have vf : qlb m v := q1qc fa fb; simp only [vf, ite_true] at cap; omega | omega | tauto
      refine ⟨n, budget, qi1 ?_ built⟩
      intro w hw
      simp only [q56, q1qh, Finset.mem_insert] at hw ⊢
      rcases hw with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := qtk (d := d) simple
        tauto
      · tauto
    · have fa : ¬qlb m a := fun h => simple (Or.inl h)
      have fb : ¬qlb m b := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have ha : a &&& m ∈ q56 m (insert a (insert b u)) := by simp [q56, q1qh]
      have hb : b &&& m ∈ q56 m (insert a (insert b u)) := by simp [q56, q1qh]
      have sub : q56 m (insert v u) ⊆ insert (q1oh d (a &&& m) (b &&& m))
          (q56 m (insert a (insert b u))) := by
        intro w hw
        simp only [q56, q1qh, Finset.mem_insert] at hw ⊢
        rw [qqh] at hw
        tauto
      refine ⟨n + 1, by omega, ?_⟩
      cases t with
      | zero => exact Or.inr ⟨a &&& m, ha, b &&& m, hb, d, qi1 sub built⟩
      | succ t => exact Or.inr (Or.inr ⟨a &&& m, ha, b &&& m, hb, d, qi1 sub built⟩)
theorem q46 {mask : Nat} {bank : List Nat} {v : Nat} :
    qlm mask bank v = true ↔ qcb mask bank v := by
  simp [qlm, qcb, or_assoc]
theorem q6 {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : q6j mask bank v a b = true) : qe9 mask bank v := by
  simp only [q6j, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, q46] at h
  exact ⟨a, b, h.1.1, h.1.2, h.2⟩
theorem q9 {mask : Nat} {bank : List Nat} {v a : Nat}
    (h : qcd mask bank v a = true) : qja mask bank v := by
  simp only [qcd, Bool.and_eq_true, beq_iff_eq, q46] at h
  exact ⟨a, h.1, h.2⟩
theorem q3 (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) :
    let r := q5u mask needed recipes bank
    qiq mask bank r.2 r.1 := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change
      (let v := w &&& mask
       let res :=
         if needed.contains v && !qlm mask bank v then
           if q6j mask bank v (a &&& mask) (b &&& mask) then
             let r := q5u mask needed recipes (v :: bank)
             (v :: r.1, r.2)
           else if qcd mask bank v (a &&& mask) then
             let r := q5u mask needed recipes (v :: bank)
             (v :: r.1, r.2 + 1)
           else q5u mask needed recipes bank
         else q5u mask needed recipes bank
       qiq mask bank res.2 res.1)
    dsimp only
    split
    · split
      · rename_i _ hm
        have htl := ih ((w &&& mask) :: bank)
        have hgm := q6 hm
        dsimp only at htl ⊢
        cases hr : (q5u mask needed recipes ((w &&& mask) :: bank)).2 with
        | zero => rw [hr] at htl; exact ⟨hgm, htl⟩
        | succ n => rw [hr] at htl; exact Or.inl ⟨hgm, htl⟩
      · split
        · rename_i _ _ hn
          exact Or.inr ⟨q9 hn, ih ((w &&& mask) :: bank)⟩
        · exact ih bank
    · exact ih bank
theorem q9m (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    qpe mask words = (q1o5 mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : q14u mask w = true ↔ qlb mask w := by
      simp [q14u, qlb]
    change (if q14u mask w then qpe mask ws + 1 else qpe mask ws) = _
    rw [List.toFinset_cons, q1qk fresh, ih nd.2]
    by_cases h : qlb mask w
    · simp [h, bool.mpr h]
    · have no : q14u mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
theorem qbb {mask nb1 nb2 : Nat} {roots first second : List Nat}
    (left : qiq mask roots nb1 first)
    (right : qiq mask (first ++ roots) nb2 second) :
    qiq mask roots (nb1 + nb2) (first ++ second) := by
  have permWeak {nb : Nat} {bank other vals : List Nat} (perm : bank.Perm other)
      (h : qiq mask bank nb vals) : qiq mask other nb vals :=
    qa2 (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h
  induction first generalizing roots nb1 with
  | nil => exact q3o (Nat.le_add_left nb2 nb1) right
  | cons w ws ih =>
    have right' : qiq mask (ws ++ w :: roots) nb2 second :=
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
theorem q49 {mask goal n t : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : qnr mask goal n t pool) (supply : ∀ w ∈ pool, qcb mask bank w) :
    ∃ values, values.length ≤ n ∧ qiq mask bank t values ∧
      qcb mask (values ++ bank) goal := by
  induction n generalizing t pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have addMono {w : Nat} (g : qe9 mask bank w)
        (tail : qnr mask goal n t (insert w pool)) :
        ∃ values, values.length ≤ n + 1 ∧ qiq mask bank t values ∧
          qcb mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, qcb mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact q4p (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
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
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [q1oh]⟩ h
    | succ t =>
      rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
      · obtain ⟨values, cap, build, hit⟩ := ih h supply
        exact ⟨values, by omega, build, hit⟩
      · have growing : ∀ v ∈ insert (mask ^^^ a) pool, qcb mask ((mask ^^^ a) :: bank) v := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inr (Or.inr List.mem_cons_self)
          · exact q4p (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
        obtain ⟨values, budget, build, hit⟩ := ih h growing
        refine ⟨(mask ^^^ a) :: values, by simp only [List.length_cons]; omega,
          Or.inr ⟨⟨a, supply a ha, rfl⟩, build⟩, ?_⟩
        rcases hit with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [q1oh]⟩ h
theorem q18 {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {bound : (Nat × Nat × List Nat × Nat × Nat)}
    (known : q1pv bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1)
    (submask : mask &&& bound.2.1 = bound.2.1)
    (viable : qo4 mask target state) :
    qfx target state bound = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k remNot ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let r := q5u cut (qe3 cut stock ws history) history.reverse stock
  change (decide (remNot ≤ boundNb) && (target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - qpe cut ws < minimum then
      if (qih cut stock ws).length + (fuel - qpe cut ws) < minimum then
        if (qe3 cut stock ws history).length + (fuel - qpe cut ws) < minimum then
          decide (r.2 + remNot ≤ boundNb) &&
            decide (r.1.length + (fuel - qpe cut ws) < minimum) &&
            ws.all (fun w => qlm cut (r.1 ++ stock) (w &&& cut))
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
  have pn : ¬qlb cut target := by simpa [qlb, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := qdt live cut submask pn
  rw [← q9m cut nd] at hn
  change n + qpe cut ws ≤ k at hn
  have supply : ∀ w ∈ q56 cut ws.toFinset, qcb cut (r.1 ++ stock) w := by
    intro w hw
    simp only [q56, qdm, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact q46.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := q49 build supply
  have rBuilt : qiq cut stock r.2 r.1 := q3 cut _ history.reverse stock
  have both := q3o notFit (qbb rBuilt built)
  have hit : qcb cut ((r.1 ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact q4p (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (r.1 ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem qp {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (known : q1pa bounds) (submask : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (viable : qo4 mask target state) :
    qdb target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (qfx target state bound || qdb target bounds state) = false
    rw [q18 (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
def qi3 (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem qwe (f : (Fin rows → Bool)) (i : Fin rows) :
    (qi3 f).getLsbD i.val = f i := by
  simp only [qi3, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem qvk (a b : (Fin rows → Bool)) :
    qi3 (fun i => a i && b i) = qi3 a &&& qi3 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, qwe a ⟨i, hi⟩, qwe b ⟨i, hi⟩, qwe _ ⟨i, hi⟩]
theorem q145 (a b : (Fin rows → Bool)) :
    qi3 (fun i => a i || b i) = qi3 a ||| qi3 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, qwe a ⟨i, hi⟩, qwe b ⟨i, hi⟩, qwe _ ⟨i, hi⟩]
def qw3 (f : (Fin rows → Bool)) : Nat := (qi3 f).toNat
def q1h5 (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  qw3 fun i => word.testBit (sourceIndex i).val
theorem qwi : qw3 (fun _ : Fin rows => false) = 0 := by
  have eq : qi3 (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [qwe _ ⟨i, hi⟩]
    simp
  simp [qw3, eq]
theorem qi2 (sourceIndex : Fin rows → Fin rows) : q1h5 sourceIndex 0 = 0 := by
  simpa [q1h5] using (qwi (rows := rows))
theorem qlj (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1h5 sourceIndex (a &&& b) = q1h5 sourceIndex a &&& q1h5 sourceIndex b := by
  simp only [q1h5, Nat.testBit_and, qw3, qvk, BitVec.toNat_and]
theorem qx6 (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1h5 sourceIndex (a ||| b) = q1h5 sourceIndex a ||| q1h5 sourceIndex b := by
  simp only [q1h5, Nat.testBit_or, qw3, q145, BitVec.toNat_or]
theorem qlw (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1h5 sourceIndex (a ^^^ b) = q1h5 sourceIndex a ^^^ q1h5 sourceIndex b := by
  have eq : qi3 (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      qi3 (fun i => a.testBit (sourceIndex i).val) ^^^
      qi3 (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, qwe _ ⟨i, hi⟩, qwe _ ⟨i, hi⟩, qwe _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [q1h5, qw3, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem q5 (sourceIndex : Fin rows → Fin rows)
    {nb oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : q1pv nb oldMask bank src minimum)
    (masks : q1h5 sourceIndex newMask = oldMask)
    (goal : q1h5 sourceIndex dst = src)
    (supply : ∀ w ∈ roots, qcb oldMask bank (q1h5 sourceIndex w)) :
    q1pv nb newMask roots dst minimum := by
  apply qyf (q1h5 sourceIndex) (qi2 sourceIndex) masks
    (fun w => by rw [qlw, masks]) (qlj sourceIndex) (qx6 sourceIndex) supply
  rwa [goal]
theorem qjs (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (q1h5 sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  qwe _ i
theorem q72 (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (q1h5 sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (qi3 _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem qjn (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : q1p7 (q1d9 rows) a) (bb : q1p7 (q1d9 rows) b)
    (eq : q1h5 sourceIndex a = q1h5 sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [qjs, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, q1d9, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
theorem q1kj (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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
theorem q1px (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1pi (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1qj (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1qm (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
def qj3 (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem qm9 {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : qj3 goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := q1oh op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (qea tail).2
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
    · exact q1kj goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q1px a b e i h1 h2 h3) (fun e i h1 h2 h3 => q1pi a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact q1kj goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q1qj a b e i h1 h2 h3) (fun e i h1 h2 h3 => q1qm a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)
theorem qfq {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
        · exact ⟨a, Finset.mem_insert_self .., q1px a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q1pi a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., q1qj a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q1qm a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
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
def qj4 (w : (Nat × Nat × Nat)) : Nat := w.1
def qkf (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
def q50 (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p && !w.testBit n) &&
    stock.all (fun x => x == w || !x.testBit p || x.testBit n)
theorem qr {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : qkf mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    qj4 entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [qkf, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp, mn⟩, tp⟩, tn⟩, unequal⟩, rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, q14w p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [qj4, e] using hx)
    simpa [hw, q14w] using h
  have agree := qoa live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [q14w, tp, falseBit] at agree
theorem q1 {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : q50 mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    qj4 entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [q50, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, _⟩, tp⟩, tn⟩, _⟩, rest⟩ := ok
  have falseBit : target.testBit n = false := by simpa using tn
  obtain ⟨u, hu, up, un⟩ := qfq live tp falseBit
  have h := List.all_eq_true.mp rest u (sub u hu)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', up, un] at h
  rcases h with (rfl | h) | h
  · exact hu
  · simp at h
  · simp at h
theorem q4 {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : witnesses.all (q50 mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    (witnesses.map qj4).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact q1 (List.all_eq_true.mp ok entry mem) sub live
theorem qa {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : qmo mask target)
    (masked : ∀ w ∈ stock, q1p7 mask w)
    (ok : witnesses.all (q50 mask target stock) = true)
    (bound : minimum ≤ (witnesses.map qj4).toFinset.card - 1) :
    q1pv 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q1j masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have card := Finset.card_le_card (q4 ok sub live)
  have size := (qea live).2
  omega
theorem qo {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : qmo mask target)
    (masked : ∀ w ∈ stock, q1p7 mask w)
    (ok : witnesses.all (q50 mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : qmo cut (target &&& cut))
    (supplies : ∀ w ∈ stock, qcb cut cutStock (w &&& cut))
    (known : q1pv 0 cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (q1o5 cut (witnesses.map qj4).toFinset).card) :
    q1pv 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q1j masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have subW := q4 ok sub live
  have subFlat : q1o5 cut (witnesses.map qj4).toFinset ⊆ q1o5 cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬qlb cut target := by simpa [qlb, qmo] using cutProper
  obtain ⟨n, budget, built⟩ := qdt live cut submask pf
  have starts : ∀ w ∈ q56 cut S, qcb cut cutStock w := by
    intro w hw
    simp only [q56, qdm, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys, len, built', out⟩ := q49 built starts
  have lower := known ys built' out
  omega
def q47 (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
def q1jr (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ q1h5 select mask = mask ∧ q1h5 select goal = goal
def q1ni (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def qq8 (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem qcg : qq8 (fun _ => 0) := by
  simp [qq8]
theorem qig {f g : Nat → Nat} (hf : qq8 f) (hg : qq8 g) :
    qq8 (fun w => f w ||| g w) := by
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
theorem qct (mask n : Nat) : qq8 (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem q67 (mask n : Nat) : qq8 (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem q8z (move : (List (Nat × Nat) × List (Nat × Nat))) : qq8 (q1ni move) := by
  obtain ⟨left, right⟩ := move
  unfold q1ni
  apply qig
  · induction left with
    | nil => exact qcg
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qig (qct part count) ih
  · induction right with
    | nil => exact qcg
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qig (q67 part count) ih
def q1m4 (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (q1ni step w)) move) w
theorem qhr : qq8 id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem qda {f g : Nat → Nat} (hf : qq8 f) (hg : qq8 g) :
    qq8 (fun w => f (g w)) := by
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
theorem q9e (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : qq8 (q1m4 move) := by
  induction move with
  | nil => exact qhr
  | cons op ops ih =>
    change qq8 (fun w => q1m4 ops (q1ni op w))
    exact qda ih (q8z op)
theorem qaz (select : Fin rows → Fin rows) : qq8 (q1h5 select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (q1h5 select w).testBit ii.val = true ↔ _
    rw [qjs]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (q1h5 select (2 ^ (select ii).val)).testBit ii.val = true
      rw [qjs, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (q1h5 select (2^j)).testBit ii.val = true at bit
      rw [qjs, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [q72 _ _ _ (Nat.le_of_not_gt inside)]
    simp [q72 _ _ _ (Nat.le_of_not_gt inside)]
theorem qv {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : q1p7 (q1d9 rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q1m4 move (2 ^ i.val) = q1h5 select (2 ^ i.val))
    {w : Nat} (masked : q1p7 mask w) : q1m4 move w = q1h5 select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [q9e, qaz]
  have source {j : Nat} (bit : w.testBit j = true) :
      q1m4 move (2^j) = q1h5 select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, q1d9, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem qel {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      q1h5 select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (q1h5 select (2 ^ j.val)).testBit pos.val = _
    rw [qjs, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [q72 _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem q48 {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : q1p7 (q1d9 rows) mask)
    (gm : q1p7 mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q1m4 move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : q1m4 move mask = mask) (sameGoal : q1m4 move goal = goal) :
    q1jr mask goal select ∧ ∀ w, q1p7 mask w → q1m4 move w = q1h5 select w := by
  have agree {w : Nat} (hw : q1p7 mask w) : q1m4 move w = q1h5 select w :=
    qv bm (fun i h => (basis i h).trans (qel left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [q1p7])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem qhl {mask w : Nat} (bm : q1p7 (q1d9 rows) mask)
    (bw : q1p7 mask w) : q1p7 (q1d9 rows) w := by
  unfold q1p7 at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem q3v {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : q1jr mask goal select) (maskBounds : q1p7 (q1d9 rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, q1p7 mask w) :
    LiveWord mask goal k t (S.image (q1h5 select)) := by
  let f := q1h5 select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : q1p7 mask a) (mb : q1p7 mask b) :
      f a = f b → a = b :=
    qjn select auto.1 (qhl maskBounds ma) (qhl maskBounds mb)
  have proper {a : Nat} (ma : q1p7 mask a) (ha : qmo mask a) :
      qmo mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [q1p7]) (eq.trans (qi2 select).symm)),
      fun eq => ha.2 (inj ma (by simp [q1p7]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : q1p7 mask v)
      (ms : ∀ w ∈ S, q1p7 mask w) : f v ∉ S.image f := by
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
    have mv : q1p7 mask v := by
      apply qnx (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, q1p7 mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change q1h5 select (mask ^^^ a) = _
      rw [qlw, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := q1oh op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : q1p7 mask v := by
      apply qnx (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, q1oh]⟩
    have hnew : ∀ w ∈ insert v U, q1p7 mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = q1oh op (f a) (f b) := by
      cases op
      · exact qlj ..
      · exact qx6 ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht
def qeo (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => qo8 (q1m4 m w) next) ws
theorem qmu {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, q1m4 m w = q1h5 select w) :
    (qeo m ws).toFinset = ws.toFinset.image (q1h5 select) := by
  induction ws with
  | nil => simp [qeo]
  | cons w ws ih =>
    change (qo8 (q1m4 m w) (qeo m ws)).toFinset = _
    rw [q9r, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def q13h (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0
def quu (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows
theorem qfw (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (quu w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (quu w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]
def qu9 (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := quu w chart.val
def q1hi (mask goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, mask.testBit (q13h chart i.val) = true ∧ goal.testBit (q13h chart i.val) = true) ∧
  (∀ i : Fin 12, mask.testBit (q13h chart (12 + i.val)) = true ∧ goal.testBit (q13h chart (12 + i.val)) = false)
def qky (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (q1hi mask goal c) (by unfold q1hi; infer_instance)
theorem qdp {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : qky mask goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    q1hi mask goal c := by
  subst chart
  unfold q1hi
  exact of_decide_eq_true ok
theorem qga (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (qu9 chart w).testBit i = w.testBit (q13h chart i) := by
  exact qfw w chart.val i (by rw [chart.property]; exact hi)
theorem qh4 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1hi mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (q13h chart i) = true := (ok.1 ⟨i, hi⟩).1
theorem q19w {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1hi mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (q13h chart i) = true := (ok.1 ⟨i, hi⟩).2
theorem qgs {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1hi mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (q13h chart (12 + i)) = true := (ok.2 ⟨i, hi⟩).1
theorem q1en {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1hi mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (q13h chart (12 + i)) = false := (ok.2 ⟨i, hi⟩).2
theorem q4o {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : q1hi mask goal chart) (nd : ws.Nodup) (kw : qj3 goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (qu9 chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (q13h chart p) (q13h chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (qu9 chart w))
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
      exact (rectangle _ _ _ _ (q19w ok hp) (q19w ok hp') (q1en ok hn)
        (q1en ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (q19w ok (show q / 12 < 12 by omega))
        (q1en ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (q19w ok hp) (q1en ok hn)).2
      change (label (q / 12) (q % 12)).testBit (q13h chart (q / 12)) = true ∧
        (label (q / 12) (q % 12)).testBit (q13h chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (qu9 chart w) (q / 12) (q % 12) hp hn
        ((qga chart w (by omega)).trans h.1)
        ((qga chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw
theorem qof {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : q1hi mask goal chart) (tight : ws.length = fuel + 1)
    (viable : qo4 mask goal (fuel, 0, ws, [])) : PackedRect.rectOK1 (ws.map (qu9 chart)) = true := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qea live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 0 ≤ k + 1 at card
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  exact q4o ok nd (qm9 live hk)
def qmk (mask : Nat) (sign : Nat → Bool) (w : Nat) : Nat :=
  if sign w then mask ^^^ w else w
def q14 (mask goal : Nat) (ws : Finset Nat) (sign : Nat → Bool) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ ws ∧ (qmk mask sign (f e i)).testBit e = true ∧
        (qmk mask sign (f e i)).testBit i = false) ∧
    (∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
theorem q5g (mask goal : Nat) (D D' : Finset Nat) (sign sign' : Nat → Bool)
    (u v w : Nat) (c : Nat → Nat → Bool) (f : Nat → Nat → Nat)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D ∧ sign x = sign' x)
    (hf : ∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ D' ∧ (qmk mask sign' (f e i)).testBit e = true ∧
        (qmk mask sign' (f e i)).testBit i = false)
    (hr : ∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qmk mask sign' w).testBit e = true → (qmk mask sign' w).testBit i = false →
      c e i = true → (qmk mask sign u).testBit e = true ∧ (qmk mask sign u).testBit i = false)
    (hcv : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qmk mask sign' w).testBit e = true → (qmk mask sign' w).testBit i = false →
      c e i = false → (qmk mask sign v).testBit e = true ∧ (qmk mask sign v).testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    q14 mask goal D sign := by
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
      exact ⟨hmem, by simpa [qmk, hsg] using h2, by simpa [qmk, hsg] using h3⟩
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
theorem q1ji (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hai : a.testBit i <;> cases hbi : b.testBit i <;> simp_all
theorem q1l2 (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q1pn (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> simp_all
theorem q1pc (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q1n {mask goal : Nat} {k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (tight : S.card + t = k + 1) :
    ∃ sign : Nat → Bool, q14 mask goal S sign := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, _⟩ := live
    refine ⟨fun _ => false, fun _ _ => goal, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    intro e i _ he _ hi
    exact ⟨by simp, by simpa [qmk] using he, by simpa [qmk] using hi⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, rfl, rfl, pa, fresh, tail⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · let v := mask ^^^ a
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have tailSize := (qea tail).2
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
          (qmk mask sign a).testBit r = (qmk mask sign' v).testBit r := by
        simp only [qmk, sign, ite_true, v]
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
            by simpa [qmk, sign, hne] using h2,
            by simpa [qmk, sign, hne] using h3⟩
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
    · let v := q1oh op a b
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have vB : v ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
      have tailSize := (qea tail).2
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
        have hwa : qmk mask sign a = a := by simp [qmk, hsa, hs]
        have hwb : qmk mask sign b = b := by simp [qmk, hsb, hs]
        have hwv : qmk mask sign' v = q1oh op a b := by simp [qmk, s, hs, v]
        cases op
        · exact q5g mask goal _ _ sign sign' a b v (fun _ i => !(a.testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1px a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1pi a b e i h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
        · exact q5g mask goal _ _ sign sign' a b v (fun e _ => a.testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1qj a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1qm a b e i h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
      | true =>
        have hwa : qmk mask sign a = mask ^^^ a := by simp [qmk, hsa, hs]
        have hwb : qmk mask sign b = mask ^^^ b := by simp [qmk, hsb, hs]
        have hwv : qmk mask sign' v = mask ^^^ q1oh op a b := by simp [qmk, s, hs, v]
        cases op
        · exact q5g mask goal _ _ sign sign' a b v (fun e _ => (mask ^^^ a).testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1ji mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1l2 mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
        · exact q5g mask goal _ _ sign sign' a b v (fun _ i => !((mask ^^^ a).testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1pn mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1pc mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
theorem q2 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    {ws : List Nat} {sign : Nat → Bool}
    (ok : q1hi mask goal chart) (nd : ws.Nodup) (kw : q14 mask goal ws.toFinset sign) :
    PackedRect.avOK1Cov (ws.map (fun w => PackedRect.rectW (qu9 chart (qmk mask sign w)))) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (q13h chart p) (q13h chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (qu9 chart (qmk mask sign w)))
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
      exact (rectangle _ _ _ _ (qh4 ok hp) (q19w ok hp) (qh4 ok hp') (q19w ok hp')
        (qgs ok hn) (q1en ok hn) (qgs ok hn') (q1en ok hn')
        (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt q (by decide)
      have member := (good _ _ (qh4 ok hp) (q19w ok hp) (qgs ok hn) (q1en ok hn)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (qh4 ok hp) (q19w ok hp) (qgs ok hn) (q1en ok hn)).2
      change (qmk mask sign (label (q / 12) (q % 12))).testBit (q13h chart (q / 12)) = true ∧
        (qmk mask sign (label (q / 12) (q % 12))).testBit (q13h chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (qu9 chart (qmk mask sign w)) (q / 12) (q % 12) hp hn
        ((qga chart _ (by omega)).trans h.1)
        ((qga chart _ (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1Cov_sound partition
  simpa only [List.map_map, Function.comp_def, part] using hw
def qha {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem q8q {α : Type} (word : Nat) (cont : Nat → α) :
    qha word cont = cont word := by cases word <;> rfl
def qbl (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => qha w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem q4m (words : List Nat) (cont : List Nat → Bool) :
    qbl words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change qha w (fun v => qbl ws (fun rest => cont (v :: rest))) = _
    rw [q8q, ih]
def q4j (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    qha (fuel - qpe mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        qbl (qih mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            qbl (qcf mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                let r := q5u mask needed history.reverse stock
                qbl r.1 (fun replay =>
                  decide (r.2 + remNot ≤ boundNb) && decide (replay.length + remaining < lower) &&
                    ws.all (fun w => qlm mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)
theorem q16 (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) :
    q4j target state bound = qfx target state bound := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, mask, stock, lower, goal⟩ := bound
  simp [q4j, qfx, q4m, q8q, Nat.blt_eq]
def q3p (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => q4j target state bound || later) bounds
theorem q1a (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    q3p target bounds state = qdb target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (q4j target state bound || q3p target bounds state) =
      (qfx target state bound || qdb target bounds state)
    rw [q16, ih]
def q69 (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (qj4 entry))
def qzf (mask : Nat) (stock : List Nat) (fuel remNot : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (qxy stock fuel remNot token) else none
      else (previous (parent - 1)).bind (qog mask token)) (fuel + 1)) i
def q1q0 (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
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
               | some m => saved.2.2.1 == qeo m state.2.2.1
def qgh (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      qha (p &&& w) (fun up =>
        qha (n &&& w) (fun down =>
          rest up down &&
            qha (p ^^^ up) (fun offP =>
              qha (if directed then n else n ^^^ down) (rest offP))))) ws
theorem qn3 {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem qy {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : qgh directed ws positive negative = false) :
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
      qha (positive &&& w) (fun up =>
        qha (negative &&& w) (fun down =>
          qgh directed ws up down &&
            qha (positive ^^^ up) (fun offP =>
              qha (if directed then negative else negative ^^^ down)
                (qgh directed ws offP))))) = false at fail
    simp only [q8q, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p, n, hp, hn, agree⟩ := ih off
      have hp' := qn3 hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply qn3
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
theorem q2q {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : q1p7 mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    qgh directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : qgh directed ws goal (mask ^^^ goal) = false := by
    cases h : qgh directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, agree⟩ := qy openPair
  have pm := q81 goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => q81 goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := qoa live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode, q14w] using agree w (List.mem_toFinset.mp hw))
    simp [q14w, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w, hw, a, b⟩ := qfq live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same
def qnb (ws : List Nat) : Nat → Nat → (Nat × Nat) :=
  List.rec
    (fun p n => if Nat.beq p 0 || Nat.beq n 0 then (0, 0) else (p, n))
    (fun w _ rest p n =>
      if Nat.beq p 0 || Nat.beq n 0 then (0, 0)
      else
        qha (p &&& w) (fun up =>
          qha (n &&& w) (fun down =>
            let r1 := rest up down
            qha (p ^^^ up) (fun offP =>
              let r2 := rest offP n
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))) ws
theorem q3t {ws : List Nat} {positive negative : Nat} :
    (∀ p, (qnb ws positive negative).1.testBit p = true →
      ∃ n, positive.testBit p = true ∧ negative.testBit n = true ∧
        ∀ w ∈ ws, w.testBit p = true → w.testBit n = true) ∧
    (∀ n, (qnb ws positive negative).2.testBit n = true →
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
        else qha (positive &&& w) (fun up =>
          qha (negative &&& w) (fun down =>
            let r1 := qnb ws up down
            qha (positive ^^^ up) (fun offP =>
              let r2 := qnb ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).1.testBit p = true at hp
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, q8q, Nat.testBit_or, Bool.or_eq_true] at hp
        rcases hp with h1 | h2
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).1 p h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨n, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).1 p h2
          have hpo := qn3 hp'
          refine ⟨n, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hp
    · intro n hn
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0)
        else qha (positive &&& w) (fun up =>
          qha (negative &&& w) (fun down =>
            let r1 := qnb ws up down
            qha (positive ^^^ up) (fun offP =>
              let r2 := qnb ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).2.testBit n = true at hn
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, q8q, Nat.testBit_or, Bool.or_eq_true] at hn
        rcases hn with h1 | h2
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).2 n h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨p, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).2 n h2
          have hpo := qn3 hp'
          refine ⟨p, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hn
theorem q2l {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
        obtain ⟨w, hw, wp, wn⟩ := qfq tail hp hn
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
          cases op <;> simp only [q1oh, Bool.false_eq_true, ite_true, ite_false,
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
              · exact ⟨a, Finset.mem_insert_self .., q1px a b p n wp wn (by simp [ha])⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q1pi a b p n wp wn (by cases h' : a.testBit n <;> simp_all)⟩
            · by_cases ha : a.testBit p = true
              · exact ⟨a, Finset.mem_insert_self .., q1qj a b p n wp wn ha⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q1qm a b p n wp wn (by cases h' : a.testBit p <;> simp_all)⟩
          · exact Or.inl ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU), wp, wn⟩
        · exact Or.inr hneg
theorem qbq {mask goal : Nat} {ws : List Nat} {k : Nat}
    (goalMask : q1p7 mask goal) (live : LiveWord mask goal k 1 ws.toFinset) :
    let miss := qnb ws goal (mask ^^^ goal)
    qgh true ws miss.2 miss.1 = true := by
  dsimp only
  by_contra fail
  have openPair : qgh true ws (qnb ws goal (mask ^^^ goal)).2
      (qnb ws goal (mask ^^^ goal)).1 = false := by
    cases h : qgh true ws (qnb ws goal (mask ^^^ goal)).2
        (qnb ws goal (mask ^^^ goal)).1 <;> simp_all
  obtain ⟨n1, p2, hn1, hp2, hfall⟩ := qy openPair
  obtain ⟨p1, hp1, hmn1, hall1⟩ := (q3t (ws := ws) (positive := goal) (negative := mask ^^^ goal)).2 n1 hn1
  obtain ⟨n2, hp2g, hmn2, hall2⟩ := (q3t (ws := ws) (positive := goal) (negative := mask ^^^ goal)).1 p2 hp2
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => q81 goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have xn1 := negInfo hmn1
  have xn2 := negInfo hmn2
  obtain ⟨h, hmono, hsep⟩ := q2l live
  have hn1_h : h.testBit n1 = true := by
    rcases hsep p1 n1 (q81 goalMask hp1) hp1 xn1.1 xn1.2 with ⟨w, hw, wp, wn⟩ | ⟨_, h1⟩
    · have := hall1 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h1
  have hp2_h : h.testBit p2 = false := by
    rcases hsep p2 n2 (q81 goalMask hp2g) hp2g xn2.1 xn2.2 with ⟨w, hw, wp, wn⟩ | ⟨h0, _⟩
    · have := hall2 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h0
  have hcont := hmono n1 p2 (fun w hw => by simpa using hfall w (List.mem_toFinset.mp hw)) hn1_h
  simp [hp2_h] at hcont
def qtf (ws : List Nat) (idx p n seenP seenN : Nat) (acc : Nat × Nat) : Nat × Nat :=
  if Nat.beq p 0 || Nat.beq n 0 then acc
  else match ws with
  | [] => (acc.1 ||| seenP, acc.2 ||| seenN)
  | w :: rest =>
    qha (p &&& w) fun p1 =>
      qha (n &&& w) fun n1 =>
        qha (p ^^^ p1) fun p0 =>
          qha (n ^^^ n1) fun n0 =>
            let a1 := qtf rest (idx + 1) p1 n1 seenP seenN acc
            let a2 := qtf rest (idx + 1) p0 n0 seenP seenN a1
            if Nat.beq seenP 0 && Nat.beq seenN 0 then
              let bit := 1 <<< idx
              let a3 := qtf rest (idx + 1) p1 n0 bit 0 a2
              qtf rest (idx + 1) p0 n1 0 bit a3
            else a2
def qb (mask : Nat) (c : { rows : List Nat // rows.length = 24 })
    (fpMask fnMask : Nat) : List Nat → Nat → Nat → (List Nat → Bool) → Bool
  | [], _, _, k => k []
  | w :: rest, idx, ambig, k =>
    if fpMask.testBit idx then
      qha (PackedRect.rectW (qu9 c w)) fun rw =>
        qb mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if fnMask.testBit idx then
      qha (PackedRect.rectW (qu9 c (mask ^^^ w))) fun rw =>
        qb mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if ambig == 0 then false
    else
      qha (PackedRect.rectW (qu9 c w)) fun rwP =>
        qha (PackedRect.rectW (qu9 c (mask ^^^ w))) fun rwN =>
          qb mask c fpMask fnMask rest (idx + 1) (ambig - 1) (fun tl => k (rwP :: tl) && k (rwN :: tl))
def q7l (mask goal : Nat) (c : { rows : List Nat // rows.length = 24 }) (ws : List Nat) : Bool :=
  let u := qtf ws 0 goal (mask ^^^ goal) 0 0 (0, 0)
  if !Nat.beq (u.1 &&& u.2) 0 then true
  else qb mask c u.1 u.2 ws 0 4 (fun rws => !PackedRect.avOK1Cov rws)
theorem q73 {mask : Nat} {all : List Nat} {sign : Nat → Bool} {f : Nat → Nat → Nat}
    {ws : List Nat} {idx p n seenP seenN : Nat} {acc : Nat × Nat}
    (hDrop : all.drop idx = ws)
    (hAcc : (∀ j, acc.1.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, acc.2.testBit j = true → sign (all.getD j 0) = true))
    (hAct : ∀ p' n', p.testBit p' = true → n.testBit n' = true →
      (seenP = 0 ∧ seenN = 0 →
        f p' n' ∈ ws ∧ mask.testBit p' = true ∧ mask.testBit n' = true ∧
        (qmk mask sign (f p' n')).testBit p' = true ∧
        (qmk mask sign (f p' n')).testBit n' = false) ∧
      ((seenP ≠ 0 ∨ seenN ≠ 0) →
        (∀ u ∈ ws, u.testBit p' = u.testBit n') →
        (∀ j, seenP.testBit j = true → sign (all.getD j 0) = false) ∧
        (∀ j, seenN.testBit j = true → sign (all.getD j 0) = true))) :
    (∀ j, (qtf ws idx p n seenP seenN acc).1.testBit j = true → sign (all.getD j 0) = false) ∧
    (∀ j, (qtf ws idx p n seenP seenN acc).2.testBit j = true → sign (all.getD j 0) = true) := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! hall
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i; simp [hall i]
  have sepNe {u : Nat} {p' n' : Nat} (hmp : mask.testBit p' = true) (hmn : mask.testBit n' = true)
      (h1 : (qmk mask sign u).testBit p' = true)
      (h2 : (qmk mask sign u).testBit n' = false)
      (heq : u.testBit p' = u.testBit n') : False := by
    cases hs : sign u <;> simp only [qmk, hs, Bool.false_eq_true, ite_false, ite_true,
      Nat.testBit_xor, hmp, hmn, heq] at h1 h2
    · exact Bool.noConfusion (h1.symm.trans h2)
    · exact Bool.noConfusion (h1.symm.trans h2)
  induction ws generalizing idx p n seenP seenN acc with
  | nil =>
    unfold qtf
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
    unfold qtf
    by_cases h0 : (Nat.beq p 0 || Nat.beq n 0) = true
    · simp only [h0, ite_true]; exact hAcc
    · simp only [h0, Bool.false_eq_true, ite_false, q8q]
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
      have hA1 : (∀ j, (qtf rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (qtf rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).2.testBit j = true →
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
      have hA2 : (∀ j, (qtf rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (qtf rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (qtf rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (qtf rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).2.testBit j = true →
            sign (all.getD j 0) = true) := by
        apply ih hDrop' hA1
        intro p' n' hp' hn'
        have hp0 := qn3 hp'
        have hn0 := qn3 hn'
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
          have hn0 := qn3 hn'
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
                simp only [qmk, hs, ite_true, Nat.testBit_xor, hmp, hp'.2] at h1
                simp at h1
            exact ⟨fun j hj => by rw [bitTest j hj, hwEq]; exact hsw, fun j hj => by simp at hj⟩)
        apply ih hDrop' hA3
        intro p' n' hp' hn'
        have hp0 := qn3 hp'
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
              simp only [qmk, hs, Bool.false_eq_true, ite_false] at h1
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
    k (xs.map (fun w => PackedRect.rectW (qu9 c (qmk mask sign w)))) = true := by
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
          simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false, q8q] at hok
          have r := ih hDrop' hok
          rcases Bool.and_eq_true_iff.mp r with ⟨rP, rN⟩
          cases hs : sign w
          · simpa [qmk, hs] using rP
          · simpa [qmk, hs] using rN
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false, ite_true, q8q] at hok
        have hs : sign w = true := by rw [← hwEq]; exact hMask.2 idx hfn
        simpa [qmk, hs] using ih hDrop' hok
    · simp only [hfp, ite_true, q8q] at hok
      have hs : sign w = false := by rw [← hwEq]; exact hMask.1 idx hfp
      simpa [qmk, hs] using ih hDrop' hok
theorem q9a {mask goal fuel : Nat} {c : { rows : List Nat // rows.length = 24 }} {ws : List Nat}
    (goalMask : q1p7 mask goal) (ok : q1hi mask goal c) (tight : ws.length = fuel)
    (viable : qo4 mask goal (fuel, 1, ws, [])) :
    q7l mask goal c ws = false := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qea live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 1 ≤ k + 1 at card
  have hk : ws.toFinset.card + 1 = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  obtain ⟨sign, skw⟩ := q1n live hk
  have rectTrue := q2 ok nd skw
  obtain ⟨f, hf, _⟩ := skw
  apply Bool.eq_false_iff.mpr
  intro hbad
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => q81 goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have hU := q73 (all := ws) (sign := sign) (f := f) (ws := ws) (idx := 0)
    (p := goal) (n := mask ^^^ goal) (seenP := 0) (seenN := 0) (acc := (0, 0))
    (by simp) ⟨fun j h => by simp at h, fun j h => by simp at h⟩ (fun p' n' hp' hn' => by
      have pm := q81 goalMask hp'
      have nm := negInfo hn'
      have fspec := hf p' n' pm hp' nm.1 nm.2
      exact ⟨fun _ => ⟨List.mem_toFinset.mp fspec.1, pm, nm.1, fspec.2.1, fspec.2.2⟩,
        fun hne _ => False.elim (hne.elim (fun h => h rfl) (fun h => h rfl))⟩)
  unfold q7l at hbad
  dsimp only at hbad
  by_cases hcon : (Nat.beq ((qtf ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
      (qtf ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0) = false
  · have hne : ((qtf ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qtf ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) ≠ 0 := by
      intro hz; simp [hz] at hcon
    have hex : ∃ j, ((qtf ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qtf ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2).testBit j = true := by
      by_contra! hall
      apply hne; apply Nat.eq_of_testBit_eq; intro i; simp [hall i]
    obtain ⟨j, hj⟩ := hex
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact Bool.noConfusion ((hU.1 j hj.1).symm.trans (hU.2 j hj.2))
  · have hzt : Nat.beq ((qtf ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qtf ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0 = true := by
      cases h : Nat.beq _ 0 <;> simp_all
    simp only [hzt, Bool.not_true, Bool.false_eq_true, ite_false] at hbad
    have contra := q0 (all := ws) (idx := 0) (by simp) hU hbad
    simp [rectTrue] at contra
def qan (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      qha tag.1 (fun up => qha tag.2 (fun down =>
        next (fun tail => k ((up, down) :: tail))))) tags) use
theorem q4e (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    qan tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a, b⟩ := tag
    change qha a (fun up => qha b (fun down =>
      qan rest (fun tail => use ((up, down) :: tail)))) = _
    simp only [q8q, ih]
def q11 (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2
def qe5 (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))
def q9k (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0, 0, 0))
    (fun tag _ more k =>
      qha (q11 directed full tag) (fun column =>
        more (fun acc =>
          qha (acc.1 ||| column) (fun once =>
            qha (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              qha (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once, twice, thrice)))))))
    tags) use
theorem q4f (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : q9k directed full tags use =
    use (tags.foldr (fun tag acc => qe5 acc (q11 directed full tag)) (0, 0, 0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change qha (q11 directed full tag) (fun column =>
      q9k directed full tags (fun acc =>
        qha (acc.1 ||| column) (fun once =>
          qha (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            qha (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once, twice, thrice)))))) = _
    simp only [q8q, ih]
    rfl
def ql1 (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      qha (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset + shift))) 8) value 0
def qc9 (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else q11 directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else q11 directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  qha ((rest ||| q11 directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [q1q1 sample.1 18 (ql1 missing)])
def qa1 (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)
theorem qg3 {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : q1p7 mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : qa1 mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code, _, check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := qoa live ((q81 masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, q14w] using pair)
    simp [q14w, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word, mem, on, off⟩ := qfq live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode, on, off] at pair
def q19e (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           !qgh true ws goal (mask ^^^ goal) ||
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (qu9 c)))
            else false)
         else
           !qgh false ws goal (mask ^^^ goal) ||
           cut state ||
           (if remNot == 1 then
              (let miss := qnb ws goal (mask ^^^ goal)
               !qgh true ws miss.2 miss.1) ||
              (if ws.length == fuel then
                 chart.any (fun c => q7l mask goal c ws)
               else false)
            else false))))
def q99 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (qu9 c)))
            else false) ||
           !qgh true ws goal (mask ^^^ goal)
         else
           cut state ||
           (if remNot == 1 then
              (if ws.length == fuel then
                 chart.any (fun c => q7l mask goal c ws)
               else false) ||
              (let miss := qnb ws goal (mask ^^^ goal)
               !qgh true ws miss.2 miss.1)
            else false) ||
           !qgh false ws goal (mask ^^^ goal))))
theorem q2x (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    q99 mask goal chart cut state = q19e mask goal chart cut state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  unfold q99 q19e
  dsimp only
  congr 1; congr 1; congr 1
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true]
    cases qgh true ws goal (mask ^^^ goal) <;> cases cut (fuel, 0, ws, history) <;> simp
  | succ r =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false]
    cases r with
    | zero =>
      simp only [beq_self_eq_true, ite_true]
      cases qgh false ws goal (mask ^^^ goal) <;> cases cut (fuel, 1, ws, history) <;>
        cases (if ws.length == fuel then chart.any (fun c => q7l mask goal c ws) else false) <;>
        cases qgh true ws (qnb ws goal (mask ^^^ goal)).2 (qnb ws goal (mask ^^^ goal)).1 <;> simp
    | succ r =>
      cases qgh false ws goal (mask ^^^ goal) <;> cases cut (fuel, r + 2, ws, history) <;> simp
def qe8 (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1
def qks (n fuel remNot token : Nat) : Bool :=
  let op := token / 4 % 3
  let nextRem := if op == 2 then remNot - 1 else remNot
  qe8 n op (token % 4) + nextRem > (fuel - 1) + 1
def q1ng (ws : List Nat) (op keep x y : Nat) : List Nat :=
  q10s (op == 2 || keep.testBit 1) y (q10s (keep.testBit 0) x ws)
def qil (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x
def q7k (mask : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (a b op keep x y out : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, remNot, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    let nextRem := if op == 2 then remNot - 1 else remNot
    some (fuel - 1, nextRem, qo8 out (q1ng ws op keep x y), (out, x, y) :: history)
theorem q1z {mask a b op keep : Nat} {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.2.1.getD a 0
    let y := state.2.2.1.getD b 0
    q7k mask state a b op keep x y (qil mask op x y) =
      qog mask (qrt a b op keep) state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨keepEq, opEq, aEq, bEq⟩ := q3w (a := a) hb hop hk
  simp only [qog, keepEq, opEq, aEq, bEq]
  rfl
def qj0 (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, q1q1 positive width i, q1q1 negative width i) :: next (i + 1)) stock) 0
def qjk (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token
def qjf (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank
def qfb (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank
def qlv (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4 * 3 * 64)) (0, 0, 0)
  let y := bank.getD (token / (4 * 3) % 64) (0, 0, 0)
  let tag := (qil mask op x.1 y.1, qil full op x.2.1 y.2.1, qil full op x.2.2 y.2.2)
  qfb tag (qjf (op == 2 || keep.testBit 1) y.1 (qjf (keep.testBit 0) x.1 bank))
def qf2 (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then qjk root token
      else qlv mask (q1d9 width) token (previous (parent - 1))) (fuel + 1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags
def qdz (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& q1d9 512) ||| (tail <<< 512)) ws
def qh1 (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n
def qll (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512 * a)) ||| (if right then 0 else 1 <<< (512 * b))
def q90 (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    qha code (fun code =>
      qha (code &&& 511) (fun p =>
        qha (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))
theorem qhu {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (qdz ws).testBit (512 * i + row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& q1d9 512) ||| (qdz ws <<< 512)).testBit (512 * i + row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [q1d9, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512 * i.succ + row := by omega
      have offset : 512 * i.succ + row - 512 = 512 * i + row := by omega
      have past : ¬ 512 * i.succ + row < 512 := by omega
      simp [crossed, offset, q1d9, Nat.testBit_two_pow_sub_one, past, ih hi]
theorem qi7 {length i : Nat} (inside : i < length) :
    (qh1 length).testBit (512 * i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (qh1 length <<< 512)).testBit (512 * i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512 * i.succ := by omega
      have offset : 512 * i.succ - 512 = 512 * i := by omega
      simp [crossed, offset, ih hi]
def q2m (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat))
    (tags : List (Nat × Nat)) : Bool :=
  let (fuel, remNot, ws, _) := state
  let n := ws.length
  (n ≤ 64) && (remNot != 0 || !ws.contains goal) &&
  qha (qdz ws) (fun packed =>
    qha (qh1 n) (fun marks =>
      qan tags (fun tags =>
    qha (q1d9 sample.2) (fun full =>
      q9k false full tags (fun normal =>
        q9k true full tags (fun tight =>
          let visit := fun a b op retains =>
            qha (ws.getD a 0) (fun x =>
              qha (ws.getD b 0) (fun y =>
                qha (qil mask op x y) (fun out =>
                  if out == 0 || out == mask || ws.contains out then true else
                    let xs := tags.getD a (0, 0)
                    let ys := tags.getD b (0, 0)
                    qha (qil full op xs.1 ys.1) (fun up =>
                      qha (qil full op xs.2 ys.2) (fun down =>
                        let nextRem := if op == 2 then remNot - 1 else remNot
                        let directed := nextRem == 0
                        qr6 0 retains (fun keep =>
                          let token := qrt a b op keep
                          if qks n fuel remNot token then true else
                            let pairs := qc9 sample full normal tight xs ys (up, down) directed op keep
                            let erased := qll a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                            if q90 mask goal packed marks erased out directed pairs then true
                            else match q7k mask state a b op keep x y out with
                            | none => true
                            | some (cfuel, crem, cws, chist) => qbl cws (fun forced =>
                              let child := (cfuel, crem, forced, chist)
                              reference token child || q99 mask goal chart cut child)))))))
          if remNot == 0 then
            let binRet := if n > fuel then 1 else if n == fuel then 3 else 4
            qr6 0 n (fun a =>
              qr6 (a + 1) (n - (a + 1)) (fun b =>
                qr6 0 2 (fun op => visit a b op binRet)))
          else
            let r := remNot - 1
            let unRet := if n + r > fuel then 0 else if n + r == fuel then 1 else 2
            let binRet := if n + r > fuel then 0 else if n + r == fuel then 1 else if n + r + 1 == fuel then 3 else 4
            qr6 0 n (fun a =>
              visit a a 2 unRet && qr6 (a + 1) (n - (a + 1)) (fun b =>
                qr6 0 2 (fun op => visit a b op binRet)))))))))
def qk3 (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem q5w {mask : Nat} {ws : List Nat} (ok : qk3 mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, q1p7 mask w := by
  simp only [qk3, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
def qeq (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat))))
    (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, remNot, ws, history) => qbl ws (fun forced =>
      qk3 mask forced && q2m mask goal chart cut
        (q1q0 count states moves links (i + 1)) (fuel, remNot, forced, history) sample (tags i))
def qc7 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel remNot : Nat) : Bool :=
  qr6 0 (2 ^ stock.length) fun token =>
    let state := qxy stock fuel remNot token
    !q69 witnesses state.2.2.1 || q19e mask goal chart cut state || reference token state
theorem qg5 {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q1p7 mask goal) (chartOK : ∀ c, chart = some c → q1hi mask goal c)
    (viable : qo4 mask goal state) (noCut : cut state = false) :
    q19e mask goal chart cut state = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  have ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qea live).2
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
      simp [q19e, fit0, hm]
    · have dir := q2q (directed := true) masked live (fun _ => rfl)
      by_cases tight : ws.length = fuel + 1
      · have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (qu9 c))) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qo4 mask goal (fuel, 0, ws, []) := viable
            have ok := qof (chartOK c opt) tight vt
            simp [ok]
        simp [q19e, fit0, hz, tight, dir, noCut, noChart]
      · simp [q19e, fit0, hz, tight, dir, noCut]
  | succ rem =>
    have hpos : fuel ≠ 0 := by
      intro hz; subst hz
      have kz : k = 0 := by omega
      subst k
      obtain ⟨h0, _, _⟩ := live
      exact Nat.succ_ne_zero rem h0
    have hne0 : (rem + 1 == 0) = false := by simp
    have hne0' : (rem + 1 != 0) = true := by simp
    have sep := q2q (directed := false) masked live (by simp)
    cases rem with
    | zero =>
      have ch1 := qbq masked live
      by_cases tight : ws.length = fuel
      · have noChart : chart.any (fun c => q7l mask goal c ws) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qo4 mask goal (fuel, 1, ws, []) := viable
            have ok := q9a masked (chartOK c opt) tight vt
            simp [ok]
        simp [q19e, fit, hpos, tight, sep, ch1, noCut, noChart]
      · simp [q19e, fit, hpos, tight, sep, ch1, noCut]
    | succ rem =>
      simp [q19e, fit, hpos, sep, noCut]
theorem q3y (w : Nat) (ws : List Nat) :
    (qo8 w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: qo8 w ws).length = _
    split <;> simp [ih]
theorem qb5 (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (q10s keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [q10s]
theorem qfs {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qog mask token state = some child)
    (wide : qks state.2.2.1.length state.1 state.2.1 token = true) :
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
  let rest := q10s b y (q10s a x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then remNot == 0 || i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qo8 z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qo8 z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  rw [← eq]
  change (qo8 z rest).length + nextRem > fuel - 1 + 1
  rw [q3y]
  have h1 := qb5 a x ws
  have h2 := qb5 b y (q10s a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 + nextRem > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
theorem qox {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ q10s keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [q10s, nd.mem_erase_iff, and_comm] using h
  · simpa [q10s] using h
theorem qh0 {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (q10s keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd
theorem q8 {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : q90 mask goal (qdz ws) (qh1 ws.length)
      (qll a b left right) out directed pairs = true) :
    qa1 mask goal directed
      (out :: q10s right (ws.getD b 0) (q10s left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code, mem, verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code, mem, ?_⟩
  simp only [q8q, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp, hn⟩, neg⟩, List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := qox (qh0 nd left (ws.getD a 0)) later
  have leftMem := qox nd rightMem.1
  obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (qll a b left right).testBit (512 * i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512 * j)).testBit (512 * i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512 * j ≠ 512 * i by omega]
    simp [qll, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := qh1 ws.length
  let signal := qdz ws
  have mark : marks.testBit (512 * i) = true := qi7 inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512 * i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, qhu inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512 * i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ qll a b left right)).testBit (512 * i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px, nx, pt, nt, Nat.testBit_and, Nat.testBit_xor, mark, omitted, p, n] at h ⊢
theorem qfg {mask goal a b op keep out : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q1p7 mask goal) (viable : qo4 mask goal child)
    (parent : state.2.2.1.Nodup) (eval : q7k mask state a b op keep
      (state.2.2.1.getD a 0) (state.2.2.1.getD b 0) out = some child) (pairs : List Nat) :
    q90 mask goal (qdz state.2.2.1) (qh1 state.2.2.1.length)
      (qll a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      ((if op == 2 then state.2.1 - 1 else state.2.1) == 0) pairs = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := q8 parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := q1ng ws op keep x y
  let nextRem := if op == 2 then remNot - 1 else remNot
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qo8 out bank, (out, x, y) :: history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h, h'] at eval
  have eq : (fuel - 1, nextRem, qo8 out bank, (out, x, y) :: history) = child := by simpa [h, h'] using eval
  subst child
  obtain ⟨nd, k, cap, live⟩ := viable
  have same : (out :: bank).toFinset = (qo8 out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, q9z]
  have openBank := qg3 (pairs := pairs) (directed := nextRem == 0) masked
    (show LiveWord mask goal k nextRem (out :: bank).toFinset by rwa [same])
    (fun h0 => beq_iff_eq.mp h0)
  exact Bool.noConfusion (closed.symm.trans openBank)
theorem qke {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {ref : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : q2m mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : qog mask (qrt a b op keep) state = some child)
    (masked : q1p7 mask goal) (viable : qo4 mask goal child) (nd : state.2.2.1.Nodup)
    (openChild : q19e mask goal chart cut child = false) :
    ref (qrt a b op keep) child = true := by
  have narrow : qks state.2.2.1.length state.1 state.2.1 (qrt a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := qfs eval h
    obtain ⟨f, rn, w, path⟩ := child
    simp [q19e, tooMany] at openChild
  have openChild' : q99 mask goal chart cut child = false := by
    rwa [q2x]
  have fuelPos : 0 < state.1 := by
    obtain ⟨f, rn, w, h⟩ := state
    change 0 < f
    by_contra hf
    have hf0 : f = 0 := by omega
    simp [qog, hf0] at eval
  obtain ⟨fuel, remNot, ws, history⟩ := state
  dsimp only at ha legal eval nd narrow fuelPos
  have notStale : ∀ {x y out : Nat},
      q7k mask (fuel, remNot, ws, history) a b op keep x y out = some child →
      (out == 0 || out == mask || ws.contains out) = false := by
    intro x y out hd
    by_contra hst
    have hst' : (out == 0 || out == mask || ws.contains out) = true := by
      cases h : (out == 0 || out == mask || ws.contains out) <;> simp_all
    unfold q7k at hd
    simp only [q7k] at *
    simp at hd
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hst'
    rcases hst' with (h | h) | h <;> simp_all
  have tbSmall : (0 : Nat).testBit 0 = false ∧ (0 : Nat).testBit 1 = false ∧
      (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧
      (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧
      (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
  simp only [q2m, q4e, q8q, q4f,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have body := checked.2
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true] at body
    rcases legal with ⟨_, _, hne, _⟩ | ⟨ab, hb, hop, hk⟩
    · exact False.elim (hne rfl)
    · have fields := q1z (mask := mask) (state := (fuel, 0, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qe8 ws.length op keep ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q3w (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qe8 ws.length op keep ≤ fuel - 1 + 1 := by
          simpa [qks, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length > fuel then 1 else if ws.length == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qe8, hop2, Bool.false_or] at hfit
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
      have atA := qg1 body (i := a) (Nat.zero_le _) (by simpa using ha)
      have atB := qg1 atA (i := b) (by omega) (by omega)
      have atOp := qg1 atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qg1 atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qfg (state := (fuel, 0, ws, history)) masked viable nd direct
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q4m, early, openChild', Bool.or_false] using atKeep
  | succ rem =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false] at body
    have atA := qg1 body (i := a) (Nat.zero_le _) (by simpa using ha)
    rcases Bool.and_eq_true_iff.mp atA with ⟨unary, binary⟩
    rcases legal with ⟨rfl, rfl, _, hk⟩ | ⟨ab, hb, hop, hk⟩
    · have fields := q1z (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := a) (op := 2) (keep := keep) (by omega) (by decide) (by omega)
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qe8 ws.length 2 keep + rem ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q3w (a := a) (by omega : a < 64) (by decide : 2 < 3) (by omega : keep < 4)
        have h : qe8 ws.length 2 keep + rem ≤ fuel - 1 + 1 := by
          simpa [qks, ke, oe] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0 else if ws.length + (rem + 1 - 1) == fuel then 1 else 2) := by
        simp only [qe8, beq_self_eq_true, Bool.true_or, ite_true, Nat.sub_zero] at hfit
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
      have atKeep := qg1 unary (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qfg (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q4m, early, openChild', Bool.or_false] using atKeep
    · have fields := q1z (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qe8 ws.length op keep + (rem + 1) ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q3w (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qe8 ws.length op keep + (rem + 1) ≤ fuel - 1 + 1 := by
          simpa [qks, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0
          else if ws.length + (rem + 1 - 1) == fuel then 1
          else if ws.length + (rem + 1 - 1) + 1 == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qe8, hop2, Bool.false_or] at hfit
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
      have atB := qg1 binary (i := b) (by omega) (by omega)
      have atOp := qg1 atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qg1 atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qfg (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q4m, early, openChild', Bool.or_false] using atKeep
theorem q86 {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qog mask token state = some child)
    (masked : ∀ w ∈ state.2.2.1, q1p7 mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.2.1, q1p7 mask w := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := q10s (op == 2 || keep.testBit 1) y (q10s (keep.testBit 0) x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qo8 z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qo8 z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega, ?_⟩
  have read (i : Nat) : qcb mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : q1p7 mask z := by
    apply qnx masked
    unfold z
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inl rfl⟩
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inr rfl⟩
    · exact Or.inl ⟨x, read _, rfl⟩
  intro w hw
  rcases q9z.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply qnz (keep.testBit 0) x ws w
    exact qnz (op == 2 || keep.testBit 1) y _ w other
def qjx (mask goal : Nat) (width : Nat)
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, q1jr mask goal select ∧
      ∀ w, q1p7 mask w → q1m4 m w = q1h5 select w
def q1ak (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) :
    Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray
def qc {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& q1d9 width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q1m4 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q1m4 move mask = mask ∧ q1m4 move goal = goal
def q4a {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& q1d9 width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q1m4 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q1m4 move mask = mask ∧ q1m4 move goal = goal)
theorem qq {width : Nat} {mask goal : Nat}
    {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : q4a mask goal entry = true) : qc mask goal entry := by
  rcases entry with ⟨move, select, inverse⟩
  unfold qc
  exact of_decide_eq_true ok
theorem q3z {width : Nat} {mask goal : Nat}
    {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (q4a mask goal) = true) :
    qjx mask goal width (q1ak cert) := by
  intro i m get
  simp only [q1ak, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move, select, inverse⟩
    obtain ⟨left, right, bm, gm, basis, mm, mg⟩ :=
      qq (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, q48 left right bm gm basis mm mg⟩
theorem qy7 {mask goal : Nat} {width count : Nat}
    {states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : q1p7 (q1d9 width) mask)
    (valid : qjx mask goal width moves)
    (masked : ∀ w ∈ state.2.2.1, q1p7 mask w)
    (ok : q1q0 count states moves links parent token state = true)
    {k : Nat} (live : LiveWord mask goal k state.2.1 state.2.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧ saved.2.1 = state.2.1 ∧
      LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  unfold q1q0 at ok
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
          have same : saved.2.2.1 = qeo m state.2.2.1 := beq_iff_eq.mp last
          rw [same, qmu (fun w hw => agree w (masked w hw))]
          exact q3v auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
theorem qix {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : q1p7 (q1d9 width) mask)
    (goalMask : q1p7 mask goal)
    (chartOK : ∀ c, chart = some c → q1hi mask goal c)
    (cutSound : ∀ s, qo4 mask goal s → cut s = false)
    (autos : qjx mask goal width moves)
    (verified : qr6 0 count (qeq mask goal chart cut count
      (qzf mask stock fuel remInit forest) moves links sample tags) = true) :
    ∀ cap i saved, i < count → qzf mask stock fuel remInit forest i = some saved →
      saved.1 = cap → ∀ k, k ≤ cap → ¬LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k kBound live
    rcases s with ⟨remaining, remNot, words, history⟩
    let s : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, remNot, words, history)
    let states := qzf mask stock fuel remInit forest
    change states i = some s at stateEq
    have checked := qg1 verified (Nat.zero_le i) (by simpa using iBound)
    change qeq mask goal chart cut count states moves links sample tags i = true at checked
    simp only [qeq, stateEq, q4m, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := q5w checked.1
    have ok := checked.2
    have viable : qo4 mask goal s := ⟨nd, k, sFuel ▸ kBound, live⟩
    have scanned := ok
    simp only [q2m, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases qg4 wide viable with ⟨hr0, hit⟩ | ⟨child, possible, cv⟩
    · change remNot = 0 at hr0
      have hmem : words.contains goal = true := List.contains_iff_mem.mpr hit
      change (remNot != 0 || !words.contains goal) = true at absent
      rw [hr0, hmem] at absent
      simp at absent
    obtain ⟨a, b, op, keep, ha, legal, eval⟩ := possible
    have r := qke ok ha legal eval goalMask cv nd (qg5 goalMask chartOK cv (cutSound _ cv))
    have ⟨less, cm⟩ := q86 eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, _, tail⟩ :=
      qy7 maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' fits tail
theorem qhw {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1p7 (q1d9 width) mask)
    (goalMask : q1p7 mask goal)
    (chartOK : ∀ c, chart = some c → q1hi mask goal c)
    (autos : qjx mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1p7 mask w) (stockNd : stock.Nodup)
    (known : q1pa bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qc7 mask goal chart (q3p goal bounds) witnesses
      (q1q0 count (qzf mask stock fuel remInit forest) moves links 0)
      stock fuel remInit = true)
    (nodeCheck : qr6 0 count (qeq mask goal chart (q3p goal bounds)
      count (qzf mask stock fuel remInit forest) moves links sample tags) = true)
    {k : Nat} {S : Finset Nat} (hk : k ≤ fuel) (sub : ∀ w ∈ S, w ∈ stock)
    (ess : ∀ entry ∈ witnesses, qj4 entry ∈ S)
    (live : LiveWord mask goal k remInit S) : False := by
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token, tokenBound, eq⟩ := qry stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := qxy stock fuel remInit token
  have eq' : state.2.2.1.toFinset = S := eq
  have v : qo4 mask goal state := ⟨(q40 stock token).nodup stockNd, k, hk, by rwa [eq']⟩
  have cutOpen (s : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (h : qo4 mask goal s) :
      q3p goal bounds s = false := by
    rw [q1a]
    exact qp known submasks h
  have openRoot := qg5 goalMask chartOK v (cutOpen _ v)
  have allowed : q69 witnesses state.2.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact ess entry mem
  have checked := qg1 rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!q69 witnesses state.2.2.1 || q19e mask goal chart (q3p goal bounds) state ||
    q1q0 count (qzf mask stock fuel remInit forest) moves links 0 token state) = true at checked
  simp only [allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := qix maskBounds goalMask chartOK cutOpen autos nodeCheck
  have still : LiveWord mask goal k remInit state.2.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.2.1, q1p7 mask w := by
    intro w hw
    exact stockMasked _ ((q40 stock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, _, plan⟩ := qy7 maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k hk plan
theorem qfh {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1p7 (q1d9 width) mask)
    (goalMask : q1p7 mask goal) (proper : qmo mask goal)
    (chartOK : ∀ c, chart = some c → q1hi mask goal c)
    (autos : qjx mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1p7 mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (q50 mask goal stock) = true)
    (known : q1pa bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qc7 mask goal chart (q3p goal bounds) witnesses
      (q1q0 count (qzf mask stock fuel 0 forest) moves links 0)
      stock fuel 0 = true)
    (nodeCheck : qr6 0 count (qeq mask goal chart (q3p goal bounds)
      count (qzf mask stock fuel 0 forest) moves links sample tags) = true) :
    q1pv 0 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q1j stockMasked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  exact qhw maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
    (by omega) sub (fun e he => q1 (List.all_eq_true.mp essential e he) sub live) live
theorem qmf {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1p7 (q1d9 width) mask)
    (goalMask : q1p7 mask goal) (proper : qmo mask goal)
    (chartOK : ∀ c, chart = some c → q1hi mask goal c)
    (autos : qjx mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1p7 mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (qkf mask goal stock) = true)
    (mono : q1pv 0 mask stock goal (fuel + 1))
    (known : q1pa bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qc7 mask goal chart (q3p goal bounds) witnesses
      (q1q0 count (qzf mask stock fuel 1 forest) moves links 0)
      stock fuel 1 = true)
    (nodeCheck : qr6 0 count (qeq mask goal chart (q3p goal bounds)
      count (qzf mask stock fuel 1 forest) moves links sample tags) = true) :
    q1pv 1 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q1j stockMasked build hit proper
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · have pf : ¬qlb mask goal := by
      unfold qlb; rw [goalMask]; exact fun h => h.elim proper.1 proper.2
    have sm : mask &&& mask = mask := by simp
    obtain ⟨n, hn, built⟩ := qdt live mask sm pf
    have starts : ∀ w ∈ q56 mask S, qcb mask stock w := by
      intro w hw
      simp only [q56, qdm, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [stockMasked _ (sub _ hx)]
        exact Or.inr (Or.inr (sub _ hx))
    obtain ⟨ys, len, built', out⟩ := q49 built starts
    rw [goalMask] at out
    have lo := mono ys built' out
    omega
  · exact qhw maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
      (by omega) sub (fun e he => qr (List.all_eq_true.mp essential e he) sub live) live
def q7c (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := q1q1 index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let code := q1q1 data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid + 1) hi
      else none) trials) offset (offset + size)
def q3r (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem qd {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, q1p7 mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
theorem qu {ws : List Nat}
    (h : (ws.dedup.length == ws.length) = true) : ws.Nodup :=
  List.nodup_iff_length_dedup_eq.mpr (beq_iff_eq.mp h)
theorem q4g {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => qlm oldMask old (rename w)) = true) :
    ∀ w ∈ new, qcb oldMask old (rename w) := by
  intro w hw
  exact q46.mp (List.all_eq_true.mp h w hw)
def qki {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def q1iq {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [qki bank g]
theorem qjz {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem qtw {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem q13v {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem qkq {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (qki bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [qki, PEqualNP.CircuitLowerBounds.GateOp.eval, qtw, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qjz bank i.val k
  · simp only [qki, PEqualNP.CircuitLowerBounds.GateOp.eval, q13v, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qjz bank i.val k
  · simp only [qki, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, qjz]
theorem qho {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl q1iq bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (q1iq bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [q1iq, List.map_append, List.map_cons, List.map_nil,
        qkq bank i g (hfan g List.mem_cons_self).1]
    rw [ih (q1iq bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
theorem q7 {mask w : Nat} {bank : List Nat}
    (av : qcb mask bank w) : qe9 mask bank w :=
  ⟨w, w, av, av, Or.inl (by simp)⟩
theorem q4i {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op = .and ∨ g.op = .or) (hlen : g.inputs.length ≤ 2) :
    qe9 (q1d9 rows) (bank.map BitVec.toNat) (qki bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  have zeroAv : qcb (q1d9 rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : qcb (q1d9 rows) (bank.map BitVec.toNat) (q1d9 rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact q7 (by simpa [qki, q1d9] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact q7 (by simpa [qki] using q4q bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, q4q bank a, q4q bank b,
            Or.inl (by simp [qki, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact q7 (by simpa [qki] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact q7 (by simpa [qki] using q4q bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, q4q bank a, q4q bank b,
            Or.inr (by simp [qki, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
theorem q74 {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate) (hop : g.op = .not) :
    qja (q1d9 rows) (bank.map BitVec.toNat) (qki bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  subst hop
  have zeroAv : qcb (q1d9 rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  cases ins with
  | nil => exact ⟨0, zeroAv, by simpa [qki] using q1ph (0 : BitVec rows)⟩
  | cons a _ => exact ⟨_, q4q bank a, by simpa [qki] using q1ph (bank.getD a 0)⟩
theorem qk6 {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate) (nb : Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2)
    (hnot : (gs.filter fun g => @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.not)
      (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb) :
    ∃ vs, vs.length = gs.length ∧ qiq (q1d9 rows) (bank.map BitVec.toNat) nb vs ∧
      ∀ v ∈ gs.foldl q1iq bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  letI : DecidableEq PEqualNP.CircuitLowerBounds.GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  induction gs generalizing bank nb with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := qki bank g
    have hg := hfan g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, g'.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g'.inputs.length ≤ 2 := fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')
    have hop := hg.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have eq : (q1iq bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [q1iq, v]
    have swapSup : ∀ u ∈ bank.map BitVec.toNat ++ [v.toNat],
        qcb (q1d9 rows) (v.toNat :: bank.map BitVec.toNat) u := by
      intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    rcases hop with hAnd | hOr | hNot
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hAnd] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (q1iq bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qiq (q1d9 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        qa2 swapSup build
      have gm := q4i bank g (Or.inl hAnd) hg.2
      refine ⟨v.toNat :: xs, by simp [len], ?_, ?_⟩
      · cases nb with
        | zero => exact ⟨gm, b'⟩
        | succ nb => exact Or.inl ⟨gm, b'⟩
      · intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hOr] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (q1iq bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qiq (q1d9 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        qa2 swapSup build
      have gm := q4i bank g (Or.inr hOr) hg.2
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
        obtain ⟨xs, len, build, sub⟩ := ih (q1iq bank g) nb hrest hnot'
        rw [eq] at build
        have b' : qiq (q1d9 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
          qa2 swapSup build
        have gn := q74 bank g hNot
        refine ⟨v.toNat :: xs, by simp [len], Or.inr ⟨gn, b'⟩, ?_⟩
        intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem qhs {nb m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : q1pv nb m1 b1 g1 min) : q1pv nb m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h
theorem qim {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl q1iq raw).getD C.output 0 = goal := by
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
  have hbits := qho raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← qjz]
theorem qam {n m nb : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : q1pv nb (q1d9 (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ nb ∧ C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hnot, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := qk6 raw C.gates nb hfan hnot
  let eb := C.gates.foldl q1iq raw
  have same : eb.getD C.output 0 = goal := qim raw goal A hRaw hGoal C hfan hrep
  have av : qcb (q1d9 (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega
theorem qe {nb mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : q1pv nb mask stock goal min) : q1pv nb mask raw goal min := by
  have hs : ∀ w ∈ raw, qcb mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  exact qfv bound hs
theorem qm3 {m g w : Nat} : qjx m g w #[] := fun _ _ h => by simp at h
theorem qzb {m t : Nat} (h : (!(t == 0) && !(t == m)) = true) : qmo m t := by
  have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨fun e => by simp [e] at h1, fun e => by simp [e] at h2⟩
theorem qlx {m : Nat} {bs : List (Nat × Nat × List Nat × Nat × Nat)}
    (h : bs.all (fun b => m &&& b.2.1 == b.2.1) = true) : ∀ b ∈ bs, m &&& b.2.1 = b.2.1 :=
  fun b hb => beq_iff_eq.mp (List.all_eq_true.mp h b hb)
theorem q1qf {r nb om nm src dst min : Nat} {bank roots : List Nat}
    (f : Fin r → Fin r) (o : q1pv nb om bank src min)
    (h : ((q1h5 f nm == om) && (q1h5 f dst == src) && roots.all (fun w => qlm om bank (q1h5 f w))) = true := by decide +kernel) :
    q1pv nb nm roots dst min := by
  have ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h0, h2⟩ := (Bool.and_eq_true _ _).mp h1
  exact q5 f o (beq_iff_eq.mp h0) (beq_iff_eq.mp h2) (q4g h3)
theorem q1mz {m t min : Nat} {st : List Nat} (w : List (Nat × Nat × Nat))
    (h : ((!(t == 0) && !(t == m)) && st.all (fun x => x &&& m == x) && w.all (q50 m t st)) = true := by decide +kernel)
    (hb : min ≤ (w.map qj4).toFinset.card - 1 := by decide +kernel) :
    q1pv 0 m st t min := by
  have ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h0, h2⟩ := (Bool.and_eq_true _ _).mp h1
  exact qa (witnesses := w) (qzb h0) (qd h2) h3 hb
theorem q1g4 {m t min cut cg prior : Nat} {st cs : List Nat} (w : List (Nat × Nat × Nat))
    (kn : q1pv 0 cut cs cg prior)
    (h : ((!(t == 0) && !(t == m)) && st.all (fun x => x &&& m == x) && w.all (q50 m t st) && (m &&& cut == cut) && (!((t &&& cut) == 0) && !((t &&& cut) == cut)) && st.all (fun x => qlm cut cs (x &&& cut)) && (t &&& cut == cg)) = true := by decide +kernel)
    (hb : min ≤ prior + (q1o5 cut (w.map qj4).toFinset).card := by decide +kernel) :
    q1pv 0 m st t min := by
  have ⟨h0, hcg⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h1, h6⟩ := (Bool.and_eq_true _ _).mp h0
  have ⟨h2, h5⟩ := (Bool.and_eq_true _ _).mp h1
  have ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h2
  have ⟨h7, h8⟩ := (Bool.and_eq_true _ _).mp h3
  have ⟨h9, h10⟩ := (Bool.and_eq_true _ _).mp h7
  have e : cg = t &&& cut := (beq_iff_eq.mp hcg).symm
  exact qo (witnesses := w) (cut := cut) (qzb h9) (qd h10) h8 (beq_iff_eq.mp h4) (qzb h5) (q4g (old := cs) h6) (e ▸ kn) hb
theorem q1pf {m g width fuel count : Nat} {st : List Nat}
    {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : Nat → Nat × Nat} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : Nat → Nat → Option (Nat × Nat)} {sample : Nat × Nat}
    {tags : Nat → List (Nat × Nat)}
    {bs : List (Nat × Nat × List Nat × Nat × Nat)} {w : List (Nat × Nat × Nat)}
    (autos : qjx m g width moves) (kn : q1pa bs)
    (rc : qc7 m g chart (q3p g bs) w (q1q0 count (qzf m st fuel 0 forest) moves links 0) st fuel 0 = true)
    (nc : qr6 0 count (qeq m g chart (q3p g bs) count (qzf m st fuel 0 forest) moves links sample tags) = true)
    (h : ((m &&& q1d9 width == m) && (g &&& m == g) && (!(g == 0) && !(g == m)) && qky m g chart && st.all (fun x => x &&& m == x) && (st.dedup.length == st.length) && w.all (q50 m g st) && bs.all (fun b => m &&& b.2.1 == b.2.1)) = true := by decide +kernel) :
    q1pv 0 m st g (fuel + 1) := by
  have ⟨h1, h8⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h2, h7⟩ := (Bool.and_eq_true _ _).mp h1
  have ⟨h3, h6⟩ := (Bool.and_eq_true _ _).mp h2
  have ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h3
  have ⟨h9, h10⟩ := (Bool.and_eq_true _ _).mp h4
  have ⟨h11, h12⟩ := (Bool.and_eq_true _ _).mp h9
  have ⟨h13, h14⟩ := (Bool.and_eq_true _ _).mp h11
  exact qfh (beq_iff_eq.mp h13) (beq_iff_eq.mp h14) (qzb h12) (qdp h10) autos (qd h5) (qu h6) h7 kn (qlx h8) rc nc
theorem q1p6 {m g width fuel count prior : Nat} {st : List Nat}
    {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : Nat → Nat × Nat} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : Nat → Nat → Option (Nat × Nat)} {sample : Nat × Nat}
    {tags : Nat → List (Nat × Nat)}
    {bs : List (Nat × Nat × List Nat × Nat × Nat)} {w : List (Nat × Nat × Nat)}
    (autos : qjx m g width moves) (mo : q1pv 0 m st g prior) (kn : q1pa bs)
    (rc : qc7 m g chart (q3p g bs) w (q1q0 count (qzf m st fuel 1 forest) moves links 0) st fuel 1 = true)
    (nc : qr6 0 count (qeq m g chart (q3p g bs) count (qzf m st fuel 1 forest) moves links sample tags) = true)
    (h : ((m &&& q1d9 width == m) && (g &&& m == g) && (!(g == 0) && !(g == m)) && qky m g chart && st.all (fun x => x &&& m == x) && (st.dedup.length == st.length) && w.all (qkf m g st) && bs.all (fun b => m &&& b.2.1 == b.2.1) && decide (fuel + 1 ≤ prior)) = true := by decide +kernel) :
    q1pv 1 m st g (fuel + 1) := by
  have ⟨h0, h15⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h1, h8⟩ := (Bool.and_eq_true _ _).mp h0
  have ⟨h2, h7⟩ := (Bool.and_eq_true _ _).mp h1
  have ⟨h3, h6⟩ := (Bool.and_eq_true _ _).mp h2
  have ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h3
  have ⟨h9, h10⟩ := (Bool.and_eq_true _ _).mp h4
  have ⟨h11, h12⟩ := (Bool.and_eq_true _ _).mp h9
  have ⟨h13, h14⟩ := (Bool.and_eq_true _ _).mp h11
  exact qmf (beq_iff_eq.mp h13) (beq_iff_eq.mp h14) (qzb h12) (qdp h10) autos (qd h5) (qu h6) h7 (q4d (of_decide_eq_true h15) mo) kn (qlx h8) rc nc
def q1qi := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
def q1ql := 0x1d2b2cad2
def q1pm := 0x659
abbrev q1pu := q1ql &&& q1pm
abbrev qg2 := q3r q1pm q1qi [0,6,9,10,1]
def qij := q47 qg2 [788480,2058,1051648,265226,528906]
theorem q1nq : q1pv 0 q1pm qg2 q1pu 4 := q1mz qij
def q1qe := 0x6db
abbrev q1pq := q1ql &&& q1qe
abbrev qde := q3r q1qe q1qi [0,6,7,9,10,1]
def qiy := q47 qde [524800,1050624,2058,1313792,265226,791050]
theorem q1iv : q1pv 0 q1qe qde q1pq 5 := q1mz qiy
def q1py := 0x1e01e
abbrev q1q5 := q1ql &&& q1py
abbrev qfd := q3r q1py q1qi [0,7,8,9,10,2]
def qj7 := q47 qfd [262658,525,1050626,1317890,531469,794125]
theorem q1jd : q1pv 0 q1py qfd q1q5 5 := q1mz qj7
def q1q2 := 0x71c7
abbrev q1pp := q1ql &&& q1q2
abbrev qh5 := q3r q1q2 q1qi [0,1,6,7,8,2]
def q1ps : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1nx : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,14,6,6,6,6,6,6,6,6,0,2,8,12,13,0,0,0,0,0,0,0],rfl⟩
def q13g := (0x0,0)
def qhq := q47 qh5 [786944,525,265216,527368,1317890,1055756]
def q1nm := q7c 0x0 0x0 2 1 1 1 1 1
def q1pl : Nat → Nat × Nat := fun _ => (0,0)
def q1p9 := qf2 q1q2 0 (qj0 qh5 0x0 0x0 0) 5 q1pl
def q1au := qzf q1q2 qh5 5 0 q1pl
def q1p1 := qeq q1q2 q1pp q1nx (q3p q1pp q1ps) 0 q1au #[] q1nm q13g q1p9
def q17a (t : Nat) : Bool := let s := qxy qh5 5 0 t; !q69 qhq s.2.2.1 || q19e q1q2 q1pp q1nx (q3p q1pp q1ps) s || q1q0 0 q1au #[] q1nm 0 t s
set_option maxHeartbeats 0 in
theorem qe7 : qr6 0 64 q17a = true := by decide +kernel
theorem q1ky : qc7 q1q2 q1pp q1nx (q3p q1pp q1ps) qhq (q1q0 0 q1au #[] q1nm 0) qh5 5 0 = true := qe7
theorem q13y : qr6 0 0 q1p1 = true := rfl
theorem q1m2 : q1pa q1ps := show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q1l0 : q1pv 0 q1q2 qh5 q1pp 6 := q1pf (qm3 (m:=q1q2) (g:=q1pp) (w:=36)) q1m2 q1ky q13y
def q1q6 := 0xd34d
abbrev q1pg := q1ql &&& q1q6
abbrev qgg := q3r q1q6 q1qi [0,1,6,8,9,2]
def q1q8 : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1np : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,9,14,15,6,6,6,6,6,6,6,6,0,2,8,3,12,0,0,0,0,0,0,0],rfl⟩
def q11h := (0x0,0)
def qj5 := q47 qgg [265216,527368,1053192,1317890,793612]
def q1n0 := q7c 0x0 0x0 2 1 1 1 1 1
def q1pr : Nat → Nat × Nat := fun _ => (0,0)
def q1qa := qf2 q1q6 0 (qj0 qgg 0x0 0x0 0) 4 q1pr
def q1ag := qzf q1q6 qgg 4 0 q1pr
def q1mj := qeq q1q6 q1pg q1np (q3p q1pg q1q8) 0 q1ag #[] q1n0 q11h q1qa
def q11v (t : Nat) : Bool := let s := qxy qgg 4 0 t; !q69 qj5 s.2.2.1 || q19e q1q6 q1pg q1np (q3p q1pg q1q8) s || q1q0 0 q1ag #[] q1n0 0 t s
set_option maxHeartbeats 0 in
theorem qdj : qr6 0 64 q11v = true := by decide +kernel
theorem q1gs : qc7 q1q6 q1pg q1np (q3p q1pg q1q8) qj5 (q1q0 0 q1ag #[] q1n0 0) qgg 4 0 = true := qdj
theorem qzx : qr6 0 0 q1mj = true := rfl
theorem q1kq : q1pa q1q8 := show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q1jf : q1pv 0 q1q6 qgg q1pg 5 := q1pf (qm3 (m:=q1q6) (g:=q1pg) (w:=36)) q1kq q1gs qzx
def q1q4 := 0xe38e
abbrev q1pz := q1ql &&& q1q4
abbrev qft := q3r q1q4 q1qi [0,1,7,8,9,2]
def q1pb : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1ol : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1,7,9,14,15,1,1,1,1,1,1,1,2,8,3,13,2,2,2,2,2,2,2,2],rfl⟩
def q1d6 := (0x1a0f0183c1a0e0403810090182404090681c1007068040601,11)
def qhp := q47 qft [524802,525,265741,1053192,1317890,793613]
def q1h1 := q7c 0xec03100a4601 0x318e202820388cd099a2e40b65060d0414003f 7 3 11 3 1 3
def q1pw := qk7 3 14 0xc8059a406859a205041f8
def q1q7 := qf2 q1q4 11 (qj0 qft 0x3c067030003c3e003 0x2852211a942862231 11) 6 q1pw
def q12i := qzf q1q4 qft 6 0 q1pw
def qnt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d24501c134c2ca2433c6144202380 6 i.val)
def q5s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d24501c134c2ca2433c6144202380 6 i.val)
def qje : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffff3e75, 0), (0x8, 5), (0x80, 8), (0x2, 13)], [(0x100, 5), (0x8000, 8), (0x4000, 13)])],qnt,q5s)]
def q1h2 := q1ak qje
set_option maxHeartbeats 0 in
theorem q1kn : qjx q1q4 q1pz 36 q1h2 := q3z (by decide +kernel)
def q1gp := qeq q1q4 q1pz q1ol (q3p q1pz q1pb) 6 q12i q1h2 q1h1 q1d6 q1q7
def q1bb (t : Nat) : Bool := let s := qxy qft 6 0 t; !q69 qhp s.2.2.1 || q19e q1q4 q1pz q1ol (q3p q1pz q1pb) s || q1q0 6 q12i q1h2 q1h1 0 t s
set_option maxHeartbeats 0 in
theorem qge : qr6 0 64 q1bb = true := by decide +kernel
theorem q1k3 : qc7 q1q4 q1pz q1ol (q3p q1pz q1pb) qhp (q1q0 6 q12i q1h2 q1h1 0) qft 6 0 = true := qge
set_option maxHeartbeats 0 in
theorem q1bo : qr6 0 6 q1gp = true := by decide +kernel
theorem q17p : qr6 0 6 q1gp = true := q1bo
theorem q1fr : q1pa q1pb := show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q1ii : q1pv 0 q1q4 qft q1pz 7 := q1pf q1kn q1fr q1k3 q17p
def q1qd := 0x1a69a
abbrev q1pt := q1ql &&& q1qd
abbrev qdy := q3r q1qd q1qi [0,1,7,9,10,2]
def q1q9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d244e24f0cc2c81cd046142290100 6 i.val)
theorem q1nh : q1pv 0 q1qd qdy q1pt 7 := q1qf q1q9 q1ii
def q1pj := 0x2aaaa
abbrev q1pe := q1ql &&& q1pj
abbrev qee := q3r q1pj q1qi [0,1,7,9,11,2]
def qin := q47 qee [524803,525,265741,1318403,794125,1057293]
theorem q1i6 : q1pv 0 q1pj qee q1pe 5 := q1mz qin
def q1p5 := 0x31c71
abbrev q1pk := q1ql &&& q1p5
abbrev qfc := q3r q1p5 q1qi [0,1,6,10,11,2]
def q1pd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d23ce3442902481c52d10c204018c 6 i.val)
theorem q1j6 : q1pv 0 q1p5 qfc q1pk 6 := q1qf q1pd q1l0
def q1q3 := 0x32cb2
abbrev q1qb := q1ql &&& q1q3
abbrev qdl := q3r q1q3 q1qi [0,1,7,10,11,2]
def q1po (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d23ce2d114c2481cd0460c2290100 6 i.val)
theorem q1fw : q1pv 0 q1q3 qdl q1qb 7 := q1qf q1po q1ii
def q1p2 := 0x68069a
abbrev q1os := q1ql &&& q1p2
abbrev qcx := q3r q1p2 q1qi [0,1,7,9,10,3]
def q1jm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d449140f38d2550cc2c81d3046142296100 6 i.val)
theorem qzy : q1pv 0 q1p2 qcx q1os 7 := q1qf q1jm q1ii
def q1lu := 0x34000d340
abbrev q1mh := q1ql &&& q1lu
abbrev q97 := q3r q1lu q1qi [1,2,6,8,9,5]
def q1fx : List (Nat × Nat × List Nat × Nat × Nat) := []
def q16k : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,14,9,15,30,32,6,6,6,6,6,6,12,8,33,12,12,12,12,12,12,12,12,12],rfl⟩
def qsk := (0x10880102010878181e1083c180f06038100e108241009060181006,12)
def qfr := q47 q97 [527368,3084,1053192,269320,793612,1326092]
def q1ew := q7c 0xcc8e1 0x362869342010dc40931c1028003f 5 2 12 2 2 2
def q1og := qk7 3 14 0xc50c08205041f8
def q1jw := qf2 q1lu 12 (qj0 q97 0xf000ccc303030f000f 0xa88a88415162162415 12) 6 q1og
def qqx := qzf q1lu q97 6 0 q1og
def qid (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e230e7cf75c6da6585d65544d24507a03612ca1881c91440c2040 6 i.val)
def q4n (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e230e7cf75c6da6585d65544d24507a03612ca1881c91440c2040 6 i.val)
def qic (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e285e7e075c6da6585d65544d24502463482ca3cc1ce1440c2040 6 i.val)
def q4c (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e285e7e075c6da6585d65544d24502463482ca3cc1ce1440c2040 6 i.val)
def qj6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e230f7ce75c6da6585d65544d24501893482ca7a11e01440c2040 6 i.val)
def q3u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e22067c975c6da6585d65544d245081e3612ca38c1cf1440c2040 6 i.val)
def qif : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xcbfff2dbf, 0), (0x40, 3), (0x8000, 15), (0x4000, 18), (0x1000, 21)], [(0x200, 3), (0x40000000, 15), (0x100000000, 18), (0x200000000, 21)])],qid,q4n),([([(0xebfff2cbf, 0), (0x40000000, 2), (0x100, 4), (0x200, 6), (0x40, 8)], [(0x100000000, 2), (0x1000, 4), (0x8000, 6), (0x4000, 8)])],qic,q4c),([([(0xcbfff2cbf, 0), (0x100, 4), (0x200, 5), (0x40, 9), (0x4000, 16), (0x8000, 17), (0x1000, 21)], [(0x40000000, 21), (0x200000000, 25), (0x100000000, 26)])],qj6,q3u)]
def q19b := q1ak qif
set_option maxHeartbeats 0 in
theorem q14h : qjx q1lu q1mh 36 q19b := q3z (by decide +kernel)
def q1fi := qeq q1lu q1mh q16k (q3p q1mh q1fx) 4 qqx q19b q1ew qsk q1jw
def qtb (t : Nat) : Bool := let s := qxy q97 6 0 t; !q69 qfr s.2.2.1 || q19e q1lu q1mh q16k (q3p q1mh q1fx) s || q1q0 4 qqx q19b q1ew 0 t s
set_option maxHeartbeats 0 in
theorem qbx : qr6 0 64 qtb = true := by decide +kernel
theorem q178 : qc7 q1lu q1mh q16k (q3p q1mh q1fx) qfr (q1q0 4 qqx q19b q1ew 0) q97 6 0 = true := qbx
set_option maxHeartbeats 0 in
theorem qwc : qr6 0 4 q1fi = true := by decide +kernel
theorem quf : qr6 0 4 q1fi = true := qwc
theorem q1b6 : q1pa q1fx := show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q13r : q1pv 0 q1lu q97 q1mh 7 := q1pf q14h q1b6 q178 quf
def q1o9 := 0xa28a28a
abbrev q1kg := q1ql &&& q1o9
abbrev q9j := q3r q1o9 q1qi [0,1,2,3,7,9,4]
def qeg := q47 q9j [1049091,525,265741,531971,1318413,797187,1585677]
theorem q19f : q1pv 0 q1o9 q9j q1kg 6 := q1mz qeg
def q1n3 := 0xf3cf
abbrev q1j4 := q1ql &&& q1n3
abbrev qbr := q3r q1n3 q1qi [0,1,6,7,8,9,2]
def qdw := q47 qbr [786944,525,265216,527368,1315336,1580034,1055756]
theorem q17u : q1pv 0 q1n3 qbr q1j4 8 := q1g4 qdw q1ii
def q1nz := 0x175d7
abbrev q1li := q1ql &&& q1nz
abbrev qa4 := q3r q1nz q1qi [0,1,6,7,8,10,2]
def qep := q47 qa4 [786944,525,1312768,265216,527368,1580034,1055756]
theorem q180 : q1pv 0 q1nz qa4 q1li 7 := q1g4 qep q1l0
def q1gl := 0x1e79e
abbrev q1kc := q1ql &&& q1gl
abbrev qap := q3r q1gl q1qi [0,1,7,8,9,10,2]
def qh7 := q47 qap [524802,525,1312770,265741,1053192,1580034,793613]
theorem q12x : q1pv 0 q1gl qap q1kc 8 := q1g4 qh7 q1ii
def q1gr := 0x3aeba
abbrev q1hz := q1ql &&& q1gr
abbrev qbh := q3r q1gr q1qi [0,1,7,9,10,11,2]
def qdu := q47 qbh [524803,525,1050627,265741,791050,1316362,1580547]
theorem q18v : q1pv 0 q1gr qbh q1hz 8 := q1g4 qdu q1fw
def q1i0 := 0x1c71c7
abbrev q1m9 := q1ql &&& q1i0
abbrev qb4 := q3r q1i0 q1qi [0,1,2,6,7,8,3]
def qgw := q47 qb4 [1049088,525,265216,789512,531458,1317900,1583106]
theorem q138 : q1pv 0 q1i0 qb4 q1m9 7 := q1g4 qgw q1l0
def q1ie := 0x34d34d
abbrev q1kr := q1ql &&& q1ie
abbrev qd0 := q3r q1ie q1qi [0,1,2,6,8,9,3]
def qer := q47 qd0 [265216,789512,1315336,531458,1055756,1583106]
theorem q13n : q1pv 0 q1ie qd0 q1kr 6 := q1g4 qer q1jf
def q1lc := 0x69a69a
abbrev q1fs := q1ql &&& q1lc
abbrev qaq := q3r q1lc q1qi [0,1,2,7,9,10,3]
def qdf := q47 qaq [786947,525,1312771,265741,1053194,531971,1583619]
theorem q12s : q1pv 0 q1lc qaq q1fs 8 := q1g4 qdf qzy
def q1lp := 0x1c00071c7
abbrev q1ln := q1ql &&& q1lp
abbrev qau := q3r q1lp q1qi [0,1,2,6,7,8,5]
def qdo := q47 qau [1049088,525,265216,789512,531458,1317900,1588224]
theorem q1eg : q1pv 0 q1lp qau q1ln 7 := q1g4 qdo q1l0
def q1ip := 0x34000d34d
abbrev q1mx := q1ql &&& q1ip
abbrev qa5 := q3r q1ip q1qi [0,1,2,6,8,9,5]
def qed := q47 qa5 [265216,789512,1315336,531458,1055756,1588224]
theorem q1dy : q1pv 0 q1ip qa5 q1mx 7 := q1g4 qed q13r
def q1gy := 0x4d30134c0
abbrev q1n2 := q1ql &&& q1gy
abbrev qch := q3r q1gy q1qi [1,2,4,6,7,10,5]
def q1k7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e181d6da5d65544d244f7de3a22c91c620a1446580dc08134c010 6 i.val)
theorem q134 : q1pv 0 q1gy qch q1n2 6 := q1qf q1k7 q13n
def q1j1 := 0x555015540
abbrev q1hq := q1ql &&& q1j1
abbrev qbj := q3r q1j1 q1qi [1,2,4,6,8,10,5]
def q1mq (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e17dd6d95d65544d244f34b24715011c88a0cc09878604e01a808 6 i.val)
theorem q1c7 : q1pv 0 q1j1 qbj q1hq 7 := q1qf q1mq q180
def q1i1 := 0x580596016
abbrev q1kd := q1ql &&& q1i1
abbrev qc0 := q3r q1i1 q1qi [0,2,3,7,8,10,5]
def q1ll (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e179d71b69961755245650f4cc2d038a3492228077c6144083040 6 i.val)
theorem qzc : q1pv 0 q1i1 qc0 q1kd 8 := q1qf q1ll q12s
def q1j3 := 0x5c0017017
abbrev q1jg := q1ql &&& q1j3
abbrev qbd := q3r q1j3 q1qi [0,2,6,7,8,10,5]
def q1l5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e175c6da6585d65544d244f2ca2480440801c67e281e14335038c 6 i.val)
theorem q1av : q1pv 0 q1j3 qbd q1jg 8 := q1qf q1l5 q17u
def q1gf := 0x5d70005c0
abbrev q1lw := q1ql &&& q1gf
abbrev qax := q3r q1gf q1qi [1,4,6,7,8,10,5]
def q1j2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e17597c76d759551349140f38d30b25c88a1440d878608101a808 6 i.val)
theorem q128 : q1pv 0 q1gf qax q1lw 7 := q1qf q1j2 q1eg
def q1ko := 0xac0ac002b
abbrev q1gj := q1ql &&& q1ko
abbrev qbz := q3r q1ko q1qi [0,3,6,7,9,11,5]
def q1no (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8a075c6da6585944503ce3578c530b2958432481d37c1184092780 6 i.val)
theorem q152 : q1pv 0 q1ko qbz q1gj 7 := q1qf q1no q138
def q1l6 := 0x3df7d
abbrev q1ne := q1ql &&& q1l6
abbrev qae := q3r q1l6 q1qi [0,1,6,8,9,10,11,2]
def qf1 := q47 qae [1312768,2058,265216,527368,1053192,1578504,1842178,793612]
theorem q1d8 : q1pv 0 q1l6 qae q1ne 8 := q1g4 qf1 q1j6
def q1ia := 0x38e00e38e
abbrev q1iz := q1ql &&& q1ia
abbrev qc3 := q3r q1ia q1qi [0,1,2,4,7,8,9,5]
def qf8 := q47 qc3 [1049090,525,265741,1577480,531458,1317901,799245,1850893]
theorem q15p : q1pv 0 q1ia qc3 q1iz 9 := q1g4 qf8 q1ii
def q1o3 := 0x4d30134d3
abbrev q1fy := q1ql &&& q1o3
abbrev qa8 := q3r q1o3 q1qi [0,1,2,4,6,7,10,5]
def qgd := q47 qa8 [1311232,525,1574912,265216,1051658,799245,1850368]
theorem q16d : q1pv 0 q1o3 qa8 q1fy 7 := q1g4 qgd q134
def q1kt := 0x555015555
abbrev q1ms := q1ql &&& q1kt
abbrev q9u := q3r q1kt q1qi [0,1,2,4,6,8,10,5]
def qdx := q47 q9u [1574912,2058,265216,1051656,531458,1317900,800778,1850368]
theorem q1bk : q1pv 0 q1kt q9u q1ms 8 := q1g4 qdx q1c7
def q1gz := 0x580596596
abbrev q1is := q1ql &&& q1gz
abbrev q9g := q3r q1gz q1qi [0,1,2,3,7,8,10,5]
def qgi := q47 q9g [1049090,525,1574914,265741,531458,1317901,796674,1850893]
theorem q100 : q1pv 0 q1gz q9g q1is 9 := q1g4 qgi qzc
def q1oy := 0x5d75d7
abbrev q1mp := q1ql &&& q1oy
abbrev qaw := q3r q1oy q1qi [0,1,2,6,7,8,10,3]
def qgc := q47 qaw [1049088,525,1574912,265216,789512,531458,1317900,1845250]
theorem q1dt : q1pv 0 q1oy qaw q1mp 8 := q1g4 qgc q1l0
def q1nw := 0x3a03aeba
abbrev q1oi := q1ql &&& q1nw
abbrev qb1 := q3r q1nw q1qi [0,1,2,7,9,10,11,4]
def qdd := q47 qb1 [786947,525,1312771,265741,1053194,1578506,531971,1847821]
theorem q1bh : q1pv 0 q1nw qb1 q1oi 9 := q1g4 qdd q1nh
def q1of := 0x5d70005d7
abbrev q1lh := q1ql &&& q1of
abbrev qc6 := q3r q1of q1qi [0,1,4,6,7,8,10,5]
def qdc := q47 qc6 [1049088,1574912,2058,265216,789512,538634,1850368,1327138]
theorem q1cu : q1pv 0 q1of qc6 q1lh 8 := q1g4 qdc q128
def q1ov := 0x74001d75d
abbrev q1p3 := q1ql &&& q1ov
abbrev qci := q3r q1ov q1qi [0,1,2,6,8,9,10,5]
def qgo := q47 qci [1574912,2058,265216,789512,1315336,531458,1055756,1850368]
theorem q12c : q1pv 0 q1ov qci q1p3 9 := q1g4 qgo q13r
def q1gx := 0xac0aeb02b
abbrev q1ly := q1ql &&& q1gx
abbrev qcy := q3r q1gx q1qi [0,2,3,6,7,9,11,5]
def qhc := q47 qcy [1049088,525,269827,1318412,1581580,535043,1850368,801825]
theorem q12l : q1pv 0 q1gx qcy q1ly 8 := q1g4 qhc q152
def q1mv := 0xb40b6db40
abbrev q1lb := q1ql &&& q1mv
abbrev qby := q3r q1mv q1qi [1,2,3,6,8,9,11,5]
def qfo := q47 qby [789512,3084,1315336,1578504,269320,1055756,534536,1850380]
theorem q10e : q1pv 0 q1mv qby q1lb 9 := q1g4 qfo q13r
def q1h3 := 0x7df7df
abbrev q1ha := q1ql &&& q1h3
abbrev q92 := q3r q1h3 q1qi [0,1,2,6,7,8,9,10,3]
def qgf := q47 q92 [1049088,525,1837056,265216,789512,1577480,531458,1317900,2107394]
theorem q17y : q1pv 0 q1h3 q92 q1ha 10 := q1g4 qgf q1ii
def q1k6 := 0x3cf00f3cf
abbrev q1k1 := q1ql &&& q1k6
abbrev qce := q3r q1k6 q1qi [0,1,2,4,6,7,8,9,5]
def qe4 := q47 qce [1311232,525,265216,1051656,1839624,531458,1580044,799245,2112512]
theorem q135 : q1pv 0 q1k6 qce q1k1 10 := q1g4 qe4 q1ii
def q1jn := 0x75d01d75d
abbrev q1go := q1ql &&& q1jn
abbrev q9q := q3r q1jn q1qi [0,1,2,4,6,8,9,10,5]
def qfk := q47 q9q [1837056,2058,265216,1051656,1577480,531458,1317900,800778,2112512]
theorem q13b : q1pv 0 q1jn q9q q1go 10 := q1g4 qfk q13r
def q1jb := 0x78079e79e
abbrev q1h7 := q1ql &&& q1jb
abbrev qcc := q3r q1jb q1qi [0,1,2,3,7,8,9,10,5]
def qeb := q47 qcc [1049090,525,1837058,265741,1577480,531458,1317901,796674,2113037]
theorem q18p : q1pv 0 q1jb qcc q1h7 10 := q1g4 qeb q1ii
def q1mn := 0xb40b6db6d
abbrev q1kp := q1ql &&& q1mn
abbrev q9b := q3r q1mn q1qi [0,1,2,3,6,8,9,11,5]
def qgp := q47 q9b [265216,1051656,1577480,1840648,531458,1317900,796674,2112512]
theorem q169 : q1pv 0 q1mn q9b q1kp 9 := q1g4 qgp q13r
def q1ls := 0xb6d02db6d
abbrev q1it := q1ql &&& q1ls
abbrev qc5 := q3r q1ls q1qi [0,1,2,4,6,8,9,11,5]
def qdi := q47 qc5 [265216,1051656,1577480,1840648,531458,1317900,2112512]
theorem qzw : q1pv 0 q1ls qc5 q1it 8 := q1g4 qdi q13r
def q1hu := 0xffffff
abbrev q1iy := q1ql &&& q1hu
abbrev qbs := q3r q1hu q1qi [0,1,2,6,7,8,9,10,11,3]
def qe2 := q47 qbs [1049088,525,1837056,265216,789512,1577480,2102792,531458,1317900,2369538]
theorem q1ee : q1pv 0 q1hu qbs q1iy 11 := q1g4 qe2 q1ii
def q1g1 := 0xfc003ffff
abbrev q1ml := q1ql &&& q1g1
abbrev qck := q3r q1g1 q1qi [0,1,2,6,7,8,9,10,11,5]
def qh8 := q47 qck [1049088,525,1837056,265216,789512,1577480,2102792,531458,1317900,2374656]
theorem q1ev : q1pv 0 q1g1 qck q1ml 11 := q1g4 qh8 q1ii
def q1l4 := 0xfff03f03f
abbrev q1hs := q1ql &&& q1l4
abbrev q9l := q3r q1l4 q1qi [0,2,4,6,7,8,9,10,11,5]
def qgu := q47 q9l [1049088,525,1837056,269314,1317900,1580556,2105868,537101,2374656,801825]
theorem q17q : q1pv 0 q1l4 q9l q1hs 11 := q1g4 qgu q1av
def q1ob := 0x7c07df7df
abbrev q1k9 := q1ql &&& q1ob
abbrev qcj := q3r q1ob q1qi [0,1,2,3,6,7,8,9,10,5]
def qe1 := q47 qcj [1311232,525,2099200,265216,1051656,1839624,531458,1580044,796674,2374656]
theorem q10w : q1pv 0 q1ob qcj q1k9 11 := q1g4 qe1 q1ii
def q1hl := 0x7df01f7df
abbrev q1le := q1ql &&& q1hl
abbrev qcl := q3r q1hl q1qi [0,1,2,4,6,7,8,9,10,5]
def qh2 := q47 qcl [1311232,525,2099200,265216,1051656,1839624,531458,1580044,799245,2374656]
theorem q1cq : q1pv 0 q1hl qcl q1le 11 := q1g4 qh2 q1ii
def q1nk := 0xbef02fbef
abbrev q1ix := q1ql &&& q1nk
abbrev qcm := q3r q1nk q1qi [0,1,2,4,6,7,8,9,11,5]
def qf4 := q47 qcm [1311232,525,265216,1051656,1839624,2102792,531458,1580044,799245,2374656]
theorem q16q : q1pv 0 q1nk qcm q1ix 11 := q1g4 qf4 q1ii
def q1mc := 0xf40f7df7d
abbrev q1md := q1ql &&& q1mc
abbrev q9c := q3r q1mc q1qi [0,1,2,3,6,8,9,10,11,5]
def qew := q47 q9c [1837056,2058,265216,1051656,1577480,2102792,531458,1317900,796674,2374656]
theorem q1cx : q1pv 0 q1mc q9c q1md 11 := q1g4 qew q13r
def q1or := 0xfc0ffffff
abbrev q1h8 := q1ql &&& q1or
abbrev qar := q3r q1or q1qi [0,1,2,3,6,7,8,9,10,11,5]
def qfj := q47 qar [1311232,525,2099200,265216,1051656,1839624,2364936,531458,1580044,796674,2636800]
theorem q13u : q1pv 0 q1or qar q1h8 12 := q1g4 qfj q1ii
def q1h6 := 0xfff03ffff
abbrev q1l1 := q1ql &&& q1h6
abbrev qcs := q3r q1h6 q1qi [0,1,2,4,6,7,8,9,10,11,5]
def qez := q47 qcs [1311232,525,2099200,265216,1051656,1839624,2364936,531458,1580044,799245,2636800]
theorem q14f : q1pv 0 q1h6 qcs q1l1 12 := q1g4 qez q1ii
def q1m8 := 0xfffffffff
abbrev q1hc := q1ql &&& q1m8
abbrev qaa := q3r q1m8 q1qi [0,1,2,3,4,6,7,8,9,10,11,5]
def qdq := q47 qaa [1573376,525,2361344,265216,1313800,2101768,2627080,531458,1842188,796674,1061389,2898944]
theorem q19m : q1pv 0 q1m8 qaa q1hc 13 := q1g4 qdq q1ii
def q1gq := 0x659
abbrev q1i5 := q1ql &&& q1gq
abbrev qaj := q3r q1gq q1qi [0,6,9,10,1]
def q1mm := (1,q1gq,qaj,4,q1i5)
def q1jv : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1ct : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[4,6,9,4,4,4,4,4,4,4,4,4,0,3,10,0,0,0,0,0,0,0,0,0],rfl⟩
def qpo := (0x50240609050100604,4)
def qf9 := q47 qaj []
def q162 := q7c 0x2 0x1c09 4 2 5 1 1 2
def q1i8 := qk7 2 7 0x3024
def q1o8 := qf2 q1gq 4 (qj0 qaj 0xc3c03 0xaa505 4) 3 q1i8
def qrp := qzf q1gq qaj 3 1 q1i8
def q11a := qeq q1gq q1i5 q1ct (q3p q1i5 q1jv) 2 qrp #[] q162 qpo q1o8
def qs4 (t : Nat) : Bool := let s := qxy qaj 3 1 t; !q69 qf9 s.2.2.1 || q19e q1gq q1i5 q1ct (q3p q1i5 q1jv) s || q1q0 2 qrp #[] q162 0 t s
set_option maxHeartbeats 0 in
theorem qd2 : qr6 0 32 qs4 = true := by decide +kernel
theorem q17i : qc7 q1gq q1i5 q1ct (q3p q1i5 q1jv) qf9 (q1q0 2 qrp #[] q162 0) qaj 3 1 = true := qd2
set_option maxHeartbeats 0 in
theorem qw9 : qr6 0 2 q11a = true := by decide +kernel
theorem qsb : qr6 0 2 q11a = true := qw9
theorem q13o : q1pa q1jv := show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q14p : q1pv 1 q1gq qaj q1i5 4 := q1p6 (qm3 (m:=q1gq) (g:=q1i5) (w:=36)) q1nq q13o q17i qsb
def q1kh := 0xe38
abbrev q1jo := q1ql &&& q1kh
abbrev qd7 := q3r q1kh q1qi [0,9,10,11,1]
def q1ga := (1,q1kh,qd7,4,q1jo)
def q1n6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d24503ce34c20a2c7189084141003 6 i.val)
theorem qz6 : q1pv 1 q1kh qd7 q1jo 4 := q1qf q1n6 q14p
def q1l8 := 0x71c0
abbrev q1lo := q1ql &&& q1l8
abbrev qat := q3r q1l8 q1qi [1,6,7,8,2]
def q1ke := (1,q1l8,qat,4,q1lo)
def q1o0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d24503cb2891481c40c608e34100c 6 i.val)
theorem q16b : q1pv 1 q1l8 qat q1lo 4 := q1qf q1o0 q14p
def q1ox := 0xe00e
abbrev q1na := q1ql &&& q1ox
abbrev qd8 := q3r q1ox q1qi [0,7,8,9,2]
def q1lv := (1,q1ox,qd8,4,q1na)
def q1m1 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d245030b28920d3c718e1410c4002 6 i.val)
theorem q149 : q1pv 1 q1ox qd8 q1na 4 := q1qf q1m1 q14p
def q1hj := 0x1a01a
abbrev q1o7 := q1ql &&& q1hj
abbrev qab := q3r q1hj q1qi [0,7,9,10,2]
def q1ot := (1,q1hj,qab,4,q1o7)
def q1i7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d244e30b28920310718114f40200d 6 i.val)
theorem q13d : q1pv 1 q1hj qab q1o7 4 := q1qf q1i7 q14p
def q1hh := 0x2a02a
abbrev q1g6 := q1ql &&& q1hh
abbrev qb8 := q3r q1hh q1qi [0,7,9,11,2]
def q1ki := (1,q1hh,qb8,4,q1g6)
def q1gc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d240e30b28920d44718f101142003 6 i.val)
theorem q1eb : q1pv 1 q1hh qb8 q1g6 4 := q1qf q1gc q14p
def q1gm := 0x38038
abbrev q1js := q1ql &&& q1gm
abbrev q9d := q3r q1gm q1qi [0,9,10,11,2]
def q1ge := (1,q1gm,q9d,4,q1js)
def q1gk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d238d30b28921044718f084141003 6 i.val)
theorem q124 : q1pv 1 q1gm q9d q1js 4 := q1qf q1gk q14p
def q1ld := 0x145140
abbrev q1he := q1ql &&& q1ld
abbrev qbo := q3r q1ld q1qi [1,2,6,8,3]
def q1g3 := (1,q1ld,qbo,4,q1he)
def q1hn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65534503cd2ca2471485040ce08648100c 6 i.val)
theorem q16v : q1pv 1 q1ld qbo q1he 4 := q1qf q1hn q14p
def q1la := 0x186006
abbrev q1hb := q1ql &&& q1la
abbrev qbw := q3r q1la q1qi [0,2,7,8,3]
def q1hv := (1,q1la,qbw,4,q1hb)
def q1hp (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65524503cc2ca2481c250614e1014c300d 6 i.val)
theorem q132 : q1pv 1 q1la qbw q1hb 4 := q1qf q1hp q14p
def q1im := 0x186180
abbrev q1jt := q1ql &&& q1im
abbrev qbe := q3r q1im q1qi [1,2,7,8,3]
def q1iu := (1,q1im,qbe,4,q1jt)
def q1oa (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65524503cc2ca2461485040ce0874c100d 6 i.val)
theorem q19d : q1pv 1 q1im qbe q1jt 4 := q1qf q1oa q14p
def q1m7 := 0xa40a40000
abbrev q1h0 := q1ql &&& q1m7
abbrev qac := q3r q1m7 q1qi [3,6,9,11,5]
def q1k0 := (1,q1m7,qac,4,q1h0)
def q1mr (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8a07dd71b6996165134503ce34c2ca2481c61525c40d509e8c1021 6 i.val)
theorem q10k : q1pv 1 q1m7 qac q1h0 4 := q1qf q1mr q14p
def q1ow := 0xa80a80000
abbrev q1nr := q1ql &&& q1ow
abbrev qa0 := q3r q1ow q1qi [3,7,9,11,5]
def q1lm := (1,q1ow,qa0,4,q1nr)
def q1m0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8a079d71b6996165124503ce34c2ca2481c61535c40d509f8c1021 6 i.val)
theorem q1bt : q1pv 1 q1ow qa0 q1nr 4 := q1qf q1m0 q14p
def q1km := 0x6db
abbrev q1g0 := q1ql &&& q1km
abbrev qag := q3r q1km q1qi [0,6,7,9,10,1]
def q1lx := (1,q1km,qag,5,q1g0)
def q1lr : List (Nat × Nat × List Nat × Nat × Nat) := [q1mm]
def q15s : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1,4,6,7,9,1,1,1,1,1,1,1,0,3,10,0,0,0,0,0,0,0,0,0],rfl⟩
def qyp := (0x0,0)
def qg9 := q47 qag []
def qzt := q7c 0x0 0x0 2 1 1 1 1 1
def q1nn : Nat → Nat × Nat := fun _ => (0,0)
def q1ja := qf2 q1km 0 (qj0 qag 0x0 0x0 0) 4 q1nn
def qsf := qzf q1km qag 4 1 q1nn
def q14g := qeq q1km q1g0 q15s (q3p q1g0 q1lr) 0 qsf #[] qzt qyp q1ja
def qxo (t : Nat) : Bool := let s := qxy qag 4 1 t; !q69 qg9 s.2.2.1 || q19e q1km q1g0 q15s (q3p q1g0 q1lr) s || q1q0 0 qsf #[] qzt 0 t s
set_option maxHeartbeats 0 in
theorem qb0 : qr6 0 64 qxo = true := by decide +kernel
theorem q1bi : qc7 q1km q1g0 q15s (q3p q1g0 q1lr) qg9 (q1q0 0 qsf #[] qzt 0) qag 4 1 = true := qb0
theorem qt1 : qr6 0 0 q14g = true := rfl
theorem q176 : q1pa q1lr := qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q14p
set_option maxHeartbeats 0 in
theorem q14r : q1pv 1 q1km qag q1g0 5 := q1p6 (qm3 (m:=q1km) (g:=q1g0) (w:=36)) q1iv q176 q1bi qt1
def q1ic := 0x1e01e
abbrev q1fm := q1ql &&& q1ic
abbrev qba := q3r q1ic q1qi [0,7,8,9,10,2]
def q1jj := (1,q1ic,qba,5,q1fm)
def q1g9 : List (Nat × Nat × List Nat × Nat × Nat) := [q1lv,q1ot]
def q11j : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1,4,14,15,1,1,1,1,1,1,1,1,2,3,13,16,2,2,2,2,2,2,2,2],rfl⟩
def qq6 := (0x0,0)
def qfl := q47 qba []
def q11t := q7c 0x0 0x0 2 1 1 1 1 1
def q1hd : Nat → Nat × Nat := fun _ => (0,0)
def q1mi := qf2 q1ic 0 (qj0 qba 0x0 0x0 0) 4 q1hd
def quw := qzf q1ic qba 4 1 q1hd
def q15l := qeq q1ic q1fm q11j (q3p q1fm q1g9) 0 quw #[] q11t qq6 q1mi
def qxf (t : Nat) : Bool := let s := qxy qba 4 1 t; !q69 qfl s.2.2.1 || q19e q1ic q1fm q11j (q3p q1fm q1g9) s || q1q0 0 quw #[] q11t 0 t s
set_option maxHeartbeats 0 in
theorem q9p : qr6 0 64 qxf = true := by decide +kernel
theorem q13i : qc7 q1ic q1fm q11j (q3p q1fm q1g9) qfl (q1q0 0 quw #[] q11t 0) qba 4 1 = true := q9p
theorem qu0 : qr6 0 0 q15l = true := rfl
theorem q18t : q1pa q1g9 := qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q13d) q149
set_option maxHeartbeats 0 in
theorem q17c : q1pv 1 q1ic qba q1fm 5 := q1p6 (qm3 (m:=q1ic) (g:=q1fm) (w:=36)) q1jd q18t q13i qu0
def q1ns := 0xa00a28a
abbrev q1hg := q1ql &&& q1ns
abbrev q95 := q3r q1ns q1qi [0,1,2,7,9,4]
def q1k8 := (1,q1ns,q95,5,q1hg)
def q1oc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6985d65544d245038c2ca20614d6441c108f6c0243 6 i.val)
theorem q127 : q1pv 1 q1ns q95 q1hg 5 := q1qf q1oc q14r
def q1mo := 0xa28a280
abbrev q1gv := q1ql &&& q1mo
abbrev q9v := q3r q1mo q1qi [1,2,3,7,9,4]
def q1o1 := (1,q1mo,q9v,5,q1gv)
def q1jh (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6985d651245038c2ca2061440db54224f0594c01cd 6 i.val)
theorem q1eu : q1pv 1 q1mo q9v q1gv 5 := q1qf q1jh q14r
def q1kw := 0x18018618
abbrev q1ma := q1ql &&& q1kw
abbrev qc8 := q3r q1kw q1qi [0,1,2,9,10,4]
def q1nb := (1,q1kw,qc8,5,q1ma)
def q1iw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75a6585d65544d244e35070428c2c81c614204f6c3240 6 i.val)
theorem q14q : q1pv 1 q1kw qc8 q1ma 5 := q1qf q1iw q17c
def q1jz := 0x186006006
abbrev q1kk := q1ql &&& q1jz
abbrev qd4 := q3r q1jz q1qi [0,2,4,7,8,5]
def q1l7 := (1,q1jz,qd4,5,q1kk)
def q1fu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e285e75c6d85d65544d24503cc2ca2481c614d6447c10ce680802 6 i.val)
theorem q191 : q1pv 1 q1jz qd4 q1kk 5 := q1qf q1fu q14r
def q1h9 := 0x240249240
abbrev q1od := q1ql &&& q1h9
abbrev qbv := q3r q1h9 q1qi [1,2,3,6,9,5]
def q1nu := (1,q1h9,qbv,5,q1od)
def q1j8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e281f75c6da6585d651345038d2ca2071440e154224f05e48018c 6 i.val)
theorem q14x : q1pv 1 q1h9 qbv q1od 5 := q1qf q1j8 q14r
def q1fp := 0x3c000f000
abbrev q1hr := q1ql &&& q1fp
abbrev qcr := q3r q1fp q1qi [2,6,7,8,9,5]
def q1oj := (1,q1fp,qcr,5,q1hr)
def q1n1 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e275c6da6585d65544d24502ca2481c61440e17c281e04f34038c 6 i.val)
theorem q13x : q1pv 1 q1fp qcr q1hr 5 := q1qf q1n1 q14r
def q1lg := 0x451000451
abbrev q1je := q1ql &&& q1lg
abbrev q9h := q3r q1lg q1qi [0,1,4,6,10,5]
def q1mu := (1,q1lg,q9h,5,q1je)
def q1nj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e181f75b6995d65544d24503ce36270428c2c920714309e600181 6 i.val)
theorem q1dl : q1pv 1 q1lg q9h q1je 5 := q1qf q1nj q17c
def q1om := 0x514014014
abbrev q1ik := q1ql &&& q1om
abbrev qcp := q3r q1om q1qi [0,2,4,8,10,5]
def q1k2 := (1,q1om,qcp,5,q1ik)
def q1gd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e17de75b6585d65544d244f34c2e270440a2481c6143060682380 6 i.val)
theorem q11d : q1pv 1 q1om qcp q1ik 5 := q1qf q1gd q17c
def q1oz := 0x5c0000017
abbrev q1mt := q1ql &&& q1oz
abbrev qai := q3r q1oz q1qi [0,6,7,8,10,5]
def q1kv := (1,q1oz,qai,5,q1mt)
def q1ib (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e175c6da6585d65544d24503ce34c2ca2481e28067de144083040 6 i.val)
theorem q1a2 : q1pv 1 q1oz qai q1mt 5 := q1qf q1ib q14r
def q1io := 0xac002b000
abbrev q1p0 := q1ql &&& q1io
abbrev q8t := q3r q1io q1qi [2,6,7,9,11,5]
def q1g2 := (1,q1io,q8t,5,q1p0)
def q1mg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8a075c6da6585d65544d240e2ca2637de8481c61440c205134c3c0 6 i.val)
theorem q16c : q1pv 1 q1io q8t q1p0 5 := q1qf q1mg q17c
def q1oo := 0xb40000b40
abbrev q1k5 := q1ql &&& q1oo
abbrev qas := q3r q1oo q1qi [1,6,8,9,11,5]
def q1jx := (1,q1oo,qas,5,q1k5)
def q1nc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x89f75c6da6585d65544d24503ce34c2871440c82c21890608c07a1 6 i.val)
theorem q1bm : q1pv 1 q1oo qas q1k5 5 := q1qf q1nc q14r
def q1jq := 0xb4002d000
abbrev q1oq := q1ql &&& q1jq
abbrev qak := q3r q1jq q1qi [2,6,8,9,11,5]
def q1lz := (1,q1jq,qak,5,q1oq)
def q1hw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x89f75c6da6585d65544d240d2ca2481c61440cc44238f05e8c0821 6 i.val)
theorem q1am : q1pv 1 q1jq qak q1oq 5 := q1qf q1hw q14r
def q1i2 := 0xb80000b80
abbrev q1n4 := q1ql &&& q1i2
abbrev qcv := q3r q1i2 q1qi [1,7,8,9,11,5]
def q1ho := (1,q1i2,qcv,5,q1n4)
def q1g8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x89e75c6da6585d65544d24503ce34c2861440c82c21c90608c07e1 6 i.val)
theorem q16n : q1pv 1 q1i2 qcv q1n4 5 := q1qf q1g8 q14r
def q1me := 0x71c7
abbrev q1lj := q1ql &&& q1me
abbrev qaf := q3r q1me q1qi [0,1,6,7,8,2]
def q1ht := (1,q1me,qaf,6,q1lj)
def q1ig : List (Nat × Nat × List Nat × Nat × Nat) := [q1ke]
def q10c : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,14,6,6,6,6,6,6,6,6,0,2,8,12,13,0,0,0,0,0,0,0],rfl⟩
def qsp := (0x6838180e04038040e0681c1007060181006000181a01010040001,12)
def qf7 := q47 qaf []
def q13s := q7c 0xb100a1000000009109 0x40206ca020e1c3aa87250d881acc2e905a306c40b800f 8 4 10 4 1 4
def q1o6 := qk7 4 14 0x1080e832860d8035006c017007040f0
def q1i4 := qf2 q1me 12 (qj0 qaf 0xf00f000c70380f8007 0xca435288442925010b 12) 5 q1o6
def qpa := qzf q1me qaf 5 1 q1o6
def qiw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d24503ce2022ca24d1c11440cc180 6 i.val)
def q44 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d24503ce2022ca24d1c11440cc180 6 i.val)
def qi6 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffffceb9, 0), (0x102, 5), (0x4, 10)], [(0x2040, 5), (0x1000, 10)])],qiw,q44)]
def q19s := q1ak qi6
set_option maxHeartbeats 0 in
theorem q11e : qjx q1me q1lj 36 q19s := q3z (by decide +kernel)
def q15n := qeq q1me q1lj q10c (q3p q1lj q1ig) 9 qpa q19s q13s qsp q1i4
def qs2 (t : Nat) : Bool := let s := qxy qaf 5 1 t; !q69 qf7 s.2.2.1 || q19e q1me q1lj q10c (q3p q1lj q1ig) s || q1q0 9 qpa q19s q13s 0 t s
set_option maxHeartbeats 0 in
theorem qc2 : qr6 0 64 qs2 = true := by decide +kernel
theorem qz1 : qc7 q1me q1lj q10c (q3p q1lj q1ig) qf7 (q1q0 9 qpa q19s q13s 0) qaf 5 1 = true := qc2
set_option maxHeartbeats 0 in
theorem qrf : qr6 0 9 q15n = true := by decide +kernel
theorem qv2 : qr6 0 9 q15n = true := qrf
theorem q142 : q1pa q1ig := qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q16b
set_option maxHeartbeats 0 in
theorem q18k : q1pv 1 q1me qaf q1lj 6 := q1p6 q11e q1l0 q142 qz1 qv2
def q1jk := 0xd34d
abbrev q1kl := q1ql &&& q1jk
abbrev qc4 := q3r q1jk q1qi [0,1,6,8,9,2]
def q1mk := (1,q1jk,qc4,5,q1kl)
def q1il : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1do : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,9,14,15,6,6,6,6,6,6,6,6,0,2,8,3,12,0,0,0,0,0,0,0],rfl⟩
def qv6 := (0x603c180e04038040e040240006,6)
def qh3 := q47 qc4 []
def q15m := q7c 0x1 0x2e 2 1 6 1 1 1
def q1op := qk7 1 7 0x5c
def q1h4 := qf2 q1jk 6 (qj0 qc4 0xf227010c0 0xc003b1285 6) 4 q1op
def qtp := qzf q1jk qc4 4 1 q1op
def q1ch := qeq q1jk q1kl q1do (q3p q1kl q1il) 1 qtp #[] q15m qv6 q1h4
def qqa (t : Nat) : Bool := let s := qxy qc4 4 1 t; !q69 qh3 s.2.2.1 || q19e q1jk q1kl q1do (q3p q1kl q1il) s || q1q0 1 qtp #[] q15m 0 t s
set_option maxHeartbeats 0 in
theorem q9n : qr6 0 64 qqa = true := by decide +kernel
theorem q101 : qc7 q1jk q1kl q1do (q3p q1kl q1il) qh3 (q1q0 1 qtp #[] q15m 0) qc4 4 1 = true := q9n
set_option maxHeartbeats 0 in
theorem qv5 : qr6 0 1 q1ch = true := by decide +kernel
theorem qwm : qr6 0 1 q1ch = true := qv5
theorem q16u : q1pa q1il := show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q1fk : q1pv 1 q1jk qc4 q1kl 5 := q1p6 (qm3 (m:=q1jk) (g:=q1kl) (w:=36)) q1jf q16u q101 qwm
def q1gw := 0xe38e
abbrev q1hk := q1ql &&& q1gw
abbrev qcq := q3r q1gw q1qi [0,1,7,8,9,2]
def q1ka := (1,q1gw,qcq,6,q1hk)
def q1j9 : List (Nat × Nat × List Nat × Nat × Nat) := [q1lv]
def q115 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1,7,9,14,15,1,1,1,1,1,1,1,2,8,3,13,2,2,2,2,2,2,2,2],rfl⟩
def qts := (0x683c060f06838100e010381009018241a070401c1a01018040401,12)
def qf3 := q47 qcq []
def q1ah := q7c 0xb100a10091000009 0x38205070794443a807280dac1a982e205a206c20b800f 8 4 10 4 1 4
def q1jc := qk7 4 14 0x360041c2e007142d0ca0c1b005c00f0
def q1if := qf2 q1gw 12 (qj0 qcq 0xf80c6038001f078007 0xa144221c9a141484a3 12) 5 q1jc
def qv7 := qzf q1gw qcq 5 1 q1jc
def qj9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d24501c134c2ca2433c6144202380 6 i.val)
def q3s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d24501c134c2ca2433c6144202380 6 i.val)
def qie : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffff3e75, 0), (0x8, 5), (0x80, 8), (0x2, 13)], [(0x100, 5), (0x8000, 8), (0x4000, 13)])],qj9,q3s)]
def qz4 := q1ak qie
set_option maxHeartbeats 0 in
theorem q137 : qjx q1gw q1hk 36 qz4 := q3z (by decide +kernel)
def q141 := qeq q1gw q1hk q115 (q3p q1hk q1j9) 9 qv7 qz4 q1ah qts q1if
def qpq (t : Nat) : Bool := let s := qxy qcq 5 1 t; !q69 qf3 s.2.2.1 || q19e q1gw q1hk q115 (q3p q1hk q1j9) s || q1q0 9 qv7 qz4 q1ah 0 t s
set_option maxHeartbeats 0 in
theorem q8x : qr6 0 64 qpq = true := by decide +kernel
theorem q15v : qc7 q1gw q1hk q115 (q3p q1hk q1j9) qf3 (q1q0 9 qv7 qz4 q1ah 0) qcq 5 1 = true := q8x
set_option maxHeartbeats 0 in
theorem qqe : qr6 0 9 q141 = true := by decide +kernel
theorem qq9 : qr6 0 9 q141 = true := qqe
theorem q17e : q1pa q1j9 := qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q149
set_option maxHeartbeats 0 in
theorem q1f4 : q1pv 1 q1gw qcq q1hk 6 := q1p6 q137 q1ii q17e q15v qq9
def q1ju := 0x16596
abbrev q1gb := q1ql &&& q1ju
abbrev q8s := q3r q1ju q1qi [0,1,7,8,10,2]
def q1lq := (1,q1ju,q8s,6,q1gb)
def q1my (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d244f30e3502c91820441430081ca 6 i.val)
theorem q16x : q1pv 1 q1ju q8s q1gb 6 := q1qf q1my q18k
def q1in := 0x1a69a
abbrev q1hy := q1ql &&& q1in
abbrev q8r := q3r q1in q1qi [0,1,7,9,10,2]
def q1g5 := (1,q1in,q8r,6,q1hy)
def q1j7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d244e24f0cc2c81cd046142290100 6 i.val)
theorem q164 : q1pv 1 q1in q8r q1hy 6 := q1qf q1j7 q1f4
def q1gt := 0x1c71c
abbrev q1mb := q1ql &&& q1gt
abbrev q9o := q3r q1gt q1qi [0,1,8,9,10,2]
def q1n5 := (1,q1gt,q9o,6,q1mb)
def q1g7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d244d30440a2c71833c9141002388 6 i.val)
theorem q14v : q1pv 1 q1gt q9o q1mb 6 := q1qf q1g7 q18k
def q1j5 := 0x2aaaa
abbrev q1mw := q1ql &&& q1j5
abbrev qbk := q3r q1j5 q1qi [0,1,7,9,11,2]
def q1fq := (1,q1j5,qbk,5,q1mw)
def q1ou : List (Nat × Nat × List Nat × Nat × Nat) := [q1ki]
def q189 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1,7,9,11,15,17,1,1,1,1,1,1,3,5,13,3,3,3,3,3,3,3,3,3],rfl⟩
def qx7 := (0x68440a110282c1a07068040601,6)
def qfm := q47 qbk []
def q19o := q7c 0x19 0x719025 3 1 10 1 1 1
def q1fv := qk7 2 12 0xc65094
def q1ny := qf2 q1j5 6 (qj0 qbk 0xc38007303 0x998066019 6) 4 q1fv
def qrb := qzf q1j5 qbk 4 1 q1fv
def q193 := qeq q1j5 q1mw q189 (q3p q1mw q1ou) 2 qrb #[] q19o qx7 q1ny
def qye (t : Nat) : Bool := let s := qxy qbk 4 1 t; !q69 qfm s.2.2.1 || q19e q1j5 q1mw q189 (q3p q1mw q1ou) s || q1q0 2 qrb #[] q19o 0 t s
set_option maxHeartbeats 0 in
theorem q91 : qr6 0 64 qye = true := by decide +kernel
theorem q1bx : qc7 q1j5 q1mw q189 (q3p q1mw q1ou) qfm (q1q0 2 qrb #[] q19o 0) qbk 4 1 = true := q91
set_option maxHeartbeats 0 in
theorem qr1 : qr6 0 2 q193 = true := by decide +kernel
theorem qrm : qr6 0 2 q193 = true := qr1
theorem q11n : q1pa q1ou := qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q1eb
set_option maxHeartbeats 0 in
theorem q1aj : q1pv 1 q1j5 qbk q1mw 5 := q1p6 (qm3 (m:=q1j5) (g:=q1mw) (w:=36)) q1i6 q11n q1bx qrm
def q1fo := 0x32cb2
abbrev q1kz := q1ql &&& q1fo
abbrev q9x := q3r q1fo q1qi [0,1,7,10,11,2]
def q1id := (1,q1fo,q9x,6,q1kz)
def q1gh (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d23ce2d114c2481cd0460c2290100 6 i.val)
theorem q1ca : q1pv 1 q1fo q9x q1kz 6 := q1qf q1gh q1f4
def q1jp := 0x1c01c7
abbrev q1oe := q1ql &&& q1jp
abbrev qcu := q3r q1jp q1qi [0,1,6,7,8,3]
def q1m3 := (1,q1jp,qcu,6,q1oe)
def q1k4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d655140f38d3144d22ca2481c61440c2040 6 i.val)
theorem q108 : q1pv 1 q1jp qcu q1oe 6 := q1qf q1k4 q18k
def q1lk := 0x34d340
abbrev q1m6 := q1ql &&& q1lk
abbrev qbc := q3r q1lk q1qi [1,2,6,8,9,3]
def q1o4 := (1,q1lk,qbc,5,q1m6)
def q1l9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d64d140d50b38a2075453c4243482301180 6 i.val)
theorem q11s : q1pv 1 q1lk qbc q1m6 5 := q1qf q1l9 q1aj
def q1i3 := 0x130004d3
abbrev q1nt := q1ql &&& q1i3
abbrev qb7 := q3r q1i3 q1qi [0,1,6,7,10,4]
def q1l3 := (1,q1i3,qb7,5,q1nt)
def q1ku (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75b69759551349140f70e10d28c64b0491c8605003182 6 i.val)
theorem q14s : q1pv 1 q1i3 qb7 q1nt 5 := q1qf q1ku q1aj
def q1nv := 0x34000d340
abbrev q1gi := q1ql &&& q1nv
abbrev qav := q3r q1nv q1qi [1,2,6,8,9,5]
def q1ih := (1,q1nv,qav,6,q1gi)
def q1nl : List (Nat × Nat × List Nat × Nat × Nat) := []
def q11l : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,14,9,15,30,32,6,6,6,6,6,6,12,8,33,12,12,12,12,12,12,12,12,12],rfl⟩
def qtq := (0x422004080421e06078420f0603c180e040384209040241006,11)
def qgy := q47 qav []
def q1cz := q7c 0xb19209 0x10389ca020e5c3a207380d8e1acc2e785ab06c60b800f 8 4 10 2 3 4
def q1kx := qk7 3 8 0xb8e2e178
def q1gg := qf2 q1nv 11 (qj0 qav 0x3c0066c306043c007 0x2a25444162c05820b 11) 5 q1kx
def qxz := qzf q1nv qav 5 1 q1kx
def qhz (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e230e7cf75c6da6585d65544d24507a03612ca1881c91440c2040 6 i.val)
def q4k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e230e7cf75c6da6585d65544d24507a03612ca1881c91440c2040 6 i.val)
def qiv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e285e7e075c6da6585d65544d24502463482ca3cc1ce1440c2040 6 i.val)
def q4b (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e285e7e075c6da6585d65544d24502463482ca3cc1ce1440c2040 6 i.val)
def qj8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e230f7ce75c6da6585d65544d24501893482ca7a11e01440c2040 6 i.val)
def q4l (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e22067c975c6da6585d65544d245081e3612ca38c1cf1440c2040 6 i.val)
def qi4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28497cf75c6da6585d65544d245078634c2ca8081ce1440c2040 6 i.val)
def q3q (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28497cf75c6da6585d65544d245078634c2ca8081ce1440c2040 6 i.val)
def qj1 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e23067de75c6da6585d65544d24503c93612ca3881e01440c2040 6 i.val)
def q42 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e23067de75c6da6585d65544d24503c93612ca3881e01440c2040 6 i.val)
def qik (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e22207ce75c6da6585d65544d245019e34c2ca2611cf1440c2040 6 i.val)
def q45 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e22207ce75c6da6585d65544d245019e34c2ca2611cf1440c2040 6 i.val)
def qi5 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xcbfff2dbf, 0), (0x40, 3), (0x8000, 15), (0x4000, 18), (0x1000, 21)], [(0x200, 3), (0x40000000, 15), (0x100000000, 18), (0x200000000, 21)])],qhz,q4k),([([(0xebfff2cbf, 0), (0x40000000, 2), (0x100, 4), (0x200, 6), (0x40, 8)], [(0x100000000, 2), (0x1000, 4), (0x8000, 6), (0x4000, 8)])],qiv,q4b),([([(0xcbfff2cbf, 0), (0x100, 4), (0x200, 5), (0x40, 9), (0x4000, 16), (0x8000, 17), (0x1000, 21)], [(0x40000000, 21), (0x200000000, 25), (0x100000000, 26)])],qj8,q4l),([([(0xebfff3dbf, 0), (0x40, 8), (0x8000, 15), (0x200, 23)], [(0x4000, 8), (0x40000000, 15), (0x100000000, 23)])],qi4,q3q),([([(0xcffffadbf, 0), (0x200, 5), (0x1000, 21), (0x40, 26)], [(0x4000, 5), (0x200000000, 21), (0x100000000, 26)])],qj1,q42),([([(0xdbfff3ebf, 0), (0x40, 9), (0x4000, 16), (0x100, 25)], [(0x8000, 9), (0x40000000, 16), (0x200000000, 25)])],qik,q45)]
def q119 := q1ak qi5
set_option maxHeartbeats 0 in
theorem q1dg : qjx q1nv q1gi 36 q119 := q3z (by decide +kernel)
def q1bs := qeq q1nv q1gi q11l (q3p q1gi q1nl) 4 qxz q119 q1cz qtq q1gg
def qt2 (t : Nat) : Bool := let s := qxy qav 5 1 t; !q69 qgy s.2.2.1 || q19e q1nv q1gi q11l (q3p q1gi q1nl) s || q1q0 4 qxz q119 q1cz 0 t s
set_option maxHeartbeats 0 in
theorem qal : qr6 0 64 qt2 = true := by decide +kernel
theorem q158 : qc7 q1nv q1gi q11l (q3p q1gi q1nl) qgy (q1q0 4 qxz q119 q1cz 0) qav 5 1 = true := qal
set_option maxHeartbeats 0 in
theorem qq1 : qr6 0 4 q1bs = true := by decide +kernel
theorem qu5 : qr6 0 4 q1bs = true := qq1
theorem q107 : q1pa q1nl := show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q14j : q1pv 1 q1nv qav q1gi 6 := q1p6 q1dg q13r q107 q158 qu5
def q1nd := 0x38e00e000
abbrev q1ir := q1ql &&& q1nd
abbrev q94 := q3r q1nd q1qi [2,4,7,8,9,5]
def q1jl := (1,q1nd,q94,6,q1ir)
def q1hf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e279d7185d65544d245030b2892077d934614481a38308185b3c0 6 i.val)
theorem q1bw : q1pv 1 q1nd q94 q1ir 6 := q1qf q1hf q1f4
def q1m5 := 0x596000016
abbrev q1gu := q1ql &&& q1m5
abbrev qco := q3r q1m5 q1qi [0,4,7,8,10,5]
def q1kb := (1,q1m5,qco,5,q1gu)
def q1lt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e179d6d85d65544d24503ce34c70b10a8896480477c6685083800 6 i.val)
theorem q1az : q1pv 1 q1m5 qco q1gu 5 := q1qf q1lt q1aj
def q1kf := 0x940940940
abbrev q1n9 := q1ql &&& q1kf
abbrev qah := q3r q1kf q1qi [1,3,6,8,11,5]
def q1j0 := (1,q1kf,qah,6,q1n9)
def q1gn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8a18e07de75c6da6585954d140f38d5d43122892c81c61440c2040 6 i.val)
theorem q16a : q1pv 1 q1kf qah q1n9 6 := q1qf q1gn q14j
def q1i9 := 0xa28a28a
abbrev q1lf := q1ql &&& q1i9
abbrev qa3 := q3r q1i9 q1qi [0,1,2,3,7,9,4]
def q1jy : List (Nat × Nat × List Nat × Nat × Nat) := [q1k8,q1o1]
def q186 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1,7,9,15,21,25,1,1,1,1,1,1,13,19,3,27,13,13,13,13,13,13,13,13],rfl⟩
def qqw := (0x0,0)
def qhb := q47 qa3 []
def q1f5 := q7c 0x0 0x0 2 1 1 1 1 1
def q1n7 : Nat → Nat × Nat := fun _ => (0,0)
def q1n8 := qf2 q1i9 0 (qj0 qa3 0x0 0x0 0) 5 q1n7
def qr9 := qzf q1i9 qa3 5 1 q1n7
def q12y := qeq q1i9 q1lf q186 (q3p q1lf q1jy) 0 qr9 #[] q1f5 qqw q1n8
def qpy (t : Nat) : Bool := let s := qxy qa3 5 1 t; !q69 qhb s.2.2.1 || q19e q1i9 q1lf q186 (q3p q1lf q1jy) s || q1q0 0 qr9 #[] q1f5 0 t s
set_option maxHeartbeats 0 in
theorem q9i : qr6 0 128 qpy = true := by decide +kernel
theorem q157 : qc7 q1i9 q1lf q186 (q3p q1lf q1jy) qhb (q1q0 0 qr9 #[] q1f5 0) qa3 5 1 = true := q9i
theorem qyt : qr6 0 0 q12y = true := rfl
theorem q188 : q1pa q1jy := qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q1eu) q127
set_option maxHeartbeats 0 in
theorem q1cb : q1pv 1 q1i9 qa3 q1lf 6 := q1p6 (qm3 (m:=q1i9) (g:=q1lf) (w:=36)) q19f q188 q157 qyt
def q1hx := 0x28028a28a
abbrev q1mf := q1ql &&& q1hx
abbrev qc1 := q3r q1hx q1qi [0,1,2,3,7,9,5]
def q1ft := (1,q1hx,qc1,6,q1mf)
def q1fn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e281e75c6da8597d85d65544d24503ce34c2ca2481c61440c2040 6 i.val)
theorem q17k : q1pv 1 q1hx qc1 q1mf 6 := q1qf q1fn q1cb
def q1ok := 0xf3cf
abbrev q1on := q1ql &&& q1ok
abbrev qb3 := q3r q1ok q1qi [0,1,6,7,8,9,2]
def q1p4 := (1,q1ok,qb3,7,q1on)
def q1nf : List (Nat × Nat × List Nat × Nat × Nat) := [q1ht,q1ka]
def q1da : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,9,14,15,6,6,6,6,6,6,0,2,8,3,12,13,0,0,0,0,0,0],rfl⟩
def qre := (0x0,0)
def qgq := q47 qb3 []
def q11c := q7c 0x0 0x0 2 1 1 1 1 1
def q1o2 : Nat → Nat × Nat := fun _ => (0,0)
def q1fz := qf2 q1ok 0 (qj0 qb3 0x0 0x0 0) 6 q1o2
def qqm := qzf q1ok qb3 6 1 q1o2
def q1c8 := qeq q1ok q1on q1da (q3p q1on q1nf) 0 qqm #[] q11c qre q1fz
def qvg (t : Nat) : Bool := let s := qxy qb3 6 1 t; !q69 qgq s.2.2.1 || q19e q1ok q1on q1da (q3p q1on q1nf) s || q1q0 0 qqm #[] q11c 0 t s
set_option maxHeartbeats 0 in
theorem qbf : qr6 0 128 qvg = true := by decide +kernel
theorem q16r : qc7 q1ok q1on q1da (q3p q1on q1nf) qgq (q1q0 0 qqm #[] q11c 0) qb3 6 1 = true := qbf
theorem qxu : qr6 0 0 q1c8 = true := rfl
theorem q1ay : q1pa q1nf := qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q1f4) q18k
set_option maxHeartbeats 0 in
theorem qz0 : q1pv 1 q1ok qb3 q1on 7 := q1p6 (qm3 (m:=q1ok) (g:=q1on) (w:=36)) q17u q1ay q16r qxu
def q15y := 0x175d7
abbrev q18o := q1ql &&& q15y
abbrev q5j := q3r q15y q1qi [0,1,6,7,8,10,2]
def q156 := (1,q15y,q5j,7,q18o)
def q136 : List (Nat × Nat × List Nat × Nat × Nat) := [q1ht,q1lq]
def qtj : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,4,14,6,6,6,6,6,6,6,0,2,8,10,12,13,16,0,0,0,0,0],rfl⟩
def qm2 := (0x0,0)
def qbn := q47 q5j []
def qw2 := q7c 0x0 0x0 2 1 1 1 1 1
def q1dn : Nat → Nat × Nat := fun _ => (0,0)
def q1eo := qf2 q15y 0 (qj0 q5j 0x0 0x0 0) 6 q1dn
def qoo := qzf q15y q5j 6 1 q1dn
def qul := qeq q15y q18o qtj (q3p q18o q136) 0 qoo #[] qw2 qm2 q1eo
def qo2 (t : Nat) : Bool := let s := qxy q5j 6 1 t; !q69 qbn s.2.2.1 || q19e q15y q18o qtj (q3p q18o q136) s || q1q0 0 qoo #[] qw2 0 t s
set_option maxHeartbeats 0 in
theorem q7t : qr6 0 128 qo2 = true := by decide +kernel
theorem qpi : qc7 q15y q18o qtj (q3p q18o q136) qbn (q1q0 0 qoo #[] qw2 0) q5j 6 1 = true := q7t
theorem qjj : qr6 0 0 qul = true := rfl
theorem qxi : q1pa q136 := qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q16x) q18k
set_option maxHeartbeats 0 in
theorem qpp : q1pv 1 q15y q5j q18o 7 := q1p6 (qm3 (m:=q15y) (g:=q18o) (w:=36)) q180 qxi qpi qjj
def q19j := 0x1e79e
abbrev q154 := q1ql &&& q19j
abbrev q7n := q3r q19j q1qi [0,1,7,8,9,10,2]
def q1ac := (1,q19j,q7n,8,q154)
def qzp : List (Nat × Nat × List Nat × Nat × Nat) := [q1g5,q1n5,q1lq,q1ka,q1jj]
def qxs : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1,7,9,4,14,15,1,1,1,1,1,1,2,8,3,10,13,16,2,2,2,2,2,2],rfl⟩
def qm8 := (0x803c1a0f0183c200e06838100e01838040e050241009018241a070501c10070101c2004068101404018100404068041001018040401,24)
def qa6 := q47 q7n []
def qt4 := q7c 0x8810008617e47c10007a10007430000007026e10006c10006630000000000000005c50000005820005610005410000004a50004810004614033e10003c1382361341000321000301284014 0x319345ec69c310374a03001c5c020acc715b1a2c94054638a40a1380ea601c466388ccd1232022328420387ccd8f01b1d035380226c040c9a0183342805250ca0b194953282606a4804888088d01d1a6683ccd4719a0c02912020240a0501488011080200804020140201c0c65214074180901011640ff5c1f9683ee807b8e0f5941e7003bc0076b40eaa01be80372506d400bf2c178d02e9703f200762c0dc38178001f 12 5 12 6 1 5
def q16s := qk7 6 18 0x1fc0934c4072e634bc042e07d025029634acc729028a41bc001d98072606d0190213348cca2101c8417c03366c0d9b0356c045b0106c174034060cd1803f00ca5132844ca14035440491011440ec033530cd0c334340a4c037000a4802824044802f00ca4101d040a040120407020110407c0
def q16e := qf2 q19j 24 (qj0 q7n 0xff00000001f0e0e0001f0000001e0f00fe000001ff 0xd8118890894022202205461548108804cc44232233 24) 7 q16s
def qnj := qzf q19j q7n 7 1 q16s
def qfe (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d24420440cc2c81ca24614e3503c0 6 i.val)
def q3k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d24420440cc2c81ca24614e3503c0 6 i.val)
def qfp : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffe1861, 0), (0x180, 2), (0x18, 10), (0x6, 14)], [(0x600, 2), (0x6000, 10), (0x18000, 14)])],qfe,q3k)]
def qvm := q1ak qfp
set_option maxHeartbeats 0 in
theorem qvv : qjx q19j q154 36 qvm := q3z (by decide +kernel)
def qud := qeq q19j q154 qxs (q3p q154 qzp) 51 qnj qvm qt4 qm8 q16e
def qmx (t : Nat) : Bool := let s := qxy q7n 7 1 t; !q69 qa6 s.2.2.1 || q19e q19j q154 qxs (q3p q154 qzp) s || q1q0 51 qnj qvm qt4 0 t s
set_option maxHeartbeats 0 in
theorem q8g : qr6 0 128 qmx = true := by decide +kernel
theorem qpc : qc7 q19j q154 qxs (q3p q154 qzp) qa6 (q1q0 51 qnj qvm qt4 0) q7n 7 1 = true := q8g
set_option maxHeartbeats 0 in
theorem qn0 : qr6 0 16 qud = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qis : qr6 16 16 qud = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qi0 : qr6 32 16 qud = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qit : qr6 48 3 qud = true := by decide +kernel
theorem qe0 : qr6 0 51 qud = true := (@q43 0 32 19 qud (@q43 0 16 16 qud qn0 qis) (@q43 32 16 3 qud qi0 qit))
theorem qk1 : qr6 0 51 qud = true := qe0
theorem qyl : q1pa qzp := qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q17c) q1f4) q16x) q14v) q164
set_option maxHeartbeats 0 in
theorem qw7 : q1pv 1 q19j q7n q154 8 := q1p6 qvv q12x qyl qpc qk1
def q1c4 := 0x35d75
abbrev q19n := q1ql &&& q1c4
abbrev q6l := q3r q1c4 q1qi [0,1,6,8,10,11,2]
def q133 := (1,q1c4,q6l,7,q19n)
def q112 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d23c034414224c1d044e0c604a2c8 6 i.val)
theorem quo : q1pv 1 q1c4 q6l q19n 7 := q1qf q112 qpp
def q18h := 0x3aeba
abbrev q182 := q1ql &&& q18h
abbrev q7i := q3r q18h q1qi [0,1,7,9,10,11,2]
def q1c0 := (1,q18h,q7i,7,q182)
def q1c1 : List (Nat × Nat × List Nat × Nat × Nat) := [q1ga,q1ge,q1fq,q1g5,q1id]
def qss : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1,7,9,4,11,15,17,1,1,1,1,1,3,10,5,13,16,3,3,3,3,3,3,3],rfl⟩
def qp1 := (0x2011068440a0b050241a070501c2004050100a04068040a01,11)
def qd3 := q47 q7i []
def quk := q7c 0xa40840004 0x5c70c10415c8561154017 6 3 10 3 1 3
def q15q := qk7 3 13 0x31ca2b80418ac05500b8
def q10i := qf2 q18h 11 (qj0 q7i 0x18038001c10018cf001f 0x194882cb800090854105 11) 6 q15q
def qow := qzf q18h q7i 6 1 q15q
def qvp := qeq q18h q182 qss (q3p q182 q1c1) 6 qow #[] quk qp1 q10i
def ql8 (t : Nat) : Bool := let s := qxy q7i 6 1 t; !q69 qd3 s.2.2.1 || q19e q18h q182 qss (q3p q182 q1c1) s || q1q0 6 qow #[] quk 0 t s
set_option maxHeartbeats 0 in
theorem q6u : qr6 0 128 ql8 = true := by decide +kernel
theorem qw1 : qc7 q18h q182 qss (q3p q182 q1c1) qd3 (q1q0 6 qow #[] quk 0) q7i 6 1 = true := q6u
set_option maxHeartbeats 0 in
theorem qlf : qr6 0 6 qvp = true := by decide +kernel
theorem qkn : qr6 0 6 qvp = true := qlf
theorem qtu : q1pa q1c1 := qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q1ca) q164) q1aj) q124) qz6
set_option maxHeartbeats 0 in
theorem qvc : q1pv 1 q18h q7i q182 7 := q1p6 (qm3 (m:=q18h) (g:=q182) (w:=36)) q18v qtu qw1 qkn
def q18w := 0x1c71c7
abbrev q1fg := q1ql &&& q18w
abbrev q5y := q3r q18w q1qi [0,1,2,6,7,8,3]
def q181 := (1,q18w,q5y,7,q1fg)
def q1dp : List (Nat × Nat × List Nat × Nat × Nat) := [q1hv,q1g3,q1iu,q1ht,q1m3]
def qta : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,14,20,6,6,6,6,6,6,6,0,12,13,2,8,18,19,0,0,0,0,0],rfl⟩
def qoq := (0x985024140405004140981c1007090181006000182601010040001,12)
def qbi := q47 q5y []
def qyj := q7c 0x498201caa0001084 0x100e141028386c74809041c387630cc415801b 7 3 10 4 1 3
def q103 := qk7 4 14 0x1c80ec31d407141240cc02b007041b0
def q1fh := qf2 q18w 12 (qj0 q5y 0xf00f000c70380000f8007 0xca435288442900025010b 12) 6 q103
def qjw := qzf q18w q5y 6 1 q103
def qvh := qeq q18w q1fg qta (q3p q1fg q1dp) 9 qjw #[] qyj qoq q1fh
def qlt (t : Nat) : Bool := let s := qxy q5y 6 1 t; !q69 qbi s.2.2.1 || q19e q18w q1fg qta (q3p q1fg q1dp) s || q1q0 9 qjw #[] qyj 0 t s
set_option maxHeartbeats 0 in
theorem q89 : qr6 0 128 qlt = true := by decide +kernel
theorem qyn : qc7 q18w q1fg qta (q3p q1fg q1dp) qbi (q1q0 9 qjw #[] qyj 0) q5y 6 1 = true := q89
set_option maxHeartbeats 0 in
theorem ql9 : qr6 0 9 qvh = true := by decide +kernel
theorem qo3 : qr6 0 9 qvh = true := ql9
theorem qq2 : q1pa q1dp := qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q108) q18k) q19d) q16v) q132
set_option maxHeartbeats 0 in
theorem qrj : q1pv 1 q18w q5y q1fg 7 := q1p6 (qm3 (m:=q18w) (g:=q1fg) (w:=36)) q138 qq2 qyn qo3
def q1er := 0x34d34d
abbrev q1bz := q1ql &&& q1er
abbrev q5l := q3r q1er q1qi [0,1,2,6,8,9,3]
def q1bj := (1,q1er,q5l,6,q1bz)
def q1f6 : List (Nat × Nat × List Nat × Nat × Nat) := [q1mk,q1o4]
def qxv : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,14,9,15,20,21,6,6,6,6,6,6,0,12,2,8,3,18,0,0,0,0,0,0],rfl⟩
def qnu := (0x0,0)
def qbg := q47 q5l []
def qt9 := q7c 0x0 0x0 2 1 1 1 1 1
def q14o : Nat → Nat × Nat := fun _ => (0,0)
def q19x := qf2 q1er 0 (qj0 q5l 0x0 0x0 0) 5 q14o
def qnw := qzf q1er q5l 5 1 q14o
def qqr := qeq q1er q1bz qxv (q3p q1bz q1f6) 0 qnw #[] qt9 qnu q19x
def qle (t : Nat) : Bool := let s := qxy q5l 5 1 t; !q69 qbg s.2.2.1 || q19e q1er q1bz qxv (q3p q1bz q1f6) s || q1q0 0 qnw #[] qt9 0 t s
set_option maxHeartbeats 0 in
theorem q55 : qr6 0 128 qle = true := by decide +kernel
theorem qun : qc7 q1er q1bz qxv (q3p q1bz q1f6) qbg (q1q0 0 qnw #[] qt9 0) q5l 5 1 = true := q55
theorem qoj : qr6 0 0 qqr = true := rfl
theorem qum : q1pa q1f6 := qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q11s) q1fk
set_option maxHeartbeats 0 in
theorem qqz : q1pv 1 q1er q5l q1bz 6 := q1p6 (qm3 (m:=q1er) (g:=q1bz) (w:=36)) q13n qum qun qoj
def q1dz := 0x38e38e
abbrev q126 := q1ql &&& q1dz
abbrev q8b := q3r q1dz q1qi [0,1,2,7,8,9,3]
def q173 := (1,q1dz,q8b,7,q126)
def q130 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d649140c50238b20a5433c62454c13441c0 6 i.val)
theorem qyi : q1pv 1 q1dz q8b q126 7 := q1qf q130 qvc
def q17g := 0x596596
abbrev q13w := q1ql &&& q17g
abbrev q8m := q3r q17g q1qi [0,1,2,7,8,10,3]
def q14b := (1,q17g,q8m,7,q13w)
def q11b (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d54944d644f30e3502c91820441430081ca 6 i.val)
theorem qto : q1pv 1 q17g q8m q13w 7 := q1qf q11b qrj
def qzq := 0x78079e
abbrev q19p := q1ql &&& qzq
abbrev q5m := q3r qzq q1qi [0,1,7,8,9,10,3]
def q1cy := (1,qzq,q5m,8,q19p)
def q12j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d24503ce3565544cc2ca2481c61440c2040 6 i.val)
theorem qx3 : q1pv 1 qzq q5m q19p 8 := q1qf q12j qw7
def q19r := 0x1a01a69a
abbrev q13k := q1ql &&& q19r
abbrev q6i := q3r q19r q1qi [0,1,2,7,9,10,4]
def q15i := (1,q19r,q6i,7,q13k)
def q10m (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75a61759551349138c71010b28864d0461c56cf0c2240 6 i.val)
theorem qqu : q1pv 1 q19r q6i q13k 7 := q1qf q10m qvc
def q10l := 0x32032cb2
abbrev q1b9 := q1ql &&& q10l
abbrev q5p := q3r q10l q1qi [0,1,2,7,10,11,4]
def q120 := (1,q10l,q5p,7,q1b9)
def q1al (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de6da61759551348f38c71010928864d0461c37511422c0 6 i.val)
theorem qwl : q1pv 1 q10l q5p q1b9 7 := q1qf q1al qvc
def q10v := 0x3a03ae80
abbrev q1e6 := q1ql &&& q10v
abbrev q8a := q3r q10v q1qi [1,2,7,9,10,11,4]
def q1dr := (1,q10v,q8a,7,q1e6)
def q1e8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de6985d65544d238c2064503c53442ca2431c275c6c1640 6 i.val)
theorem qqp : q1pv 1 q10v q8a q1e6 7 := q1qf q1e8 qvc
def q16o := 0x1c00071c7
abbrev q12o := q1ql &&& q16o
abbrev q7a := q3r q16o q1qi [0,1,2,6,7,8,5]
def q1ez := (1,q16o,q7a,7,q12o)
def q1fb : List (Nat × Nat × List Nat × Nat × Nat) := [q1ht]
def qpm : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,14,30,31,32,6,6,6,6,6,0,12,13,2,8,0,0,0,0,0,0,0],rfl⟩
def qjl := (0x408004200687c181e000781a0e06038100e010381007040180006010040001,14)
def qcz := q47 q7a []
def qwr := q7c 0xe402a0084004 0x60417324ca0b2870fcc3710bc01f 7 3 10 3 1 3
def q1d0 := qk7 4 14 0xfc0106cc932840dc32820bc01f0
def q150 := qf2 q16o 14 (qj0 q7a 0x3e00c78081318301e00070003 0xc1e89001a14d808161227 14) 6 q1d0
def qk4 := qzf q16o q7a 6 1 q1d0
def qqs := qeq q16o q12o qpm (q3p q12o q1fb) 8 qk4 #[] qwr qjl q150
def qjp (t : Nat) : Bool := let s := qxy q7a 6 1 t; !q69 qcz s.2.2.1 || q19e q16o q12o qpm (q3p q12o q1fb) s || q1q0 8 qk4 #[] qwr 0 t s
set_option maxHeartbeats 0 in
theorem q4v : qr6 0 128 qjp = true := by decide +kernel
theorem qv3 : qc7 q16o q12o qpm (q3p q12o q1fb) qcz (q1q0 8 qk4 #[] qwr 0) q7a 6 1 = true := q4v
set_option maxHeartbeats 0 in
theorem qms : qr6 0 8 qqs = true := by decide +kernel
theorem qmp : qr6 0 8 qqs = true := qms
theorem qve : q1pa q1fb := qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q18k
set_option maxHeartbeats 0 in
theorem qxe : q1pv 1 q16o q7a q12o 7 := q1p6 (qm3 (m:=q16o) (g:=q12o) (w:=36)) q1eg qve qv3 qmp
def q1aa := 0x2c02cb00b
abbrev q14l := q1ql &&& q1aa
abbrev q6d := q3r q1aa q1qi [0,2,3,6,7,9,5]
def q11x := (1,q1aa,q6d,7,q14l)
def q18c (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e281d71b6996175944503954d22ca24f34c2071a17de144083040 6 i.val)
theorem qwz : q1pv 1 q1aa q6d q14l 7 := q1qf q18c qrj
def q1c5 := 0x2cb00b2c0
abbrev q1a3 := q1ql &&& q1c5
abbrev q5c := q3r q1c5 q1qi [1,2,4,6,7,9,5]
def q148 := (1,q1c5,q5c,7,q1a3)
def q1e4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28091c675c69759551349140e2ca20f34c1440e17de08101b658 6 i.val)
theorem qrz : q1pv 1 q1c5 q5c q1a3 7 := q1qf q1e4 qxe
def q15x := 0x34000d34d
abbrev q1ax := q1ql &&& q15x
abbrev q5e := q3r q15x q1qi [0,1,2,6,8,9,5]
def q1cv := (1,q15x,q5e,7,q1ax)
def q17x : List (Nat × Nat × List Nat × Nat × Nat) := [q1ih]
def qy0 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,14,9,15,30,32,6,6,6,6,6,6,0,12,2,8,3,33,0,0,0,0,0,0],rfl⟩
def qju := (0x10880102001080421e06078001e0603c060f06038100e010381009018240006,14)
def qd9 := q47 q5e []
def qxp := q7c 0x4 0x3f9769b85e 6 3 7 1 2 3
def q116 := qk7 2 9 0x3f178
def q1bc := qf2 q15x 14 (qj0 q5e 0x3f00031b8381c040f8001c000 0x2400910981c0e842a0405094b 14) 6 q116
def qjy := qzf q15x q5e 6 1 q116
def qh6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e230e7cf75c6da6585d65544d24507a03612ca1881c9144002043 6 i.val)
def q2p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e230e7cf75c6da6585d65544d24507a03612ca1881c9144002043 6 i.val)
def qex (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e22067c975c6da6585d65544d245081e3612ca38c1cf144080043 6 i.val)
def q3i (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e230f7ce75c6da6585d65544d24501893482ca7a11e0144003042 6 i.val)
def qef : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xcbfff2db6, 0), (0x41, 3), (0x8000, 15), (0x4000, 18), (0x1000, 21)], [(0x208, 3), (0x40000000, 15), (0x100000000, 18), (0x200000000, 21)])],qh6,q2p),([([(0xcbfff2cb2, 0), (0x4, 1), (0x1, 2), (0x200, 21), (0x100, 25), (0x40, 26)], [(0x8, 3), (0x1000, 4), (0x4000, 5), (0x8000, 9), (0x40000000, 16), (0x100000000, 17), (0x200000000, 21)])],qex,q3i)]
def qpt := q1ak qef
set_option maxHeartbeats 0 in
theorem qp5 : qjx q15x q1ax 36 qpt := q3z (by decide +kernel)
def qyo := qeq q15x q1ax qy0 (q3p q1ax q17x) 2 qjy qpt qxp qju q1bc
def qmd (t : Nat) : Bool := let s := qxy q5e 6 1 t; !q69 qd9 s.2.2.1 || q19e q15x q1ax qy0 (q3p q1ax q17x) s || q1q0 2 qjy qpt qxp 0 t s
set_option maxHeartbeats 0 in
theorem q79 : qr6 0 128 qmd = true := by decide +kernel
theorem qwo : qc7 q15x q1ax qy0 (q3p q1ax q17x) qd9 (q1q0 2 qjy qpt qxp 0) q5e 6 1 = true := q79
set_option maxHeartbeats 0 in
theorem qno : qr6 0 2 qyo = true := by decide +kernel
theorem qn7 : qr6 0 2 qyo = true := qno
theorem qyw : q1pa q17x := qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q14j
set_option maxHeartbeats 0 in
theorem qvj : q1pv 1 q15x q5e q1ax 7 := q1p6 qp5 q1dy qyw qwo qn7
def qz9 := 0x34d00d340
abbrev q117 := q1ql &&& qz9
abbrev q6n := q3r qz9 q1qi [1,2,4,6,8,9,5]
def q19g := (1,qz9,q6n,7,q117)
def qz3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c65759551349140d2ca3ce1cc1442480c60816da018 6 i.val)
theorem qse : q1pv 1 qz9 q6n q117 7 := q1qf qz3 qvj
def q1d1 := 0x38038e00e
abbrev q199 := q1ql &&& q1d1
abbrev q6c := q3r q1d1 q1qi [0,2,3,7,8,9,5]
def q1ff := (1,q1d1,q6c,7,q199)
def qzd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e279d71b69961759245030b2895433c88475023868054c13447c0 6 i.val)
theorem qw4 : q1pv 1 q1d1 q6c q199 7 := q1qf qzd qvc
def q12e := 0x3cf00f000
abbrev q10u := q1ql &&& q12e
abbrev q60 := q3r q12e q1qi [2,4,6,7,8,9,5]
def q1e1 := (1,q12e,q60,7,q10u)
def q1b4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e275c5d65544d24502ca2481c614438f34c0c28217de04069b658 6 i.val)
theorem qwp : q1pv 1 q12e q60 q10u 7 := q1qf q1b4 qz0
def q17j := 0x4d30134c0
abbrev q11f := q1ql &&& q17j
abbrev q4s := q3r q17j q1qi [1,2,4,6,7,10,5]
def qzn := (1,q17j,q4s,6,q11f)
def q166 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e181d6da5d65544d244f7de3a22c91c620a1446580dc08134c010 6 i.val)
theorem qqc : q1pv 1 q17j q4s q11f 6 := q1qf q166 qqz
def q1ek := 0x540015555
abbrev q18s := q1ql &&& q1ek
abbrev q85 := q3r q1ek q1qi [0,1,2,6,8,10,5]
def q1ck := (1,q1ek,q85,7,q18s)
def q183 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e17dd71b6996175955134913cd2d024488a1cc1407860ce042808 6 i.val)
theorem quv : q1pv 1 q1ek q85 q18s 7 := q1qf q183 qpp
def q16p := 0x555000555
abbrev q18j := q1ql &&& q16p
abbrev q78 := q3r q16p q1qi [0,1,4,6,8,10,5]
def q1di := (1,q16p,q78,7,q18j)
def q1c6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e17dd6d95d65544d24503dc61a38d3040022c91e27a014304a188 6 i.val)
theorem qs7 : q1pv 1 q16p q78 q18j 7 := q1qf q1c6 qrj
def q1ej := 0x580580596
abbrev q1f1 := q1ql &&& q1ej
abbrev q4y := q3r q1ej q1qi [0,1,3,7,8,10,5]
def q1f8 := (1,q1ej,q4y,7,q1f1)
def q1f0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e179d71b6996175524503ce34c2c98140881857d30470c089610a 6 i.val)
theorem qu7 : q1pv 1 q1ej q4y q1f1 7 := q1qf q1f0 qz0
def q15e := 0x5c00005d7
abbrev q1c9 := q1ql &&& q15e
abbrev q68 := q3r q15e q1qi [0,1,6,7,8,10,5]
def q15c := (1,q15e,q68,7,q1c9)
def q131 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e17417c771b69961759551349140f38488a34c2c07862450c2808 6 i.val)
theorem qvf : q1pv 1 q15e q68 q1c9 7 := q1qf q131 qxe
def q14y := 0x5c05c0017
abbrev q170 := q1ql &&& q14y
abbrev q65 := q3r q14y q1qi [0,3,6,7,8,10,5]
def qz7 := (1,q14y,q65,7,q170)
def q17b (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e175c6da6585d54503ce34c2ca2480440801c67e281e1434d6512 6 i.val)
theorem qr8 : q1pv 1 q14y q65 q170 7 := q1qf q17b qz0
def q14i := 0x5d70005c0
abbrev q1e2 := q1ql &&& q14i
abbrev q5r := q3r q14i q1qi [1,4,6,7,8,10,5]
def q1a5 := (1,q14i,q5r,7,q1e2)
def q15o (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e17597c76d759551349140f38d30b25c88a1440d878608101a808 6 i.val)
theorem qs3 : q1pv 1 q14i q5r q1e2 7 := q1qf q15o qxe
def q15u := 0x640019659
abbrev q12u := q1ql &&& q15u
abbrev q4r := q3r q15u q1qi [0,1,2,6,9,10,5]
def q15w := (1,q15u,q4r,7,q12u)
def q11k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e07dd71b69961759551349138d2e22042901e114324f09e04018c 6 i.val)
theorem qxl : q1pv 1 q15u q4r q12u 7 := q1qf q11k qpp
def q105 := 0x70001c71c
abbrev q143 := q1ql &&& q105
abbrev q7d := q3r q105 q1qi [0,1,2,8,9,10,5]
def qzv := (1,q105,q7d,7,q143)
def q1a0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8df79d71b69961759551349134c2e21c440a1a11433c9060002388 6 i.val)
theorem qrn : q1pv 1 q105 q7d q143 7 := q1qf q1a0 qpp
def qzo := 0x71c01c01c
abbrev q19u := q1ql &&& qzo
abbrev q7v := q3r qzo q1qi [0,2,4,8,9,10,5]
def q11m := (1,qzo,q7v,7,q19u)
def q1b3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8df79d6585d65544d244d31c69b2ca24408320719038f141022821 6 i.val)
theorem qq0 : q1pv 1 qzo q7v q19u 7 := q1qf q1b3 qrj
def q1ed := 0x74000075d
abbrev q1ap := q1ql &&& q1ed
abbrev q7e := q3r q1ed q1qi [0,1,6,8,9,10,5]
def q1a7 := (1,q1ed,q7e,7,q1ap)
def q1b0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8df75c6da6585d65544d24503ce3433040022e11e27a014904a188 6 i.val)
theorem qsy : q1pv 1 q1ed q7e q1ap 7 := q1qf q1b0 qpp
def q1ef := 0x74001d01d
abbrev q18f := q1ql &&& q1ef
abbrev q8n := q3r q1ef q1qi [0,2,6,8,9,10,5]
def q1ea := (1,q1ef,q8n,7,q18f)
def q16f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8df75c6da6585d65544d244d2ca2432040801e11a281e14f05038c 6 i.val)
theorem qxg : q1pv 1 q1ef q8n q18f 7 := q1qf q16f qpp
def q1c2 := 0x74001d740
abbrev q1bq := q1ql &&& q1c2
abbrev q5h := q3r q1c2 q1qi [1,2,6,8,9,10,5]
def q19a := (1,q1c2,q5h,7,q1bq)
def q1b2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8df84f74971b69961759551349134b80e1c814478c0c608189000a 6 i.val)
theorem qtd : q1pv 1 q1c2 q5h q1bq 7 := q1qf q1b2 qvj
def q18b := 0x78001e01e
abbrev q18i := q1ql &&& q18b
abbrev q8c := q3r q18b q1qi [0,2,7,8,9,10,5]
def q12q := (1,q18b,q8c,8,q18i)
def q1fc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8de75c6da6585d65544d244c2ca25038f3481e28217c6144083040 6 i.val)
theorem qty : q1pv 1 q18b q8c q18i 8 := q1qf q1fc qw7
def q18u := 0x780780780
abbrev q16t := q1ql &&& q18u
abbrev q5o := q3r q18u q1qi [1,3,7,8,9,10,5]
def q17o := (1,q18u,q5o,7,q16t)
def q160 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8de85574971b69961749140f38d30b8141881447d30c708189600a 6 i.val)
theorem qyk : q1pv 1 q18u q5o q16t 7 := q1qf q160 qvj
def q1co := 0x8c08e3023
abbrev q13f := q1ql &&& q1co
abbrev q8p := q3r q1co q1qi [0,2,3,6,7,11,5]
def q1dq := (1,q1co,q8p,7,q13f)
def q13e (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8a181d71b69961655440f3974d22ca25134c2071a37de103085040 6 i.val)
theorem qqd : q1pv 1 q1co q8p q13f 7 := q1qf q13e qrj
def q10z := 0x940025965
abbrev q1ex := q1ql &&& q10z
abbrev q8f := q3r q10z q1qi [0,1,2,6,8,11,5]
def q17s := (1,q10z,q8f,7,q1ex)
def q15f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8a18e07de75c6da6585d65544d240f44e34c2892c81c6103142040 6 i.val)
theorem qus : q1pv 1 q10z q8f q1ex 7 := q1qf q15f qvj
def q1bp := 0xac002b02b
abbrev qzk := q1ql &&& q1bp
abbrev q6q := q3r q1bp q1qi [0,2,6,7,9,11,5]
def q1dv := (1,q1bp,q6q,7,qzk)
def q14c (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8a075c6da6585d65544d24118c538b28f8432481cd7c118408c780 6 i.val)
theorem qro : q1pv 1 q1bp q6q qzk 7 := q1qf q14c qrj
def q1bf := 0xac0ac002b
abbrev q1at := q1ql &&& q1bf
abbrev q4u := q3r q1bf q1qi [0,3,6,7,9,11,5]
def q17w := (1,q1bf,q4u,7,q1at)
def q13t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8a075c6da6585944503ce3578c530b2958432481d37c1184092780 6 i.val)
theorem qq5 : q1pv 1 q1bf q4u q1at 7 := q1qf q13t qrj
def q13m := 0xd80036036
abbrev q1cf := q1ql &&& q13m
abbrev q6b := q3r q13m q1qi [0,2,7,8,10,11,5]
def q1df := (1,q13m,q6b,8,q1cf)
def q1e3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x85e75c6da6585d65544d23cc2ca2503913481e28237c60c4085040 6 i.val)
theorem qxk : q1pv 1 q13m q6b q1cf 8 := q1qf q1e3 qw7
def q1d3 := 0xd80036d80
abbrev q19q := q1ql &&& q1d3
abbrev q88 := q3r q1d3 q1qi [1,2,7,8,10,11,5]
def q19h := (1,q1d3,q88,7,q19q)
def q1cg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x85e8d174b71b69961759551348f30980e1881447cd0c708189000a 6 i.val)
theorem qwq : q1pv 1 q1d3 q88 q19q 7 := q1qf q1cg qvj
def qzi := 0x3df7d
abbrev q16y := q1ql &&& qzi
abbrev q57 := q3r qzi q1qi [0,1,6,8,9,10,11,2]
def q10g := (1,qzi,q57,8,q16y)
def q14a : List (Nat × Nat × List Nat × Nat × Nat) := [q1ge,q1ga,q1n5,q1mk,q133]
def qym : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,9,4,11,14,15,17,6,6,6,6,6,0,2,8,3,10,5,12,16,0,0,0,0],rfl⟩
def qmv := (0x8044181102844200e06038100e01038100b0282c1409060181406040180a06000182004050100a04010100004,20)
def qcn := q47 q57 []
def qpf := q7c 0x7d001e2c6002e5549a48a08f200389a400003092c4a04 0x13634c40711634d3107294050cd9231cc00a1001c38c72d62a34ca8a328140703010298a020101c07070280c070331c158a8431d080a8b93624cd8802918074101c3c2bcc0ae802b4002f 9 3 12 5 1 3
def q1cm := qk7 5 17 0x66d0634998e418d2203900af018e38ca9a15c09360b1428cd820521028380e858a8463a231c181508070205e0
def q14t := qf2 qzi 20 (qj0 q57 0xfe000e18000001f004001e000003e001fe00001f 0xd821020844905180000007082482210558822867 20) 7 q1cm
def qmg := qzf qzi q57 7 1 q1cm
def qhh (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d22ca2463484503cc1ce1440c0042 6 i.val)
def q24 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d65544d22ca2463484503cc1ce1440c0042 6 i.val)
def qh9 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffc20ba, 0), (0x1, 2), (0x100, 4), (0xe00, 6), (0x40, 8)], [(0x4, 2), (0x1000, 4), (0x38000, 6), (0x4000, 8)])],qhh,q24)]
def qtl := q1ak qh9
set_option maxHeartbeats 0 in
theorem qv1 : qjx qzi q16y 36 qtl := q3z (by decide +kernel)
def qqt := qeq qzi q16y qym (q3p q16y q14a) 21 qmg qtl qpf qmv q14t
def qko (t : Nat) : Bool := let s := qxy q57 7 1 t; !q69 qcn s.2.2.1 || q19e qzi q16y qym (q3p q16y q14a) s || q1q0 21 qmg qtl qpf 0 t s
set_option maxHeartbeats 0 in
theorem q4w : qr6 0 256 qko = true := by decide +kernel
theorem qpv : qc7 qzi q16y qym (q3p q16y q14a) qcn (q1q0 21 qmg qtl qpf 0) q57 7 1 = true := q4w
set_option maxHeartbeats 0 in
theorem qlr : qr6 0 16 qqt = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qhm : qr6 16 5 qqt = true := by decide +kernel
theorem qhe : qr6 0 21 qqt = true := (@q43 0 16 5 qqt qlr qhm)
theorem qol : qr6 0 21 qqt = true := qhe
theorem qug : q1pa q14a := qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) quo) q1fk) q14v) qz6) q124
set_option maxHeartbeats 0 in
theorem qxr : q1pv 1 qzi q57 q16y 8 := q1p6 qv1 q1d8 qug qpv qol
def q1br := 0x38e00e38e
abbrev q17l := q1ql &&& q1br
abbrev q8k := q3r q1br q1qi [0,1,2,4,7,8,9,5]
def q1cc := (1,q1br,q8k,8,q17l)
def q167 : List (Nat × Nat × List Nat × Nat × Nat) := [q1k8,q1l7,q1ka,q1jl,q1lv]
def qup : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1,7,25,14,9,15,31,32,1,1,1,1,13,2,8,26,3,27,33,13,13,13,13,13],rfl⟩
def qkh := (0x42200d08010201087c1a1f0d864341904064420f0d83c1a0f06838100e010383609040241a070401c1a01,19)
def qcw := q47 q8k []
def qvb := q7c 0x2340088b7c00d1612e546994500102003c800e25b001444c04 0x15934cccd13934d31032640dccd5732958c654028480710034bccd4f01224070b32818070201014040b3341007093341407050281cca46029100742034358d4c33528ca4801e0c0701012443d8e0e68035800b6 9 3 12 5 1 3
def q1bn := qk7 5 17 0x329918cca4d2a0512934980e483d8006900127873018d4266a1334599484cd1203c13292014900a0a03a401c081a08048216c0
def q19z := qf2 q1br 19 (qj0 q8k 0xf800001c6380700f8070700001f80000f00001 0x90801298418c35041854642010614842500020 19) 7 q1bn
def qn1 := qzf q1br q8k 7 1 q1bn
def qgn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e22091de75c69b6585d65544d245038f34c2ca8217c6144083040 6 i.val)
def q37 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e22091de75c69b6585d65544d245038f34c2ca8217c6144083040 6 i.val)
def qff : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xc73ff3c73, 0), (0x4004004, 1), (0x200, 23), (0x80, 24), (0x100, 25)], [(0x8008008, 1), (0x100000000, 23), (0x80000000, 24), (0x200000000, 25)])],qgn,q37)]
def qx4 := q1ak qff
set_option maxHeartbeats 0 in
theorem qsd : qjx q1br q17l 36 qx4 := q3z (by decide +kernel)
def qy1 := qeq q1br q17l qup (q3p q17l q167) 24 qn1 qx4 qvb qkh q19z
def qoe (t : Nat) : Bool := let s := qxy q8k 7 1 t; !q69 qcw s.2.2.1 || q19e q1br q17l qup (q3p q17l q167) s || q1q0 24 qn1 qx4 qvb 0 t s
set_option maxHeartbeats 0 in
theorem q5b : qr6 0 256 qoe = true := by decide +kernel
theorem qpd : qc7 q1br q17l qup (q3p q17l q167) qcw (q1q0 24 qn1 qx4 qvb 0) q8k 7 1 = true := q5b
set_option maxHeartbeats 0 in
theorem qob : qr6 0 16 qy1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qii : qr6 16 8 qy1 = true := by decide +kernel
theorem qec : qr6 0 24 qy1 = true := (@q43 0 16 8 qy1 qob qii)
theorem ql2 : qr6 0 24 qy1 = true := qec
theorem qtt : q1pa q167 := qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q149) q1bw) q1f4) q191) q127
set_option maxHeartbeats 0 in
theorem qxc : q1pv 1 q1br q8k q17l 8 := q1p6 qsd q15p qtt qpd ql2
def q163 := 0x4d30134d3
abbrev q19y := q1ql &&& q163
abbrev q5f := q3r q163 q1qi [0,1,2,4,6,7,10,5]
def q1ar : List (Nat × Nat × List Nat × Nat × Nat) := [qzn,q1mu,q1l3]
def qvz : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,25,4,28,30,31,6,6,6,6,0,12,24,13,10,16,34,0,0,0,0,0],rfl⟩
def qjo := (0x0,0)
def qd6 := q47 q5f []
def qyu := q7c 0x0 0x0 2 1 1 1 1 1
def q18y : Nat → Nat × Nat := fun _ => (0,0)
def q1d4 := qf2 q163 0 (qj0 q5f 0x0 0x0 0) 6 q18y
def ql7 := qzf q163 q5f 6 1 q18y
def qpz := qeq q163 q19y qvz (q3p q19y q1ar) 0 ql7 #[] qyu qjo q1d4
def qkp (t : Nat) : Bool := let s := qxy q5f 6 1 t; !q69 qd6 s.2.2.1 || q19e q163 q19y qvz (q3p q19y q1ar) s || q1q0 0 ql7 #[] qyu 0 t s
set_option maxHeartbeats 0 in
theorem q6s : qr6 0 256 qkp = true := by decide +kernel
theorem qr0 : qc7 q163 q19y qvz (q3p q19y q1ar) qd6 (q1q0 0 ql7 #[] qyu 0) q5f 6 1 = true := q6s
theorem qmq : qr6 0 0 qpz = true := rfl
theorem qx2 : q1pa q1ar := qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q14s) q1dl) qqc
set_option maxHeartbeats 0 in
theorem qtx : q1pv 1 q163 q5f q19y 7 := q1p6 (qm3 (m:=q163) (g:=q19y) (w:=36)) q16d qx2 qr0 qmq
def q1be := 0x555015555
abbrev q16l := q1ql &&& q1be
abbrev q7b := q3r q1be q1qi [0,1,2,4,6,8,10,5]
def q147 := (1,q1be,q7b,8,q16l)
def q19v : List (Nat × Nat × List Nat × Nat × Nat) := [q1ck,q1di]
def qx1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,14,4,28,30,32,6,6,6,6,6,6,0,12,24,2,8,26,10,16,34,0,0,0],rfl⟩
def qlo := (0x0,0)
def q93 := q47 q7b []
def qv8 := q7c 0x0 0x0 2 1 1 1 1 1
def q16h : Nat → Nat × Nat := fun _ => (0,0)
def q17r := qf2 q1be 0 (qj0 q7b 0x0 0x0 0) 7 q16h
def qna := qzf q1be q7b 7 1 q16h
def qpn := qeq q1be q16l qx1 (q3p q16l q19v) 0 qna #[] qv8 qlo q17r
def qov (t : Nat) : Bool := let s := qxy q7b 7 1 t; !q69 q93 s.2.2.1 || q19e q1be q16l qx1 (q3p q16l q19v) s || q1q0 0 qna #[] qv8 0 t s
set_option maxHeartbeats 0 in
theorem q7g : qr6 0 256 qov = true := by decide +kernel
theorem qu2 : qc7 q1be q16l qx1 (q3p q16l q19v) q93 (q1q0 0 qna #[] qv8 0) q7b 7 1 = true := q7g
theorem qng : qr6 0 0 qpn = true := rfl
theorem qxb : q1pa q19v := qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qs7) quv
set_option maxHeartbeats 0 in
theorem qwv : q1pv 1 q1be q7b q16l 8 := q1p6 (qm3 (m:=q1be) (g:=q16l) (w:=36)) q1bk qxb qu2 qng
def q1af := 0x580596596
abbrev q1a6 := q1ql &&& q1af
abbrev q7o := q3r q1af q1qi [0,1,2,3,7,8,10,5]
def q11p := (1,q1af,q7o,8,q1a6)
def q1dd : List (Nat × Nat × List Nat × Nat × Nat) := [q14b,q1f8]
def quy : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1,7,14,20,4,31,32,1,1,1,1,1,13,19,2,8,10,16,22,34,13,13,13,13],rfl⟩
def qjm := (0x0,0)
def q9y := q47 q7o []
def quj := q7c 0x0 0x0 2 1 1 1 1 1
def qzj : Nat → Nat × Nat := fun _ => (0,0)
def qz8 := qf2 q1af 0 (qj0 q7o 0x0 0x0 0) 7 qzj
def qkk := qzf q1af q7o 7 1 qzj
def qst := qeq q1af q1a6 quy (q3p q1a6 q1dd) 0 qkk #[] quj qjm qz8
def qjh (t : Nat) : Bool := let s := qxy q7o 7 1 t; !q69 q9y s.2.2.1 || q19e q1af q1a6 quy (q3p q1a6 q1dd) s || q1q0 0 qkk #[] quj 0 t s
set_option maxHeartbeats 0 in
theorem q80 : qr6 0 256 qjh = true := by decide +kernel
theorem qu4 : qc7 q1af q1a6 quy (q3p q1a6 q1dd) q9y (q1q0 0 qkk #[] quj 0) q7o 7 1 = true := q80
theorem qnd : qr6 0 0 qst = true := rfl
theorem qu1 : q1pa q1dd := qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qu7) qto
set_option maxHeartbeats 0 in
theorem qx8 : q1pv 1 q1af q7o q1a6 8 := q1p6 (qm3 (m:=q1af) (g:=q1a6) (w:=36)) q100 qu1 qu4 qnd
def q1ep := 0x659019659
abbrev q1ai := q1ql &&& q1ep
abbrev q8h := q3r q1ep q1qi [0,1,2,4,6,9,10,5]
def q179 := (1,q1ep,q8h,8,q1ai)
def q118 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8ca8067c975c69865b5d65544d246239e3612d020c1cf144080043 6 i.val)
theorem qqb : q1pv 1 q1ep q8h q1ai 8 := q1qf q118 qwv
def q1cp := 0x68069a69a
abbrev q184 := q1ql &&& q1cp
abbrev q5x := q3r q1cp q1qi [0,1,2,3,7,9,10,5]
def q1db := (1,q1cp,q5x,8,q184)
def q1a1 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8ca8091de75c6da6585d65154d245038f34c2e22217c6144083040 6 i.val)
theorem qwa : q1pv 1 q1cp q5x q184 8 := q1qf q1a1 qx8
def q12d := 0x70071c71c
abbrev q12w := q1ql &&& q12d
abbrev q7m := q3r q12d q1qi [0,1,2,3,8,9,10,5]
def q1b1 := (1,q12d,q7m,8,q12w)
def q187 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8df79d71b6996174d244d30b1c65023a01485433e104958442200a 6 i.val)
theorem qwk : q1pv 1 q12d q7m q12w 8 := q1qf q187 qxr
def q11g := 0xbef02f000
abbrev q1d2 := q1ql &&& q11g
abbrev q6r := q3r q11g q1qi [2,4,6,7,8,9,11,5]
def q12m := (1,q11g,q6r,8,q1d2)
def q10t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x89a70e8175955134902dd2918c921b1cf84615810c78309904d7c0 6 i.val)
theorem qps : q1pv 1 q11g q6r q1d2 8 := q1qf q10t qx8
def q1fa := 0xec003bec0
abbrev qz2 := q1ql &&& q1fa
abbrev q5n := q3r q1fa q1qi [1,2,6,7,9,10,11,5]
def q15g := (1,q1fa,q5n,7,qz2)
def q16j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x82375c2d16df6991cd6175955134a238829016110324f09e04018c 6 i.val)
theorem qs6 : q1pv 1 q1fa q5n qz2 7 := q1qf q16j qtx
def q1cj := 0x5d75d7
abbrev q172 := q1ql &&& q1cj
abbrev q5z := q3r q1cj q1qi [0,1,2,6,7,8,10,3]
def qzl := (1,q1cj,q5z,8,q172)
def q17n : List (Nat × Nat × List Nat × Nat × Nat) := [q156,q181,q14b]
def qy9 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,14,4,20,6,6,6,6,6,6,0,12,13,2,8,10,16,18,19,22,0,0],rfl⟩
def qne := (0x0,0)
def q9w := q47 q5z []
def qrs := q7c 0x0 0x0 2 1 1 1 1 1
def q1ae : Nat → Nat × Nat := fun _ => (0,0)
def q15a := qf2 q1cj 0 (qj0 q5z 0x0 0x0 0) 7 q1ae
def qkr := qzf q1cj q5z 7 1 q1ae
def qth := qeq q1cj q172 qy9 (q3p q172 q17n) 0 qkr #[] qrs qne q15a
def qos (t : Nat) : Bool := let s := qxy q5z 7 1 t; !q69 q9w s.2.2.1 || q19e q1cj q172 qy9 (q3p q172 q17n) s || q1q0 0 qkr #[] qrs 0 t s
set_option maxHeartbeats 0 in
theorem q7z : qr6 0 256 qos = true := by decide +kernel
theorem qvx : qc7 q1cj q172 qy9 (q3p q172 q17n) q9w (q1q0 0 qkr #[] qrs 0) q5z 7 1 = true := q7z
theorem qop : qr6 0 0 qth = true := rfl
theorem qrd : q1pa q17n := qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qto) qrj) qpp
set_option maxHeartbeats 0 in
theorem qqg : q1pv 1 q1cj q5z q172 8 := q1p6 (qm3 (m:=q1cj) (g:=q172) (w:=36)) q1dt qrd qvx qop
def q109 := 0x1d01d75d
abbrev q15b := q1ql &&& q109
abbrev q6f := q3r q109 q1qi [0,1,2,6,8,9,10,4]
def q1bl := (1,q109,q6f,8,q15b)
def q192 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de7595d65544d849c6da4403440c22cc1d03ce14604a248 6 i.val)
theorem qxx : q1pv 1 q109 q6f q15b 8 := q1qf q192 qqg
def q18x := 0x3a03aeba
abbrev q1bg := q1ql &&& q18x
abbrev q5q := q3r q18x q1qi [0,1,2,7,9,10,11,4]
def q1fj := (1,q18x,q5q,8,q1bg)
def q139 : List (Nat × Nat × List Nat × Nat × Nat) := [q1ki,q1ga,q1ge,q1k8,q1nb,q1c0,q1dr,q15i,q120]
def qwx : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1,7,9,15,4,11,17,25,28,1,1,1,13,3,10,16,5,27,29,13,13,13,13,13],rfl⟩
def qnn := (0x3a1c08070141c0e8641a19080441a110e82c140b0681c1407,11)
def qad := q47 q5q []
def qvl := q7c 0x2873100002060078b8400d1590003401 0x9e28501c18103812cb1f501f48133828201c231c2e2a182ab62b962a8e29632bd81e581d401c301310120811002e 9 4 11 4 1 4
def q1ec := qk7 4 15 0x32b103a207e409c81c1050e04c7151b1c40546048408882e0
def q125 := qf2 q18x 11 (qj0 q5q 0xf800f3800001860c007800 0x911221928000a49c882800 11) 7 q1ec
def qo5 := qzf q18x q5q 7 1 q1ec
def qet (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75115a2d85d65544d271010e28c64d0481c66cf0c2240 6 i.val)
def q20 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75115a2d85d65544d271010e28c64d0481c66cf0c2240 6 i.val)
def qgm : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfe5fd51cd, 0), (0x400, 3), (0x2, 8), (0x20010, 11), (0x800, 14), (0x20, 22)], [(0x2000, 3), (0x200, 8), (0x10008000, 11), (0x2000000, 14), (0x8000000, 22)])],qet,q20)]
def qvt := q1ak qgm
set_option maxHeartbeats 0 in
theorem qt3 : qjx q18x q1bg 36 qvt := q3z (by decide +kernel)
def qvi := qeq q18x q1bg qwx (q3p q1bg q139) 13 qo5 qvt qvl qnn q125
def qot (t : Nat) : Bool := let s := qxy q5q 7 1 t; !q69 qad s.2.2.1 || q19e q18x q1bg qwx (q3p q1bg q139) s || q1q0 13 qo5 qvt qvl 0 t s
set_option maxHeartbeats 0 in
theorem q7y : qr6 0 256 qot = true := by decide +kernel
theorem qvn : qc7 q18x q1bg qwx (q3p q1bg q139) qad (q1q0 13 qo5 qvt qvl 0) q5q 7 1 = true := q7y
set_option maxHeartbeats 0 in
theorem qns : qr6 0 13 qvi = true := by decide +kernel
theorem ql5 : qr6 0 13 qvi = true := qns
theorem qrh : q1pa q139 := qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qwl) qqu) qqp) qvc) q14q) q127) q124) qz6) q1eb
set_option maxHeartbeats 0 in
theorem qp4 : q1pv 1 q18x q5q q1bg 8 := q1p6 qt3 q1bh qrh qvn ql5
def q12h := 0x5d70005d7
abbrev q1a8 := q1ql &&& q12h
abbrev q7s := q3r q12h q1qi [0,1,4,6,7,8,10,5]
def q12g := (1,q12h,q7s,8,q1a8)
def q1ei : List (Nat × Nat × List Nat × Nat × Nat) := [q1l3,q1kb,q1mu,q1di,q15c,q1a5]
def qy2 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,25,4,28,30,31,32,6,6,6,0,24,2,8,26,10,34,0,0,0,0,0],rfl⟩
def qm0 := (0x11080342004080441f11078301e11070141c0c06414070401c1006000180401,14)
def q8v := q47 q7s []
def qs5 := q7c 0x1 0xea 2 1 8 1 1 1
def q1eh := qk7 1 9 0x1d4
def q198 := qf2 q12h 14 (qj0 q7s 0xfc000c0e0004390c180e00078001 0x9a026d0603400004891202170003 14) 7 q1eh
def qon := qzf q12h q7s 7 1 q1eh
def qtr := qeq q12h q1a8 qy2 (q3p q1a8 q1ei) 1 qon #[] qs5 qm0 q198
def qkt (t : Nat) : Bool := let s := qxy q7s 7 1 t; !q69 q8v s.2.2.1 || q19e q12h q1a8 qy2 (q3p q1a8 q1ei) s || q1q0 1 qon #[] qs5 0 t s
set_option maxHeartbeats 0 in
theorem q58 : qr6 0 256 qkt = true := by decide +kernel
theorem qsc : qc7 q12h q1a8 qy2 (q3p q1a8 q1ei) q8v (q1q0 1 qon #[] qs5 0) q7s 7 1 = true := q58
set_option maxHeartbeats 0 in
theorem qku : qr6 0 1 qtr = true := by decide +kernel
theorem qml : qr6 0 1 qtr = true := qku
theorem qwj : q1pa q1ei := qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qs3) qvf) qs7) q1dl) q1az) q14s
set_option maxHeartbeats 0 in
theorem qvo : q1pv 1 q12h q7s q1a8 8 := q1p6 (qm3 (m:=q12h) (g:=q1a8) (w:=36)) q1cu qwj qsc qml
def q122 := 0x6db0006db
abbrev q196 := q1ql &&& q122
abbrev q83 := q3r q122 q1qi [0,1,4,6,7,9,10,5]
def q114 := (1,q122,q83,8,q196)
def q174 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8ca8091c675c69b6585d65544d24503ce34c2e22217de144083040 6 i.val)
theorem qwh : q1pv 1 q122 q83 q196 8 := q1qf q174 qvo
def q1et := 0x74001d75d
abbrev q12b := q1ql &&& q1et
abbrev q5d := q3r q1et q1qi [0,1,2,6,8,9,10,5]
def qzg := (1,q1et,q5d,9,q12b)
def qzz : List (Nat × Nat × List Nat × Nat × Nat) := [q1a7,qzv,q19a,q1ck,q1n5,q1ea,q15w,q1cv]
def qtc : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,14,9,15,4,30,32,6,6,6,6,6,0,12,2,8,3,10,16,33,34,0,0,0],rfl⟩
def qjq := (0x11080422004080042011078421e06078001e1083c200f0603c060f0103c200e06038100e010384209050241009018240009060181406040180006110100604010100004,30)
def q8y := q47 q5d []
def qwg := q7c 0xe43b8b41800cc388ae1d82000002a1000a0519620800804f09c10006c2c8800019 0x2f26836c400b18e1d7d30aac501533409b140ca4d02402071c402898e0440a09c6500b034071a0034ca0966800b04027b261318d01e6980c3280502041c0d20e63c0702a043150180d20a68005034019941098d004650180ff6a07f2243f4521f6e90f77007b2103d4421e7090ef800772043b4481d6c90df6006f290374c81b6140bf0805f2002f4401760907f2203b8101bc020be0003f 11 5 12 5 4 5
def q1dw := qk7 5 17 0x1fe0934b98e58cd2a17e06289808480a2217c034c51a034ca1a650a0405820281fc0c54602a381a180d0a0de032819940817c007e0
def q1ds := qf2 q1et 30 (qj0 q5d 0xff000000000000f00f87c03c01e0000f0003c003fe00000007fc0000000f 0xcc804022211084844904810c026422032206440998080200131804462317 30) 8 q1dw
def qo6 := qzf q1et q5d 8 1 q1dw
def qdh (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8d030e7cf75c6da6585d65544d24627a03612ca1881c9144002043 6 i.val)
def q2e (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8d030e7cf75c6da6585d65544d24627a03612ca1881c9144002043 6 i.val)
def qeu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e285e7e075c6da6585d65544d244a2463482d03cc1ce1440c0042 6 i.val)
def q3m (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e285e7e075c6da6585d65544d244a2463482d03cc1ce1440c0042 6 i.val)
def qf6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8d030f7ce75c6da6585d65544d244a1893482e27a11e0144003042 6 i.val)
def q38 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8ca2067c975c6da6585d65544d246281e3612d038c1cf144080043 6 i.val)
def qes (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8ca2067c975c6da6585d65544d246281e3612d038c1cf144080043 6 i.val)
def q2h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8d030f7ce75c6da6585d65544d244a1893482e27a11e0144003042 6 i.val)
def qf0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8ca2097c675c6da6585d65544d245038f34c2e28211de144083040 6 i.val)
def q1q (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8ca2097c675c6da6585d65544d245038f34c2e28211de144083040 6 i.val)
def qdg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8c384f7c975c6da6585d65544d244280e3482c078c1c614489004a 6 i.val)
def q2n (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8c384f7c975c6da6585d65544d244280e3482c078c1c614489004a 6 i.val)
def qdn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8c031e7c675c6da6585d65544d24423a03482c33e11c914442204a 6 i.val)
def q3h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8c220e7e075c6da6585d65544d244324f3612c018c1de144290062 6 i.val)
def qfa (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8c22207ce75c6da6585d65544d244019e34c2c32611cf1442a2050 6 i.val)
def q1g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8c22207ce75c6da6585d65544d244019e34c2c32611cf1442a2050 6 i.val)
def qdv : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0x8bffe2db6, 0), (0x41, 3), (0x8000, 15), (0x14000, 18), (0x1000, 21)], [(0x208, 3), (0x40000000, 15), (0x500000000, 18), (0x200000000, 21)])],qdh,q2e),([([(0xebffe28ba, 0), (0x40000001, 2), (0x100, 4), (0x600, 6), (0x40, 8)], [(0x100000004, 2), (0x1000, 4), (0x18000, 6), (0x4000, 8)])],qeu,q3m),([([(0x8bffe28b2, 0), (0x1, 3), (0x100, 4), (0x200, 5), (0x400, 6), (0x40, 9), (0x4000, 16), (0x8000, 17), (0x10000, 18), (0x1000, 21)], [(0x8, 1), (0x4, 2), (0x40000000, 21), (0x400000000, 24), (0x200000000, 25), (0x100000000, 26)])],qf6,q38),([([(0x8bffe28b2, 0), (0x4, 1), (0x1, 2), (0x200, 21), (0x400, 24), (0x100, 25), (0x40, 26)], [(0x8, 3), (0x1000, 4), (0x4000, 5), (0x10000, 6), (0x8000, 9), (0x40000000, 16), (0x100000000, 17), (0x400000000, 18), (0x200000000, 21)])],qes,q2h),([([(0x8bfff38b3, 0), (0x4004, 1), (0x200, 23), (0x440, 24), (0x100, 25)], [(0x8008, 1), (0x100000000, 23), (0x440000000, 24), (0x200000000, 25)])],qf0,q1q),([([(0xabffe68f2, 0), (0x100, 4), (0x1, 10), (0x4, 14), (0x8000, 17), (0x200, 21), (0x8, 31)], [(0x1000, 4), (0x400, 10), (0x10000, 14), (0x100000000, 17), (0x40000000, 21), (0x400000000, 31)])],qdg,q2n),([([(0x8bffe28b2, 0), (0x4000, 1), (0x40000000, 2), (0x100, 4), (0x8, 7), (0x4, 14), (0x1000, 21), (0x40, 24), (0x1, 34)], [(0x200, 3), (0x8000, 6), (0x400, 10), (0x10000, 13), (0x100000000, 18), (0x200000000, 25), (0x400000000, 32)])],qdn,q3h),([([(0x9bffe3ab2, 0), (0x8, 7), (0x40, 9), (0x4001, 16), (0x100, 25), (0x4, 32)], [(0x400, 7), (0x8000, 9), (0x40010000, 16), (0x200000000, 25), (0x400000000, 32)])],qfa,q1g)]
def qxq := q1ak qdv
set_option maxHeartbeats 0 in
theorem qwn : qjx q1et q12b 36 qxq := q3z (by decide +kernel)
def qui := qeq q1et q12b qtc (q3p q12b qzz) 25 qo6 qxq qwg qjq q1ds
def qn6 (t : Nat) : Bool := let s := qxy q5d 8 1 t; !q69 q8y s.2.2.1 || q19e q1et q12b qtc (q3p q12b qzz) s || q1q0 25 qo6 qxq qwg 0 t s
set_option maxHeartbeats 0 in
theorem q6m : qr6 0 256 qn6 = true := by decide +kernel
theorem qsu : qc7 q1et q12b qtc (q3p q12b qzz) q8y (q1q0 25 qo6 qxq qwg 0) q5d 8 1 = true := q6m
set_option maxHeartbeats 0 in
theorem qmw : qr6 0 16 qui = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qhi : qr6 16 9 qui = true := by decide +kernel
theorem qey : qr6 0 25 qui = true := (@q43 0 16 9 qui qmw qhi)
theorem qkb : qr6 0 25 qui = true := qey
theorem quz : q1pa qzz := qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qvj) qxl) qxg) q14v) quv) qtd) qrn) qsy
set_option maxHeartbeats 0 in
theorem qra : q1pv 1 q1et q5d q12b 9 := q1p6 qwn q12c quz qsu qkb
def q1dc := 0x74074075d
abbrev q1cs := q1ql &&& q1dc
abbrev q84 := q3r q1dc q1qi [0,1,3,6,8,9,10,5]
def q16z := (1,q1dc,q84,9,q1cs)
def q1f9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585d34503ce3565543122ca2481c61440c2040 6 i.val)
theorem qvq : q1pv 1 q1dc q84 q1cs 9 := q1qf q1f9 qra
def q12k := 0x75d00075d
abbrev q14e := q1ql &&& q12k
abbrev q87 := q3r q12k q1qi [0,1,4,6,8,9,10,5]
def q10q := (1,q12k,q87,8,q14e)
def q10d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8df7595d65544d24503db39c61a3433040022e11e27a014904a188 6 i.val)
theorem qv0 : q1pv 1 q12k q87 q14e 8 := q1qf q10d qqg
def q13z := 0x75d01d01d
abbrev q194 := q1ql &&& q13z
abbrev q77 := q3r q13z q1qi [0,2,4,6,8,9,10,5]
def q12r := (1,q13z,q77,8,q194)
def q14d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8df7595d65544d244d2db29c6982432040801e11a281e14f05038c 6 i.val)
theorem qua : q1pv 1 q13z q77 q194 8 := q1qf q14d qqg
def q11r := 0x75d01d740
abbrev q17m := q1ql &&& q11r
abbrev q6z := q3r q11r q1qi [1,2,4,6,8,9,10,5]
def q10p := (1,q11r,q6z,9,q17m)
def q17h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de7595d65544d244d2c71503ce10c0ca24808605c6da018 6 i.val)
theorem qxj : q1pv 1 q11r q6z q17m 9 := q1qf q17h qra
def q16m := 0xac002baeb
abbrev q1fd := q1ql &&& q16m
abbrev q6y := q3r q16m q1qi [0,1,2,6,7,9,11,5]
def q19i := (1,q16m,q6y,8,q1fd)
def q1a4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x88d8011df7517052e36da6585d65544d240e28c20019e10f083261 6 i.val)
theorem qs9 : q1pv 1 q16m q6y q1fd 8 := q1qf q1a4 qvo
def q16i := 0xac0aeb02b
abbrev q175 := q1ql &&& q16i
abbrev q6v := q3r q16i q1qi [0,2,3,6,7,9,11,5]
def q16w := (1,q16i,q6v,8,q175)
def qzu : List (Nat × Nat × List Nat × Nat × Nat) := [q1k0,q1ki,q1lm,q1g2,q1dv,q17w,q11x,q1dq]
def qyr : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1,15,21,17,23,30,31,1,1,1,1,1,0,12,18,13,19,3,5,33,35,0,0,0],rfl⟩
def qnh := (0x1187c261f11878241e0007846170985c24170285c2601018040001,12)
def qb9 := q47 q6v []
def qsh := q7c 0x12388c0400f16900182000024c3001 0xcb1c4828181028104010401c4b1d3812282a1b1f901f10135e2bd31fb31e502b302aa012201108100099 9 4 11 4 1 4
def q1el := qk7 4 15 0xc5620ac58eb81c8024e0a84152811163e404c80808990
def q1ao := qf2 q16i 12 (qj0 q6v 0xf80078000c07380078000007 0xa40a4800242419153400008b 12) 7 q1el
def qlg := qzf q16i q6v 7 1 q1el
def qem (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x4e23607c175c6da6585d64548c55503ce8432ca2481c6484302780 6 i.val)
def q36 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x4e23607c175c6da6585d64548c55503ce8432ca2481c6484302780 6 i.val)
def qg7 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0x5bfd1cfd5, 0), (0x20000, 4), (0x8, 9), (0x20, 13), (0x80000, 16), (0x2000, 20), (0x2, 29)], [(0x200000, 4), (0x1000, 9), (0x40000, 13), (0x800000000, 16), (0x200000000, 20), (0x40000000, 29)])],qem,q36)]
def qr2 := q1ak qg7
set_option maxHeartbeats 0 in
theorem qqv : qjx q16i q175 36 qr2 := q3z (by decide +kernel)
def quq := qeq q16i q175 qyr (q3p q175 qzu) 12 qlg qr2 qsh qnh q1ao
def qkv (t : Nat) : Bool := let s := qxy q6v 7 1 t; !q69 qb9 s.2.2.1 || q19e q16i q175 qyr (q3p q175 qzu) s || q1q0 12 qlg qr2 qsh 0 t s
set_option maxHeartbeats 0 in
theorem q7x : qr6 0 256 qkv = true := by decide +kernel
theorem qww : qc7 q16i q175 qyr (q3p q175 qzu) qb9 (q1q0 12 qlg qr2 qsh 0) q6v 7 1 = true := q7x
set_option maxHeartbeats 0 in
theorem qm4 : qr6 0 12 quq = true := by decide +kernel
theorem qk5 : qr6 0 12 quq = true := qm4
theorem qpj : q1pa qzu := qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qqd) qwz) qq5) qro) q16c) q1bt) q1eb) q10k
set_option maxHeartbeats 0 in
theorem qy5 : q1pv 1 q16i q6v q175 8 := q1p6 qqv q12l qpj qww qk5
def q18m := 0xb40b6db40
abbrev q1du := q1ql &&& q18m
abbrev q4z := q3r q18m q1qi [1,2,3,6,8,9,11,5]
def q19l := (1,q18m,q4z,7,q1du)
def q13p : List (Nat × Nat × List Nat × Nat × Nat) := [q1g3,q1jx,q1ih,q1j0]
def qs0 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,14,20,9,15,21,11,17,23,30,32,6,12,18,8,33,35,12,12,12,12,12,12,12],rfl⟩
def qmj := (0x11880102011878241e1185c2417090501014040241806,10)
def qao := q47 q4z []
def qw8 := q7c 0x1 0x99 2 1 8 1 1 1
def q18z := qk7 1 9 0x132
def qzh := qf2 q18m 10 (qj0 q4z 0xf003000b0c3043c00003 0xa82a0001061645800506 10) 6 q18z
def qme := qzf q18m q4z 6 1 q18z
def qvs := qeq q18m q1du qs0 (q3p q1du q13p) 1 qme #[] qw8 qmj qzh
def qlu (t : Nat) : Bool := let s := qxy q4z 6 1 t; !q69 qao s.2.2.1 || q19e q18m q1du qs0 (q3p q1du q13p) s || q1q0 1 qme #[] qw8 0 t s
set_option maxHeartbeats 0 in
theorem q5v : qr6 0 256 qlu = true := by decide +kernel
theorem qyy : qc7 q18m q1du qs0 (q3p q1du q13p) qao (q1q0 1 qme #[] qw8 0) q4z 6 1 = true := q5v
set_option maxHeartbeats 0 in
theorem qoi : qr6 0 1 qvs = true := by decide +kernel
theorem ql0 : qr6 0 1 qvs = true := qoi
theorem qur : q1pa q13p := qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q16a) q14j) q1bm) q16v
set_option maxHeartbeats 0 in
theorem qx0 : q1pv 1 q18m q4z q1du 7 := q1p6 (qm3 (m:=q18m) (g:=q1du) (w:=36)) q10e qur qyy ql0
def qzs := 0xd40035d75
abbrev q1bv := q1ql &&& qzs
abbrev q52 := q3r qzs q1qi [0,1,2,6,8,10,11,5]
def q18e := (1,qzs,q52,9,q1bv)
def q113 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8628e07de75c6da6585d65544d23d044e34c24a2c81c60c4142040 6 i.val)
theorem qqy : q1pv 1 qzs q52 q1bv 9 := q1qf q113 qra
def q110 := 0x7df7df
abbrev q19k := q1ql &&& q110
abbrev q6w := q3r q110 q1qi [0,1,2,6,7,8,9,10,3]
def q11o := (1,q110,q6w,9,q19k)
def q15h : List (Nat × Nat × List Nat × Nat × Nat) := [q1ac,q1cy,qzl]
def qq4 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,14,9,15,4,20,21,6,6,6,0,12,13,2,8,3,10,16,18,19,22,0],rfl⟩
def qo1 := (0x0,0)
def qbm := q47 q6w []
def qwy := q7c 0x0 0x0 2 1 1 1 1 1
def q13j : Nat → Nat × Nat := fun _ => (0,0)
def q1ab := qf2 q110 0 (qj0 q6w 0x0 0x0 0) 8 q13j
def qok := qzf q110 q6w 8 1 q13j
def qru := qeq q110 q19k qq4 (q3p q19k q15h) 0 qok #[] qwy qo1 q1ab
def qnm (t : Nat) : Bool := let s := qxy q6w 8 1 t; !q69 qbm s.2.2.1 || q19e q110 q19k qq4 (q3p q19k q15h) s || q1q0 0 qok #[] qwy 0 t s
set_option maxHeartbeats 0 in
theorem q51 : qr6 0 256 qnm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2y : qr6 256 256 qnm = true := by decide +kernel
theorem q1x : qr6 0 512 qnm = true := (@q43 0 256 256 qnm q51 q2y)
theorem qqk : qc7 q110 q19k qq4 (q3p q19k q15h) qbm (q1q0 0 qok #[] qwy 0) q6w 8 1 = true := q1x
theorem qn2 : qr6 0 0 qru = true := rfl
theorem qw6 : q1pa q15h := qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qqg) qx3) qw7
set_option maxHeartbeats 0 in
theorem qvy : q1pv 1 q110 q6w q19k 9 := q1p6 (qm3 (m:=q110) (g:=q19k) (w:=36)) q17y qw6 qqk qn2
def q177 := 0xdf7df7
abbrev q11z := q1ql &&& q177
abbrev q5i := q3r q177 q1qi [0,1,2,6,7,8,10,11,3]
def q197 := (1,q177,q5i,9,q11z)
def q18n (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6585565d44d23d044e34c24a2c81c60c4142040 6 i.val)
theorem qti : q1pv 1 q177 q5i q11z 9 := q1qf q18n qvy
def qza := 0x3cf00f3cf
abbrev q11y := q1ql &&& qza
abbrev q6o := q3r qza q1qi [0,1,2,4,6,7,8,9,5]
def q1a9 := (1,qza,q6o,9,q11y)
def q14k : List (Nat × Nat × List Nat × Nat × Nat) := [q1ez,q148,q1ke,q1p4,q1k8,q19g,q1e1,q1oj,q1cc]
def qu8 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,25,14,9,15,30,31,32,6,6,0,12,24,13,2,8,26,3,27,33,0,0],rfl⟩
def qni := (0x10880342004080421f0687c421e0c07834190c0641a190d83c180f0d038180e0403842090d8241a070c0181006,20)
def qbu := q47 q6o []
def qrx := q7c 0x210000c8681 0x159ad8353c8041033204b41663a807040901e6 7 3 11 3 1 3
def q190 := qk7 3 14 0x18e966b40e1c8082020244f30
def q1dx := qf2 qza 20 (qj0 q6o 0xfe00000318e00e019c040600301c00003e00001f00000 0x9401094218610a1084040294243a8a085442002100000 20) 8 q190
def qod := qzf qza q6o 8 1 q190
def qhd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e22091c675c69b6585d65544d245038f34c2ca8217de144083040 6 i.val)
def q2a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e22091c675c69b6585d65544d245038f34c2ca8217de144083040 6 i.val)
def qhf : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xc33ff3c33, 0), (0x4004004, 1), (0x200, 23), (0xc0, 24), (0x100, 25)], [(0x8008008, 1), (0x100000000, 23), (0xc0000000, 24), (0x200000000, 25)])],qhd,q2a)]
def qs1 := q1ak qhf
set_option maxHeartbeats 0 in
theorem qx5 : qjx qza q11y 36 qs1 := q3z (by decide +kernel)
def qwf := qeq qza q11y qu8 (q3p q11y q14k) 7 qod qs1 qrx qni q1dx
def qmm (t : Nat) : Bool := let s := qxy q6o 8 1 t; !q69 qbu s.2.2.1 || q19e qza q11y qu8 (q3p q11y q14k) s || q1q0 7 qod qs1 qrx 0 t s
set_option maxHeartbeats 0 in
theorem q5k : qr6 0 256 qmm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q30 : qr6 256 256 qmm = true := by decide +kernel
theorem q2b : qr6 0 512 qmm = true := (@q43 0 256 256 qmm q5k q30)
theorem qvr : qc7 qza q11y qu8 (q3p q11y q14k) qbu (q1q0 7 qod qs1 qrx 0) q6o 8 1 = true := q2b
set_option maxHeartbeats 0 in
theorem qlh : qr6 0 7 qwf = true := by decide +kernel
theorem qmh : qr6 0 7 qwf = true := qlh
theorem qrv : q1pa q14k := qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qxc) q13x) qwp) qse) q127) qz0) q16b) qrz) qxe
set_option maxHeartbeats 0 in
theorem qq3 : q1pv 1 qza q6o q11y 9 := q1p6 qx5 q135 qrv qvr qmh
def q1e9 := 0x75d01d75d
abbrev q10o := q1ql &&& q1e9
abbrev q6k := q3r q1e9 q1qi [0,1,2,4,6,8,9,10,5]
def q11q := (1,q1e9,q6k,10,q10o)
def q129 : List (Nat × Nat × List Nat × Nat × Nat) := [q11m,q1bl,q1mu,q10q,q1k2,q1nb,q147,q12r,q179,q19g,qzg,q10p]
def qvd : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,14,9,15,4,28,30,32,6,6,6,6,0,12,24,2,8,26,3,27,10,16,33,34],rfl⟩
def qkd := (0x442010880342004080441e10878301e06078441c08070141c0d83c200f0603c340e08038180e0403836090502410090d0183006050180604010100004,27)
def q8u := q47 q6k []
def qpb := q7c 0xc1b29b0091826b006152422b05 0xc634372802c041d6262a31c14050218a13c9b076362863f1007c2009849340ac500c04c949a020106388084c700814091f62c3cd1875830db00176 8 3 12 4 3 3
def q102 := qk7 4 16 0x634c010b028a1f60628863671b60628393440133010202811760
def q1b5 := qf2 q1e9 27 (qj0 q6k 0x7f8000000e000e0038703c00f00078003800e0000003f8000000fc0000007 0x664000088e91108820410c0093101824112212260029b0004081640000007 27) 9 q102
def ql4 := qzf q1e9 q6k 9 1 q102
def qgb (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8d030e7cf75c61a65b5d65544d24627a03612ca1881c9144002043 6 i.val)
def q2s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8d030e7cf75c61a65b5d65544d24627a03612ca1881c9144002043 6 i.val)
def qgz (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e285e7e075c6d865a5d65544d244a2463482d03cc1ce1440c0042 6 i.val)
def q1f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e285e7e075c6d865a5d65544d244a2463482d03cc1ce1440c0042 6 i.val)
def qfu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8d030f7ce75c61b65a5d65544d244a1893482e27a11e0144003042 6 i.val)
def q2c (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8ca2067c975c69865b5d65544d246281e3612d038c1cf144080043 6 i.val)
def qgx (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8ca2067c975c69865b5d65544d246281e3612d038c1cf144080043 6 i.val)
def q1t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8d030f7ce75c61b65a5d65544d244a1893482e27a11e0144003042 6 i.val)
def qgv : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0x8b6fe2db6, 0), (0x1000041, 3), (0x8000, 15), (0x14000, 18), (0x1000, 21)], [(0x8000208, 3), (0x40000000, 15), (0x500000000, 18), (0x200000000, 21)])],qgb,q2s),([([(0xebafe28ba, 0), (0x41000001, 2), (0x100, 4), (0x600, 6), (0x40, 8)], [(0x104000004, 2), (0x1000, 4), (0x18000, 6), (0x4000, 8)])],qgz,q1f),([([(0x8b2fe28b2, 0), (0x1000001, 3), (0x100, 4), (0x200, 5), (0x400, 6), (0x40, 9), (0x4000, 16), (0x8000, 17), (0x10000, 18), (0x1000, 21)], [(0x8000008, 1), (0x4000004, 2), (0x40000000, 21), (0x400000000, 24), (0x200000000, 25), (0x100000000, 26)])],qfu,q2c),([([(0x8b2fe28b2, 0), (0x4000004, 1), (0x1000001, 2), (0x200, 21), (0x400, 24), (0x100, 25), (0x40, 26)], [(0x8000008, 3), (0x1000, 4), (0x4000, 5), (0x10000, 6), (0x8000, 9), (0x40000000, 16), (0x100000000, 17), (0x400000000, 18), (0x200000000, 21)])],qgx,q1t)]
def qtg := q1ak qgv
set_option maxHeartbeats 0 in
theorem qu3 : qjx q1e9 q10o 36 qtg := q3z (by decide +kernel)
def qt6 := qeq q1e9 q10o qvd (q3p q10o q129) 13 ql4 qtg qpb qkd q1b5
def qor (t : Nat) : Bool := let s := qxy q6k 9 1 t; !q69 q8u s.2.2.1 || q19e q1e9 q10o qvd (q3p q10o q129) s || q1q0 13 ql4 qtg qpb 0 t s
set_option maxHeartbeats 0 in
theorem q6x : qr6 0 256 qor = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q21 : qr6 256 256 qor = true := by decide +kernel
theorem q33 : qr6 0 512 qor = true := (@q43 0 256 256 qor q6x q21)
theorem qsl : qc7 q1e9 q10o qvd (q3p q10o q129) q8u (q1q0 13 ql4 qtg qpb 0) q6k 9 1 = true := q33
set_option maxHeartbeats 0 in
theorem qp2 : qr6 0 13 qt6 = true := by decide +kernel
theorem qo0 : qr6 0 13 qt6 = true := qp2
theorem qyg : q1pa q129 := qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qxj) qra) qse) qqb) qua) qwv) q14q) q11d) qv0) q1dl) qxx) qq0
set_option maxHeartbeats 0 in
theorem qqn : q1pv 1 q1e9 q6k q10o 10 := q1p6 qu3 q13b qyg qsl qo0
def q10a := 0x78079e79e
abbrev q13l := q1ql &&& q10a
abbrev q54 := q3r q10a q1qi [0,1,2,3,7,8,9,10,5]
def q1cr := (1,q10a,q54,10,q13l)
def q1b7 : List (Nat × Nat × List Nat × Nat × Nat) := [q173,q1ff,q1cy,q1hv,q1db,q17o,q1b1,q1ft,q11p,q1g5,q12q]
def qxw : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1,7,14,20,9,15,21,4,31,32,1,1,13,19,2,8,3,10,16,22,33,34,13,13],rfl⟩
def qkc := (0x1108042200408004201107c421f0987c041f0b0542615018542c1409850101401050420f0502410090182426070501c10070181c44040b0101404040100604010101a01018040401,32)
def q9f := q47 q54 []
def qqf := q7c 0xa46a049c49579419138c58938728618338217e47867537417316f40006d26946275f35b45a15825715615245024f14e10000004c24930004810004714433d733a0002f42e12b32742520002412222020001f10001d21851621511321210001110f20c30a2000000082053005 0xc5640b00412d035bf0293e01d38011ae0352c0293d01d37011ab035420292b01d3601145c4044640af041410352a0293c01d3501134010aec404264033010adf4cc194c2d340413343201c3d334bb03428010ac6403b028260283dc40ab64024028a6334bbc40a46403b034240283ff4caa94c3e3403c3343a03423010b7640a20401f034a00343402837c4036640a104033034a0934343349fc40b36401f03433028b8f4cb594c38340353349e04c320401e0102c334280282201c2e3342b328270402101c200102e6401f0102601c250342cc402b640a70402401c27640a7028260282501c269342533428c402764024028200282033422c40216401f03430f4c2f94c2d3402a3342904c230281e01cc6f4cc394c46340433349d04d40041b9035390293101d1d0111b32b9902b1601d19013150281934091040140341a33490035130291801f9502a1501215034163341401e936401332811036106400f04097640173288e041120350e0110b02909011080100bc4007010080280893409c40070280cc400a029060118204002010030400201c810410401d010111c1f30d1e3851d3051b300173 12 4 12 7 1 4
def q12f := qk7 7 19 0x680771022320443343ac8108cd208209df4c74680eb101e99a3a03476068e80a4e9a032c406cc80d8cd1919a3402866080c8074efa61e94c3cc80b8d00f6202b6405666878130f620246404926894cd12814240283d8807d900f99a200343e03878044e8f98032b3666860d00c80f983281c668500d0a80f143282606a380d88b200f0401e0223878c062006c40160521b1003c9a080280e022186cc000e81040040380804408b980
def q18q := qf2 q10a 32 (qj0 q54 0xff000000000001f800e1e000f01e00000f001e0700fe0000000100000000fe00000001ff 0xcc010100889089c044212212310644290248100402d81080000000042004cc601122221b 32) 9 q12f
def ql3 := qzf q10a q54 9 1 q12f
def qen (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8ca2091de75c6da6585d65154d245038f34c2e28217c6144083040 6 i.val)
def q2k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8ca2091de75c6da6585d65154d245038f34c2e28217c6144083040 6 i.val)
def qek : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0x87fcf3873, 0), (0x104004, 1), (0x200, 23), (0x480, 24), (0x100, 25)], [(0x208008, 1), (0x100000000, 23), (0x480000000, 24), (0x200000000, 25)])],qen,q2k)]
def qsv := q1ak qek
set_option maxHeartbeats 0 in
theorem qp8 : qjx q10a q13l 36 qsv := q3z (by decide +kernel)
def qy8 := qeq q10a q13l qxw (q3p q13l q1b7) 71 ql3 qsv qqf qkc q18q
def qlz (t : Nat) : Bool := let s := qxy q54 9 1 t; !q69 q9f s.2.2.1 || q19e q10a q13l qxw (q3p q13l q1b7) s || q1q0 71 ql3 qsv qqf 0 t s
set_option maxHeartbeats 0 in
theorem q8o : qr6 0 256 qlz = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1w : qr6 256 256 qlz = true := by decide +kernel
theorem q1b : qr6 0 512 qlz = true := (@q43 0 256 256 qlz q8o q1w)
theorem qyx : qc7 q10a q13l qxw (q3p q13l q1b7) q9f (q1q0 71 ql3 qsv qqf 0) q54 9 1 = true := q1b
set_option maxHeartbeats 0 in
theorem qmy : qr6 0 16 qy8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qhv : qr6 16 16 qy8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qip : qr6 32 16 qy8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qhj : qr6 48 16 qy8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qjc : qr6 64 7 qy8 = true := by decide +kernel
theorem qeh : qr6 0 71 qy8 = true := (@q43 0 32 39 qy8 (@q43 0 16 16 qy8 qmy qhv) (@q43 32 16 23 qy8 qip (@q43 48 16 7 qy8 qhj qjc)))
theorem qoy : qr6 0 71 qy8 = true := qeh
theorem qrk : q1pa q1b7 := qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qty) q164) qx8) q17k) qwk) qyk) qwa) q132) qx3) qw4) qyi
set_option maxHeartbeats 0 in
theorem qt8 : q1pv 1 q10a q54 q13l 10 := q1p6 qp8 q18p qrk qyx qoy
def q18a := 0x9e70279e7
abbrev q151 := q1ql &&& q18a
abbrev q6t := q3r q18a q1qi [0,1,2,4,6,7,8,11,5]
def q1cw := (1,q18a,q6t,9,q151)
def q1fl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8a18e07de71b75a6585d65544d240f44e34c2892c81c6103142040 6 i.val)
theorem qux : q1pv 1 q18a q6t q151 9 := q1qf q1fl qq3
def q1ey := 0xb40b6db6d
abbrev q10x := q1ql &&& q1ey
abbrev q8i := q3r q1ey q1qi [0,1,2,3,6,8,9,11,5]
def q106 := (1,q1ey,q8i,8,q10x)
def q165 : List (Nat × Nat × List Nat × Nat × Nat) := [q1cv,q17s,q19l]
def qsa : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,14,20,9,15,21,11,17,23,30,32,6,0,12,18,2,8,3,5,33,35,0,0,0],rfl⟩
def qly := (0x0,0)
def qbp := q47 q8i []
def qwt := q7c 0x0 0x0 2 1 1 1 1 1
def q1an : Nat → Nat × Nat := fun _ => (0,0)
def q10b := qf2 q1ey 0 (qj0 q8i 0x0 0x0 0) 7 q1an
def qjr := qzf q1ey q8i 7 1 q1an
def quc := qeq q1ey q10x qsa (q3p q10x q165) 0 qjr #[] qwt qly q10b
def qn9 (t : Nat) : Bool := let s := qxy q8i 7 1 t; !q69 qbp s.2.2.1 || q19e q1ey q10x qsa (q3p q10x q165) s || q1q0 0 qjr #[] qwt 0 t s
set_option maxHeartbeats 0 in
theorem q82 : qr6 0 256 qn9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2g : qr6 256 256 qn9 = true := by decide +kernel
theorem q3b : qr6 0 512 qn9 = true := (@q43 0 256 256 qn9 q82 q2g)
theorem qv9 : qc7 q1ey q10x qsa (q3p q10x q165) qbp (q1q0 0 qjr #[] qwt 0) q8i 7 1 = true := q3b
theorem qn4 : qr6 0 0 quc = true := rfl
theorem qyb : q1pa q165 := qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qx0) qus) qvj
set_option maxHeartbeats 0 in
theorem qsx : q1pv 1 q1ey q8i q10x 8 := q1p6 (qm3 (m:=q1ey) (g:=q10x) (w:=36)) q169 qyb qv9 qn4
def q15t := 0xb6d02db6d
abbrev q1e7 := q1ql &&& q15t
abbrev q6h := q3r q15t q1qi [0,1,2,4,6,8,9,11,5]
def q1f3 := (1,q15t,q6h,8,q1e7)
def q17z : List (Nat × Nat × List Nat × Nat × Nat) := [q1lz,q1jx,q1mk,q19g,q17s]
def qt5 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,14,9,15,11,17,30,32,6,6,6,6,0,12,24,2,8,26,3,27,5,29,33,35],rfl⟩
def qk9 := (0x46200d080102011878301e060783a110603c180e04038040e0e82c10090d0181806040180006,17)
def qa7 := q47 q6h []
def qw0 := q7c 0x1901 0x1715e62a4c534ca6d8f182a203b20484088136 8 4 11 3 1 4
def q1c3 := qk7 3 14 0xc56714905440e902249b0
def q10f := qf2 q15t 17 (qj0 q6h 0x1f8000210008438380380f000001f00007e0000 0x1200092100000181b41b054a1402c1081240041 17) 7 q1c3
def qlk := qzf q15t q6h 7 1 q1c3
def qgj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e285e7e075c6d865a5d65544d22d024634844a3cc1ce1440c0042 6 i.val)
def q23 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e285e7e075c6d865a5d65544d22d024634844a3cc1ce1440c0042 6 i.val)
def qgr : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xebafd24ba, 0), (0x41000001, 2), (0x100, 4), (0xa00, 6), (0x40, 8)], [(0x104000004, 2), (0x1000, 4), (0x28000, 6), (0x4000, 8)])],qgj,q23)]
def qws := q1ak qgr
set_option maxHeartbeats 0 in
theorem qsr : qjx q15t q1e7 36 qws := q3z (by decide +kernel)
def qyd := qeq q15t q1e7 qt5 (q3p q1e7 q17z) 6 qlk qws qw0 qk9 q10f
def qnv (t : Nat) : Bool := let s := qxy q6h 7 1 t; !q69 qa7 s.2.2.1 || q19e q15t q1e7 qt5 (q3p q1e7 q17z) s || q1q0 6 qlk qws qw0 0 t s
set_option maxHeartbeats 0 in
theorem q62 : qr6 0 256 qnv = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3c : qr6 256 256 qnv = true := by decide +kernel
theorem q2v : qr6 0 512 qnv = true := (@q43 0 256 256 qnv q62 q3c)
theorem qya : qc7 q15t q1e7 qt5 (q3p q1e7 q17z) qa7 (q1q0 6 qlk qws qw0 0) q6h 7 1 = true := q2v
set_option maxHeartbeats 0 in
theorem qnl : qr6 0 6 qyd = true := by decide +kernel
theorem qmz : qr6 0 6 qyd = true := qnl
theorem qxm : q1pa q17z := qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qus) qse) q1fk) q1bm) q1am
set_option maxHeartbeats 0 in
theorem qy3 : q1pv 1 q15t q6h q1e7 8 := q1p6 qsr qzw qxm qya qmz
def q1ad := 0xf80fbef80
abbrev q1em := q1ql &&& q1ad
abbrev q4x := q3r q1ad q1qi [1,2,3,7,8,9,10,11,5]
def q1f7 := (1,q1ad,q4x,8,q1em)
def q12p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x4de34775f71b6996125cc44b1a35453c91215033880a058140a022 6 i.val)
theorem qxt : q1pv 1 q1ad q4x q1em 8 := q1qf q12p qsx
def q123 := 0xffffff
abbrev q10r := q1ql &&& q123
abbrev q8e := q3r q123 q1qi [0,1,2,6,7,8,9,10,11,3]
def q18d := (1,q123,q8e,10,q10r)
def q15d : List (Nat × Nat × List Nat × Nat × Nat) := [q1o4,q173,q1c0,q10g,q1g3,q1ac,q1cy,q1p4,q11o,q197]
def qrg : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,14,9,15,4,11,17,20,21,23,0,12,13,2,8,3,10,16,5,18,19,22],rfl⟩
def qkl := (0x2c170985c24170b0502614090501014010380a0b0502410090681c1407060181406040180a060b0100a04068041001028040001,23)
def q9t := q47 q8e []
def qrw := q7c 0x16804a0001d0000a8601 0x201c182480d04091b29282631004142435383a407020980bb 7 3 10 4 1 3
def q1cd := qk7 4 14 0xd44348074729504d41c1100828204c4bb0
def q153 := qf2 q123 23 (qj0 q8e 0x3f800070400000006000c0007c000000c0f00078002000003fe000003f 0x3f0010004052904a400000000c84224080824040200282009ac200c053 23) 9 q1cd
def qnf := qzf q123 q8e 9 1 q1cd
def qxh := qeq q123 q10r qrg (q3p q10r q15d) 10 qnf #[] qrw qkl q153
def qo9 (t : Nat) : Bool := let s := qxy q8e 9 1 t; !q69 q9t s.2.2.1 || q19e q123 q10r qrg (q3p q10r q15d) s || q1q0 10 qnf #[] qrw 0 t s
set_option maxHeartbeats 0 in
theorem q64 : qr6 0 256 qo9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2d : qr6 256 256 qo9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1d : qr6 512 256 qo9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1s : qr6 768 256 qo9 = true := by decide +kernel
theorem q3e : qr6 0 1024 qo9 = true := (@q43 0 512 512 qo9 (@q43 0 256 256 qo9 q64 q2d) (@q43 512 256 256 qo9 q1d q1s))
theorem qtz : qc7 q123 q10r qrg (q3p q10r q15d) q9t (q1q0 10 qnf #[] qrw 0) q8e 9 1 = true := q3e
set_option maxHeartbeats 0 in
theorem qm7 : qr6 0 10 qxh = true := by decide +kernel
theorem qny : qr6 0 10 qxh = true := qm7
theorem qyz : q1pa q15d := qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qti) qvy) qz0) qx3) qw7) q16v) qxr) qvc) qyi) q11s
set_option maxHeartbeats 0 in
theorem qrc : q1pv 1 q123 q8e q10r 10 := q1p6 (qm3 (m:=q123) (g:=q10r) (w:=36)) q1ee qyz qtz qny
def q19t := 0xfc003ffff
abbrev q1e5 := q1ql &&& q19t
abbrev q59 := q3r q19t q1qi [0,1,2,6,7,8,9,10,11,5]
def q15k := (1,q19t,q59,11,q1e5)
def qzr : List (Nat × Nat × List Nat × Nat × Nat) := [q1ho,q1lz,q1g2,q19i,q1ga,q1df,q1ki,q1ac,q19h,q15g,qzg,q18e,q1a7,q15w,q1ea,q1lx,q1jj]
def qs8 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,14,9,15,4,11,17,30,31,32,0,12,13,2,8,3,10,16,5,33,34,35],rfl⟩
def qoh := (0x46201108020200408004201187c441f0687c141f11878441e06078141e000784611060440a110803c1a0f06838180e04038040e1182c100b0282c14090681c1806040180006110102004050100604068041001018040001,39)
def q8w := q47 q59 []
def qp7 := q7c 0x1416a00cf126eb3619a880026292a70004a4648b2228f9c7480011c100046c63071718b0800224910200043c4000000870c29212308100041880000008214011fa60007d90001f24f810000000000f530003d05dcce3b701b7c5ba4dc1000364db02d71000350da62000690b40996a000650b1918a2c416112f18000ba25c12dc40000005928001622b010002bc55860005510001522a7251a28854049b500026492e40004a9000128292248880011c6000468a305144864421204cf6c7833b89d48e820003989c84d8c6b10001a84d0400033897a40000002d99558a8252228112d494246400011088264011e98e140000000000d4c6283011710b445642920000a044a62050f107443461910b9058400015109903d00b4005 0x1546414f8c792e041498101180294200a1020285549614c334510ca100028520ca14231c4e81351601d3f80714a3343e80714a31e4e0105140113e00414e62a530cd5483344d81352c035448074f601c4d010544335508cd13204d4a80d520034478100f40284fc9611c0403c80a1383284d0c71383344d0cd13a6404d8cd1323284400a10e01c4bc9612c3344a8ca10c0284918d91e012493d311ef4c49bd31226364800711c01244010114328450cd10e034443d310e02846496116640448cd10c0404198d5023353d004906f4c3f00a102f4c3e80a0f801c3f0ca4fa0293e00a0f4f4c423d3104635400cd4fe3343d80a0f201255c9615264154190146334500ca13c31e4c0165280414681010a0293c00a0ea3343800a0ce010370070ea34c3680a0e431c390d00de029360044dc028358040de31e370100d401e3580a0d6010360c70d4034399904e231e380104da02934807cce04c3b0d34e83353400a0cc0122e00d0b60283000d0a601c320d0cc634231010cbe0352d00d0a401d300108a201c2fbd30a001c2c8ca0ba9372c0ca8b80372d80d8ac02b2c98d8b0c402b3d30b4c402b8ca8aa02b298108a203428b100a4f4c2800d0c2f4c2f00d4a8034278074820102500d08e01c268d08980432480d48c01d2000709404222807092f4c2200708e0422280d08ac40233d30880341f8ca0843371f0ca4820361f8cd87cc402031007a32925bd30900352180747801c1a8cd050328188ca04e31c10007060328130c70720370a00d43e01d0500446c335190cd05e31d170c706c62a168ca86631c198ca83c0101a18ac6431e1880ac260291580783a011170cd05c31c1798a05a3401580d06e62a1a8cd460334160cac460351500a83801d0c0048240111380ac2202904804450335130cd0440350400742e0120800442c010098cd03601c088cd00e01c0a190046334110ca0340280300403c01c0e8ca01231c1000d81e0340f00a81c0280e8cd0360340680401c028078cd0360280380703e6400e0cd0103280d01001801c0c00d02e0280b004026328088c701e01c0280401c010098cd01a01c020040223340180701c01c0200401c028078cd01a02801807028640090cd0203280600a004010048c700a0340200a0123340380d0060100200a00a334038070080100200a00a33401807014640040ca00c040010070746411c190052334128ca04831e108104320290a80781601d008044ee2bf328af89c2bd1d8aec000bf 13 4 13 8 1 4
def q12a := qk7 8 21 0x92c3c4962a8c82f064078315520cd69063d4a334a419a3c0cd684669423287892c4f8c79e0c81323349c19a4c8cd268651320597892c4a8cd2546512a041787a6473d3248c6d1c01c8e7a647804a38080f125886320430cd2286690cf4c8701443810218052f0f4c797a64198d5e5e99023357919a3c8ca5f0052f80287c0143cbd31e8024f20287815f800d3598698ea33566320b48d01c863cd20416918f370101b8052d231c6a0083580d1a803ed2028660263380499857c00343621a131010d89e989e042607a62f80d53d26eb60375b01b2db10154c6cb2c40581952abd3158056aa0344f02129bd3141880a20345000ea78af400684980434c7a61e010929e98920353c02123bd31118808a0344400e9e0cdd0406c82c403d19b1fb100f86527a01c3c15d8019040406e72640013151518a8d866a5462b31195198c78c4056623342a314168c70b86805a32b2a01a1580a8a86680233526015938cd0986500231e0119a110ca08808202036203200d00a8786683a3341a0140d81006805202034160140b00405803c026400c19a098cd030668223280c19a0680a0380501a0280c00e80990008668123280200e03810008668060280400e01807008022020bf00
def q19c := qf2 q19t 39 (qj0 q59 0x3fff0000000001c0e00000000001e00000c04003e0007800003c000080f007c000e000007fc0000000007f8000000000ff 0x3198804040422140a00062a84021c0000000004860001a10200801808080015080a024222f031204220129120402412113 39) 10 q12a
def qli := qzf q19t q59 10 1 q12a
def qtm := qeq q19t q1e5 qs8 (q3p q1e5 qzr) 172 qli #[] qp7 qoh q19c
def qlc (t : Nat) : Bool := let s := qxy q59 10 1 t; !q69 q8w s.2.2.1 || q19e q19t q1e5 qs8 (q3p q1e5 qzr) s || q1q0 172 qli #[] qp7 0 t s
set_option maxHeartbeats 0 in
theorem q7w : qr6 0 256 qlc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q35 : qr6 256 256 qlc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2t : qr6 512 256 qlc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1k : qr6 768 256 qlc = true := by decide +kernel
theorem q1c : qr6 0 1024 qlc = true := (@q43 0 512 512 qlc (@q43 0 256 256 qlc q7w q35) (@q43 512 256 256 qlc q2t q1k))
theorem qtv : qc7 q19t q1e5 qs8 (q3p q1e5 qzr) q8w (q1q0 172 qli #[] qp7 0) q59 10 1 = true := q1c
set_option maxHeartbeats 0 in
theorem qoz : qr6 0 16 qtm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qir : qr6 16 16 qtm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qjb : qr6 32 16 qtm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qi9 : qr6 48 16 qtm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qi8 : qr6 64 16 qtm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qia : qr6 80 16 qtm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qiz : qr6 96 16 qtm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qev : qr6 112 16 qtm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qei : qr6 128 16 qtm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfy : qr6 144 16 qtm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qf5 : qr6 160 12 qtm = true := by decide +kernel
theorem qdk : qr6 0 172 qtm = true := (@q43 0 80 92 qtm (@q43 0 32 48 qtm (@q43 0 16 16 qtm qoz qir) (@q43 32 16 32 qtm qjb (@q43 48 16 16 qtm qi9 qi8))) (@q43 80 48 44 qtm (@q43 80 16 32 qtm qia (@q43 96 16 16 qtm qiz qev)) (@q43 128 16 28 qtm qei (@q43 144 16 12 qtm qfy qf5))))
theorem qmt : qr6 0 172 qtm = true := qdk
theorem qsz : q1pa qzr := qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) q17c) q14r) qxg) qxl) qsy) qqy) qra) qs6) qwq) qw7) q1eb) qxk) qz6) qs9) q16c) q1am) q16n
set_option maxHeartbeats 0 in
theorem qv4 : q1pv 1 q19t q59 q1e5 11 := q1p6 (qm3 (m:=q19t) (g:=q1e5) (w:=36)) q1ev qsz qtv qmt
def q1de := 0xfc0fc0fff
abbrev q15j := q1ql &&& q1de
abbrev q61 := q3r q1de q1qi [0,1,3,6,7,8,9,10,11,5]
def q14n := (1,q1de,q61,11,q15j)
def q12z (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6584503ce34c5d65544d22ca2481c61440c2040 6 i.val)
theorem qte : q1pv 1 q1de q61 q15j 11 := q1qf q12z qv4
def q1ba := 0xfff03f03f
abbrev q185 := q1ql &&& q1ba
abbrev q70 := q3r q1ba q1qi [0,2,4,6,7,8,9,10,11,5]
def q171 := (1,q1ba,q70,10,q185)
def q1fe : List (Nat × Nat × List Nat × Nat × Nat) := [q1ki,q1dv,q12q,q1df,q12r,q12m]
def qr3 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1,25,14,15,4,28,17,30,31,32,1,1,0,12,24,13,2,26,3,27,16,5,29,33],rfl⟩
def qm6 := (0x462011080342008080461f1107c1a1f11878441e0c078181e0e870201c0e86434190c064201106844181106038040e110101a01,23)
def qca := q47 q70 []
def qsg := q7c 0x7b006a00615200000000340d01 0x1406a80342814ab100805089341814880a0b884404218208810178849043382118104205202ba 8 3 12 4 1 3
def q1b8 := qk7 4 16 0xc421c40a0431934804210411c42204220412040202912ba0
def q195 := qf2 q1ba 23 (qj0 q70 0x3ff800000070001804000003c000607038101e000003e000003e000003 0x336001448a005488840000008008201002100613040ae0048a3c800004 23) 9 q1b8
def qk0 := qzf q1ba q70 9 1 q1b8
def qy4 := qeq q1ba q185 qr3 (q3p q185 q1fe) 12 qk0 #[] qsg qm6 q195
def qk8 (t : Nat) : Bool := let s := qxy q70 9 1 t; !q69 qca s.2.2.1 || q19e q1ba q185 qr3 (q3p q185 q1fe) s || q1q0 12 qk0 #[] qsg 0 t s
set_option maxHeartbeats 0 in
theorem q7f : qr6 0 256 qk8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q29 : qr6 256 256 qk8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q31 : qr6 512 256 qk8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1v : qr6 768 256 qk8 = true := by decide +kernel
theorem q1u : qr6 0 1024 qk8 = true := (@q43 0 512 512 qk8 (@q43 0 256 256 qk8 q7f q29) (@q43 512 256 256 qk8 q31 q1v))
theorem qxa : qc7 q1ba q185 qr3 (q3p q185 q1fe) qca (q1q0 12 qk0 #[] qsg 0) q70 9 1 = true := q1u
set_option maxHeartbeats 0 in
theorem qmr : qr6 0 12 qy4 = true := by decide +kernel
theorem qlp : qr6 0 12 qy4 = true := qmr
theorem qpw : q1pa q1fe := qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qps) qua) qxk) qty) qro) q1eb
set_option maxHeartbeats 0 in
theorem qwb : q1pv 1 q1ba q70 q185 10 := q1p6 (qm3 (m:=q1ba) (g:=q185) (w:=36)) q17q qpw qxa qlp
def q161 := 0xfff03ffc0
abbrev q1aq := q1ql &&& q161
abbrev q6p := q3r q161 q1qi [1,2,4,6,7,8,9,10,11,5]
def q18r := (1,q161,q6p,11,q1aq)
def q12n (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de5d65544d21440c20404503ce34c2ca2481c675c6da658 6 i.val)
theorem qw5 : q1pv 1 q161 q6p q1aq 11 := q1qf q12n qv4
def q1bu := 0x7c07df7df
abbrev q111 := q1ql &&& q1bu
abbrev q7p := q3r q1bu q1qi [0,1,2,3,6,7,8,9,10,5]
def q13q := (1,q1bu,q7p,11,q111)
def qz5 : List (Nat × Nat × List Nat × Nat × Nat) := [q1g3,q1nu,q11x,q19a,qzl,qzg,q16z,q11o,q1lx,q173,qz7,q1db,q11p,q12q,q1kv,q1cr]
def qpx : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,14,20,9,15,21,4,30,31,32,0,12,18,13,19,2,8,3,10,16,22,33],rfl⟩
def qo7 := (0x442010880102001080441f1087c261f11078421e090782c150905406150985024140405004141083c06091081c2607050181006110102c04050100004098041001018040001,31)
def qb2 := q47 q7p []
def qsm := q7c 0x2be00a8802770e003cdc4c4002ad428b3d1c400692d0f01c01 0x558df33364cc7b1037a00d5101f20075334045932a04c38071464048caa9041400ac7029340768640380a830288d90030289e530d334300d0201020ca0a0421410040342190250400c0705640940a0401c10cd056400c0a0994c1ccd0604c080a2f94c3ccd2104dac0d4b0290404403e3 9 3 12 5 1 3
def q121 := qk7 5 17 0x18deac81034099954193220570334081538cd18068c02908212a5304c8083341026099006668402818140804427c60
def q1ce := qf2 q1bu 31 (qj0 q7p 0x3ff00000000000f000386001e00f0000380060780e00300003f8000000080000000f80000000ff 0x33601440449002e044887004600304100810204002900110276089000000000800419208045013 31) 10 q121
def qmb := qzf q1bu q7p 10 1 q121
def qg0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8ca2091c675c6da6585d65154d245038f34c2e28217de144083040 6 i.val)
def q3f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8ca2091c675c6da6585d65154d245038f34c2e28217de144083040 6 i.val)
def qg6 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0x83fcf3833, 0), (0x104004, 1), (0x200, 23), (0x4c0, 24), (0x100, 25)], [(0x208008, 1), (0x100000000, 23), (0x4c0000000, 24), (0x200000000, 25)])],qg0,q3f)]
def qt0 := q1ak qg6
set_option maxHeartbeats 0 in
theorem qy6 : qjx q1bu q111 36 qt0 := q3z (by decide +kernel)
def qxn := qeq q1bu q111 qpx (q3p q111 qz5) 22 qmb qt0 qsm qo7 q1ce
def qln (t : Nat) : Bool := let s := qxy q7p 10 1 t; !q69 qb2 s.2.2.1 || q19e q1bu q111 qpx (q3p q111 qz5) s || q1q0 22 qmb qt0 qsm 0 t s
set_option maxHeartbeats 0 in
theorem q53 : qr6 0 256 qln = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2u : qr6 256 256 qln = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1r : qr6 512 256 qln = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3j : qr6 768 256 qln = true := by decide +kernel
theorem q1y : qr6 0 1024 qln = true := (@q43 0 512 512 qln (@q43 0 256 256 qln q53 q2u) (@q43 512 256 256 qln q1r q3j))
theorem qri : qc7 q1bu q111 qpx (q3p q111 qz5) qb2 (q1q0 22 qmb qt0 qsm 0) q7p 10 1 = true := q1y
set_option maxHeartbeats 0 in
theorem qnq : qr6 0 16 qxn = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qib : qr6 16 6 qxn = true := by decide +kernel
theorem qe6 : qr6 0 22 qxn = true := (@q43 0 16 6 qxn qnq qib)
theorem qou : qr6 0 22 qxn = true := qe6
theorem qva : q1pa qz5 := qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qt8) q1a2) qty) qx8) qwa) qr8) qyi) q14r) qvy) qvq) qra) qqg) qtd) qwz) q14x) q16v
set_option maxHeartbeats 0 in
theorem qph : q1pv 1 q1bu q7p q111 11 := q1p6 qy6 q10w qva qri qou
def q13c := 0x7df01f7df
abbrev q1eq := q1ql &&& q13c
abbrev q8j := q3r q13c q1qi [0,1,2,4,6,7,8,9,10,5]
def q1d5 := (1,q13c,q8j,11,q1eq)
def q1dk : List (Nat × Nat × List Nat × Nat × Nat) := [q1ac,q12q,q12g,q114,q1a9,q10p,q147,q179,q1jj,q11q]
def que : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,25,14,9,15,4,28,30,31,32,0,12,24,13,2,8,26,3,27,10,16,33],rfl⟩
def qn5 := (0x44201088034200408004201107c421f0687c441e10878301e11070361c08070141c0c064360f0683c060f0d0381a0e06038100e0103836090501c10070c0181406000182004000100601010040001,35)
def qa9 := q47 q8j []
def qso := q7c 0x7c065200d242 0x46412840381e2b1c3628204c13350b1c1bd703d6 6 2 11 4 1 2
def q1d7 := qk7 4 15 0x641703cf8a118e284c47ae0cd498e0bd60
def q13a := qf2 q13c 35 (qj0 q8j 0x3ff800000000f000180000e0801f0003e0001c0401838070000e0001f000000001fe000000003f000000001f 0x31b400000424b002504248a0808700026408040120000010820a9202990900020898040400809a004001082f 35) 10 q1d7
def qkj := qzf q13c q8j 10 1 q1d7
def qr7 := qeq q13c q1eq que (q3p q1eq q1dk) 9 qkj #[] qso qn5 q13a
def qld (t : Nat) : Bool := let s := qxy q8j 10 1 t; !q69 qa9 s.2.2.1 || q19e q13c q1eq que (q3p q1eq q1dk) s || q1q0 9 qkj #[] qso 0 t s
set_option maxHeartbeats 0 in
theorem q71 : qr6 0 256 qld = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3g : qr6 256 256 qld = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1i : qr6 512 256 qld = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2z : qr6 768 256 qld = true := by decide +kernel
theorem q2f : qr6 0 1024 qld = true := (@q43 0 512 512 qld (@q43 0 256 256 qld q71 q3g) (@q43 512 256 256 qld q1i q2z))
theorem qpu : qc7 q13c q1eq que (q3p q1eq q1dk) qa9 (q1q0 9 qkj #[] qso 0) q8j 10 1 = true := q2f
set_option maxHeartbeats 0 in
theorem qkg : qr6 0 9 qr7 = true := by decide +kernel
theorem qjd : qr6 0 9 qr7 = true := qkg
theorem qsn : q1pa q1dk := qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qqn) q17c) qqb) qwv) qxj) qq3) qwh) qvo) qty) qw7
set_option maxHeartbeats 0 in
theorem qpl : q1pv 1 q13c q8j q1eq 11 := q1p6 (qm3 (m:=q13c) (g:=q1eq) (w:=36)) q1cq qsn qpu qjd
def q11u := 0xbef02fbef
abbrev q1cl := q1ql &&& q11u
abbrev q7q := q3r q11u q1qi [0,1,2,4,6,7,8,9,11,5]
def q1dm := (1,q11u,q7q,10,q1cl)
def q14z : List (Nat × Nat × List Nat × Nat × Nat) := [q1lz,q1ho,q1cc,q19i,q1f3,q12m,q1p4,q1ih,q1a9,q1cw]
def qub : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,25,14,9,15,11,17,30,31,32,0,12,24,13,2,8,26,3,27,5,29,33],rfl⟩
def qjg := (0x46200d08010201187c1a1f11878301e060783a190d064301906844181106038100e01038460b0e82c10090681c1806000181a01,23)
def q9s := q47 q7q []
def qqq := q7c 0xdcf52c16f1b86d1a5000a06719480000000815f1001d270400000005d561001514c8b8000000008305c01 0x3acd0882808040c83420070e33536cd078280604810101a070602816070eb4238d04db40140a0c8342ac70a31e26c70ab3628cd49b341c0a448111a0a06029160a040101cc786836180d458340e0784028100404b1c0e0d0be372d8d4931e220dc80361e0d450290c07c204206104104040d0cfb423cd04d335301082828020480276 10 4 11 6 1 4
def q1f2 := qk7 6 17 0xd0c16840b4105a136d05b680db35041a321081c6e3635199b26cd536689b1e181b8c0d8606a331e2c1b160d4b0685829198e0e0408068381f181402108208210400809029d80
def q15z := qf2 q11u 23 (qj0 q7q 0x3fc000000c60000021c00e006380483800600e000003e000003f000001 0x2500204a4060000000c086402040481960642e04012383480088000082 23) 9 q1f2
def qjt := qzf q11u q7q 9 1 q1f2
def qys := qeq q11u q1cl qub (q3p q1cl q14z) 33 qjt #[] qqq qjg q15z
def qkm (t : Nat) : Bool := let s := qxy q7q 9 1 t; !q69 q9s s.2.2.1 || q19e q11u q1cl qub (q3p q1cl q14z) s || q1q0 33 qjt #[] qqq 0 t s
set_option maxHeartbeats 0 in
theorem q7h : qr6 0 256 qkm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q28 : qr6 256 256 qkm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1h : qr6 512 256 qkm = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q22 : qr6 768 256 qkm = true := by decide +kernel
theorem q1p : qr6 0 1024 qkm = true := (@q43 0 512 512 qkm (@q43 0 256 256 qkm q7h q28) (@q43 512 256 256 qkm q1h q22))
theorem qp3 : qc7 q11u q1cl qub (q3p q1cl q14z) q9s (q1q0 33 qjt #[] qqq 0) q7q 9 1 = true := q1p
set_option maxHeartbeats 0 in
theorem qm1 : qr6 0 16 qys = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qio : qr6 16 16 qys = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qiu : qr6 32 1 qys = true := by decide +kernel
theorem qgt : qr6 0 33 qys = true := (@q43 0 16 17 qys qm1 (@q43 16 16 1 qys qio qiu))
theorem qnk : qr6 0 33 qys = true := qgt
theorem qsi : q1pa q14z := qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qux) qq3) q14j) qz0) qps) qy3) qs9) qxc) q16n) q1am
set_option maxHeartbeats 0 in
theorem qxd : q1pv 1 q11u q7q q1cl 10 := q1p6 (qm3 (m:=q11u) (g:=q1cl) (w:=36)) q16q qsi qp3 qnk
def q140 := 0xdc0df7df7
abbrev q104 := q1ql &&& q140
abbrev q66 := q3r q140 q1qi [0,1,2,3,6,7,8,10,11,5]
def q1e0 := (1,q140,q66,11,q104)
def q159 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8628e07de75c6da6585565d44d23d044e34c24a2c81c60c4142040 6 i.val)
theorem qr4 : q1pv 1 q140 q66 q104 11 := q1qf q159 qph
def q17f := 0xdf7037df7
abbrev qzm := q1ql &&& q17f
abbrev q7r := q3r q17f q1qi [0,1,2,4,6,7,8,10,11,5]
def q1dh := (1,q17f,q7r,11,qzm)
def q15r (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8628e07de6dc75a6585d65544d23d044e34c24a2c81c60c4142040 6 i.val)
theorem qvw : q1pv 1 q17f q7r qzm 11 := q1qf q15r qpl
def q1aw := 0xf40f7df7d
abbrev q1dj := q1ql &&& q1aw
abbrev q7u := q3r q1aw q1qi [0,1,2,3,6,8,9,10,11,5]
def qze := (1,q1aw,q7u,10,q1dj)
def q10n : List (Nat × Nat × List Nat × Nat × Nat) := [q1ge,q1g3,q19l,q106,q10g,q1bj,q1ea,q15w,q1b1,qzg,q16z,q18e]
def qqi : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,14,20,9,15,21,4,11,17,23,30,32,0,12,18,2,8,3,10,16,22,5,33,34],rfl⟩
def qkx := (0x462011080102001080461e11078241e0107846170b05c24170285c241404050040e0282c1409040241806040182c04018100404,23)
def q98 := q47 q7u []
def qu6 := q7c 0x89570049004100391c0a01 0x14051362b49959cc7ca63b702ba8150c04cf88059341e20224d0c63e431d1009c7100203802b3 8 3 12 4 1 3
def q11i := qk7 4 16 0x28a32b99342c40731f2934531d2c403013201c12b30
def q10j := qf2 q1aw 23 (qj0 q7u 0x3fc00000788000000e000183c038007801800fc000004000007c000007 0x332000444880444088000008c419481141002680800004080134088983 23) 9 q11i
def qm5 := qzf q1aw q7u 9 1 q11i
def qhg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x4803067de75c6da6585c544b4e35433c93615023881e058440a062 6 i.val)
def q39 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x4803067de75c6da6585c544b4e35433c93615023881e058440a062 6 i.val)
def qej : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xff88a192, 0), (0x20000, 4), (0x200, 5), (0x4, 8), (0x800, 9), (0x8, 13), (0x40020, 17), (0x1000, 21), (0x40, 26), (0x1, 34)], [(0x200000, 4), (0x4000, 5), (0x400, 8), (0x100000, 9), (0x10000, 13), (0x800400000, 17), (0x200000000, 21), (0x100000000, 26), (0x400000000, 34)])],qhg,q39)]
def qqo := q1ak qej
set_option maxHeartbeats 0 in
theorem qyq : qjx q1aw q1dj 36 qqo := q3z (by decide +kernel)
def qwu := qeq q1aw q1dj qqi (q3p q1dj q10n) 11 qm5 qqo qu6 qkx q10j
def qp0 (t : Nat) : Bool := let s := qxy q7u 9 1 t; !q69 q98 s.2.2.1 || q19e q1aw q1dj qqi (q3p q1dj q10n) s || q1q0 11 qm5 qqo qu6 0 t s
set_option maxHeartbeats 0 in
theorem q8l : qr6 0 256 qp0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q32 : qr6 256 256 qp0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3a : qr6 512 256 qp0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1e : qr6 768 256 qp0 = true := by decide +kernel
theorem q2w : qr6 0 1024 qp0 = true := (@q43 0 512 512 qp0 (@q43 0 256 256 qp0 q8l q32) (@q43 512 256 256 qp0 q3a q1e))
theorem qpk : qc7 q1aw q1dj qqi (q3p q1dj q10n) q98 (q1q0 11 qm5 qqo qu6 0) q7u 9 1 = true := q2w
set_option maxHeartbeats 0 in
theorem qom : qr6 0 11 qwu = true := by decide +kernel
theorem qls : qr6 0 11 qwu = true := qom
theorem qr5 : q1pa q10n := qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qqy) qvq) qra) qwk) qxl) qxg) qqz) qxr) qsx) qx0) q16v) q124
set_option maxHeartbeats 0 in
theorem qp9 : q1pv 1 q1aw q7u q1dj 10 := q1p6 qyq q1cx qr5 qpk qls
def q17d := 0xfc0ffffff
abbrev q1es := q1ql &&& q17d
abbrev q75 := q3r q17d q1qi [0,1,2,3,6,7,8,9,10,11,5]
def q14m := (1,q17d,q75,12,q1es)
def q17t : List (Nat × Nat × List Nat × Nat × Nat) := [q16w,q1f7,q173,qze,q1ho,q1g3,q1jx,q1cr,q18d,q1db,q12q,q15k,q14n,q13q,q1e0]
def qvu : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,14,20,9,15,21,4,11,17,23,0,12,18,13,19,2,8,3,10,16,22,5],rfl⟩
def qn8 := (0x1188044200408004201187c441f0987c461e11078241e0287826170905c0a17118502614090501014010380a0b0502410090681c1806040180a060b0101404018102601018040001,32)
def qbt := q47 q75 []
def qt7 := q7c 0x6731573a6d06640094c31f4ea003859600002e962a249224f4632c800a2421c8a81801 0x1c035600a5301120041702848041c340580d1101c74d09b043540d5001d1c070f01c5c0d0e0105c0d19c4360d096042340715f4c300712034380a120344cd091042340d0f937380d8dc4043d30c03418ca0903414070902910074a3370cca48036140a0502818cd840360f1007c4008ca5af4c500d4b01d040700573 9 3 12 5 1 3
def q146 := qk7 5 17 0xd0b6681c043dfa60710ec6856034b8215bd32a06a1342881a4810a3e98c937701b3b101a068c01d099ba00a5206c8c40119b100a0a06c4c401994880702ae60
def q10h := qf2 q17d 32 (qj0 q75 0xffe00000001c10000000003800000c00f003e0000e00020701e001c0001fc0000000200000001fc00000003f 0xcd82000089261040448008300000000a300064800211020400488101025980240000030020004c901024304b 32) 11 q146
def qmn := qzf q17d q75 11 1 q146
def quh := qeq q17d q1es qvu (q3p q1es q17t) 30 qmn #[] qt7 qn8 q10h
def qla (t : Nat) : Bool := let s := qxy q75 11 1 t; !q69 qbt s.2.2.1 || q19e q17d q1es qvu (q3p q1es q17t) s || q1q0 30 qmn #[] qt7 0 t s
set_option maxHeartbeats 0 in
theorem q6a : qr6 0 256 qla = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1o : qr6 256 256 qla = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q26 : qr6 512 256 qla = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2j : qr6 768 256 qla = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qx : qr6 1024 256 qla = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qz : qr6 1280 256 qla = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qj : qr6 1536 256 qla = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qn : qr6 1792 256 qla = true := by decide +kernel
theorem q27 : qr6 0 2048 qla = true := (@q43 0 1024 1024 qla (@q43 0 512 512 qla (@q43 0 256 256 qla q6a q1o) (@q43 512 256 256 qla q26 q2j)) (@q43 1024 512 512 qla (@q43 1024 256 256 qla qx qz) (@q43 1536 256 256 qla qj qn)))
theorem qsw : qc7 q17d q1es qvu (q3p q1es q17t) qbt (q1q0 30 qmn #[] qt7 0) q75 11 1 = true := q27
set_option maxHeartbeats 0 in
theorem qma : qr6 0 16 quh = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qj2 : qr6 16 14 quh = true := by decide +kernel
theorem qdr : qr6 0 30 quh = true := (@q43 0 16 14 quh qma qj2)
theorem qkw : qr6 0 30 quh = true := qdr
theorem qpr : q1pa q17t := qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qr4) qph) qte) qv4) qty) qwa) qrc) qt8) q1bm) q16v) q16n) qp9) qyi) qxt) qy5
set_option maxHeartbeats 0 in
theorem qrq : q1pv 1 q17d q75 q1es 12 := q1p6 (qm3 (m:=q17d) (g:=q1es) (w:=36)) q13u qpr qsw qkw
def q18g := 0xfff03ffff
abbrev q17v := q1ql &&& q18g
abbrev q76 := q3r q18g q1qi [0,1,2,4,6,7,8,9,10,11,5]
def q1bd : List (Nat × Nat × List Nat × Nat × Nat) := [q1fj,q114,q11m,q1dm,q1jx,q12r,q179,q1g2,q12q,q171,q11q,q1ac,q15k,q18r,q1d5,q1dh]
def qsq : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,25,14,9,15,4,28,11,17,30,0,12,24,13,2,8,26,3,27,10,16,5],rfl⟩
def qmi := (0x462011080342004080461f1107c1a1f11878441e0c078181e11870441c0e870201c0e86434190c0644611080441a1106044180e04038040e1182c140b0402c1a07060180006050101a01,33)
def qd5 := q47 q76 []
def qql := q7c 0x86e11809e4749b46898b5cd6954d494e91c428fa3c4e9384cb304b900000000aa230650f4000002a03001 0xf99a190280402050070f9a6130283863844104c0149001d1c06a5c074e1a01a0412c0523404471a01502822c8268c78a0141731c1608028070401a173402a0801c040401a0b3352a02461904b18f140400c03c3cc70601a0e31c16050280a048140801c1e68238d0038140901010020240d4401a0c64116c8028d0038081294d2329841930698e060343ac826cc78c820930290a03e0cd3410262034d3c66a100a0080900576 10 3 12 6 1 3
def q1ci := qk7 6 18 0xd34134c7ccd4164114d01c31e14c79a0411590543405cc79401254101402916534694c19930634138d00e31c1990476401cd007035200d080101c0d0601f140a0134d081302012055d80
def q11w := qf2 q18g 33 (qj0 q76 0x7ff0000000000f1c0003c000200000000780001c003807002203c0000c001fc00000001fc00000001f800000003 0x66cc10202245481008914204200000000180040c800800202200c08c0c2045c00001110f064400004c400000104 33) 11 q1ci
def qk2 := qzf q18g q76 11 1 q1ci
def qrr := qeq q18g q17v qsq (q3p q17v q1bd) 33 qk2 #[] qql qmi q11w
def qjv (t : Nat) : Bool := let s := qxy q76 11 1 t; !q69 qd5 s.2.2.1 || q19e q18g q17v qsq (q3p q17v q1bd) s || q1q0 33 qk2 #[] qql 0 t s
set_option maxHeartbeats 0 in
theorem q6g : qr6 0 256 qjv = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q25 : qr6 256 256 qjv = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2r : qr6 512 256 qjv = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2o : qr6 768 256 qjv = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q13 : qr6 1024 256 qjv = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qk : qr6 1280 256 qjv = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q10 : qr6 1536 256 qjv = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qm : qr6 1792 256 qjv = true := by decide +kernel
theorem q2i : qr6 0 2048 qjv = true := (@q43 0 1024 1024 qjv (@q43 0 512 512 qjv (@q43 0 256 256 qjv q6g q25) (@q43 512 256 256 qjv q2r q2o)) (@q43 1024 512 512 qjv (@q43 1024 256 256 qjv q13 qk) (@q43 1536 256 256 qjv q10 qm)))
theorem qyh : qc7 q18g q17v qsq (q3p q17v q1bd) qd5 (q1q0 33 qk2 #[] qql 0) q76 11 1 = true := q2i
set_option maxHeartbeats 0 in
theorem ql6 : qr6 0 16 qrr = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qhy : qr6 16 16 qrr = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qhn : qr6 32 1 qrr = true := by decide +kernel
theorem qds : qr6 0 33 qrr = true := (@q43 0 16 17 qrr ql6 (@q43 16 16 1 qrr qhy qhn))
theorem qji : qr6 0 33 qrr = true := qds
theorem qyv : q1pa q1bd := qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qvw) qpl) qw5) qv4) qw7) qqn) qwb) qty) q16c) qqb) qua) q1bm) qxd) qq0) qwh) qp4
set_option maxHeartbeats 0 in
theorem qqj : q1pv 1 q18g q76 q17v 12 := q1p6 (qm3 (m:=q18g) (g:=q17v) (w:=36)) q14f qyv qyh qji
def q1cn := 0xffffc0fff
abbrev q18l := q1ql &&& q1cn
abbrev q4t := q3r q1cn q1qi [0,1,3,4,6,7,8,9,10,11,5]
def q12v := (1,q1cn,q4t,12,q18l)
def q168 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1q1 0x8e28607de75c6da6584503ce34c5d65544d22ca2481c61440c2040 6 i.val)
theorem qx9 : q1pv 1 q1cn q4t q18l 12 := q1qf q168 qqj
def q1as := 0xfffffffff
abbrev q155 := q1ql &&& q1as
abbrev q6e := q3r q1as q1qi [0,1,2,3,4,6,7,8,9,10,11,5]
def q1by : List (Nat × Nat × List Nat × Nat × Nat) := [q14m,q12v]
def qp6 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6,1,7,25,14,20,9,15,21,4,28,11,0,12,18,24,13,19,2,8,26,3,27,10],rfl⟩
def qmc := (0x0,0)
def qb6 := q47 q6e []
def qyc := q7c 0x0 0x0 2 1 1 1 1 1
def q12t : Nat → Nat × Nat := fun _ => (0,0)
def q16g := qf2 q1as 0 (qj0 q6e 0x0 0x0 0) 12 q12t
def qoc := qzf q1as q6e 12 1 q12t
def qut := qeq q1as q155 qp6 (q3p q155 q1by) 0 qoc #[] qyc qmc q16g
def qnc (t : Nat) : Bool := let s := qxy q6e 12 1 t; !q69 qb6 s.2.2.1 || q19e q1as q155 qp6 (q3p q155 q1by) s || q1q0 0 qoc #[] qyc 0 t s
set_option maxHeartbeats 0 in
theorem q63 : qr6 0 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3d : qr6 256 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3n : qr6 512 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1m : qr6 768 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q12 : qr6 1024 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qs : qr6 1280 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qf : qr6 1536 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q17 : qr6 1792 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qh : qr6 2048 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q19 : qr6 2304 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qg : qr6 2560 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q15 : qr6 2816 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qi : qr6 3072 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qt : qr6 3328 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem ql : qr6 3584 256 qnc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qw : qr6 3840 256 qnc = true := by decide +kernel
theorem q34 : qr6 0 4096 qnc = true := (@q43 0 2048 2048 qnc (@q43 0 1024 1024 qnc (@q43 0 512 512 qnc (@q43 0 256 256 qnc q63 q3d) (@q43 512 256 256 qnc q3n q1m)) (@q43 1024 512 512 qnc (@q43 1024 256 256 qnc q12 qs) (@q43 1536 256 256 qnc qf q17))) (@q43 2048 1024 1024 qnc (@q43 2048 512 512 qnc (@q43 2048 256 256 qnc qh q19) (@q43 2560 256 256 qnc qg q15)) (@q43 3072 512 512 qnc (@q43 3072 256 256 qnc qi qt) (@q43 3584 256 256 qnc ql qw))))
theorem qpg : qc7 q1as q155 qp6 (q3p q155 q1by) qb6 (q1q0 0 qoc #[] qyc 0) q6e 12 1 = true := q34
theorem qka : qr6 0 0 qut = true := rfl
theorem qsj : q1pa q1by := qfi (qfi (show q1pa [] from fun _ h => False.elim (List.not_mem_nil h)) qx9) qrq
set_option maxHeartbeats 0 in
theorem qtn : q1pv 1 q1as q6e q155 13 := q1p6 (qm3 (m:=q1as) (g:=q155) (w:=36)) q19m qsj qpg qka
def q8d : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 9]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [10, 18]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [16, 18]⟩, ⟨.not, [19]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkz : PEqualNP.MetaComplexity.FanInTwo q8d := by
  intro g hg
  simp only [q8d, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3l : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 q8d := by
  have h : ∀ j : Fin q8d.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt q8d j.val).inputs, i < 12 + j.val := by
    decide
  intro j hj
  exact h ⟨j, hj⟩
end PEqualNP.Outside.V_meta_124846__k13_aux
open PEqualNP.Outside.V_meta_124846__k13_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124846__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7829899986 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7829899986 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  constructor
  · refine ⟨q8d, qkz, q3l, by decide, by decide, ?_⟩
    decide +kernel
  · intro C hfan _ hnot hrep
    by_contra hlt
    have hle : C.size ≤ 12 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
    let raw : List (BitVec (6 * 6)) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
    let target : BitVec (6 * 6) := 0x1d2b2cad2
    let stock : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820, 0xfc0000000]
    have checked : q1pv 1 (q1d9 (6 * 6)) stock target.toNat 13 :=
      qhs (by decide +kernel) (by decide +kernel) (by decide +kernel) qtn
    have root := qe (raw := raw.map BitVec.toNat) (by decide +kernel) checked
    exact qam raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
      ⟨C, hfan, hnot, hle, hrep⟩
