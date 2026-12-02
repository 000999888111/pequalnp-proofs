import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124602__k13_aux
def q1gv (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def qjo (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := q1gv packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)
def qqy (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem qdb {start count i : Nat} {check : Nat → Bool}
    (h : qqy start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && qqy (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem q2d {start left right : Nat} {check : Nat → Bool}
    (a : qqy start left check = true)
    (b : qqy (start + left) right check = true) :
    qqy start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && qqy (start + 1) (left + right) check) = true
    change (check start && qqy (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
def qru (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def qm1 (base : List Nat) (fuel remNot token : Nat) :
    (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, remNot, qru base token, [])
def qh1 (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def qgw (mask token : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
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
      some (fuel - 1, nextRem, qh1 w rest, (w, x, y) :: history)
def qqi (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep
def qnq (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed
def qfu (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (qnq mask stock seen word)) words) []
def q77 (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then qnq mask stock (qnq mask stock seen a) b else seen))
    history start
def qd8 (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  q77 mask stock history (qfu mask stock words)
def q10a (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def qqa (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if q10a mask word then count + 1 else count) words
def qhg (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w
def q46 (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  qhg mask bank a && qhg mask bank b && (w == a &&& b || w == a ||| b)
def q7e (mask : Nat) (bank : List Nat) (w a : Nat) : Bool :=
  qhg mask bank a && (w == mask ^^^ a)
def q63 (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : (List Nat × Nat) :=
  List.rec (motive := fun _ => List Nat → (List Nat × Nat)) (fun _ => ([], 0))
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !qhg mask bank v then
        if q46 mask bank v (a &&& mask) (b &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2)
        else if q7e mask bank v (a &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2 + 1)
        else next bank
      else next bank) recipes bank
def qbq (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - qqa mask ws
     if remaining < lower then
       let start := qfu mask stock ws
       if start.length + remaining < lower then
         let needed := q77 mask stock history start
         if needed.length + remaining < lower then
           let r := q63 mask needed history.reverse stock
           (r.2 + remNot ≤ boundNb) && (r.1.length + remaining < lower) &&
             ws.all (fun w => qhg mask (r.1 ++ stock) (w &&& mask))
         else false
       else false
     else false)
def qb1 (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => qbq target state bound || later) bounds
def q9a (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def qca (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a b, q9a mask bank a ∧ q9a mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)
def qeu (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a, q9a mask bank a ∧ out = mask ^^^ a
def q12s (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  qeu mask bank out ∨ qca mask bank out
def qel (mask : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | _, [] => True
  | 0, w :: ws => qca mask roots w ∧ qel mask (w :: roots) 0 ws
  | nb + 1, w :: ws =>
      (qca mask roots w ∧ qel mask (w :: roots) (nb + 1) ws) ∨
      (qeu mask roots w ∧ qel mask (w :: roots) nb ws)
def q1hu (nb mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, qel mask roots nb values →
    q9a mask (values ++ roots) target → minimum ≤ values.length
def q1i0 (bounds : List (Nat × Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, q1hu bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1
theorem qc9 (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem q31 {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, q9a mask big x)
    (av : q9a mask small w) : q9a mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
theorem q3a {mask : Nat} {roots values : List Nat} {nb1 nb2 : Nat}
    (hle : nb1 ≤ nb2) (h : qel mask roots nb1 values) :
    qel mask roots nb2 values := by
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
theorem q2l {nb mask : Nat} {roots : List Nat} {target m1 m2 : Nat}
    (hle : m1 ≤ m2) (h : q1hu nb mask roots target m2) :
    q1hu nb mask roots target m1 :=
  fun values build hit => Nat.le_trans hle (h values build hit)
theorem qbv {bound : (Nat × Nat × List Nat × Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    (old : q1i0 bounds)
    (new : q1hu bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1) :
    q1i0 (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def qyd (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j
theorem qke {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, q9a n bank (f v))
    {values : List Nat} (h : qel m roots nb values) :
    qel n bank nb (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, q9a n bank (f v))
      (h : q9a m roots v) : q9a n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  have stepSup {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, q9a n bank (f u)) :
      ∀ w ∈ v :: roots, q9a n (f v :: bank) (f w) := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact q31 (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (src _ hw)
  have mapMono {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, q9a n bank (f u))
      (gm : qca m roots v) : qca n bank (f v) := by
    rcases gm with ⟨a, b, ha, hb, eq | eq⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inl (eq ▸ meet a b)⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inr (eq ▸ join a b)⟩
  have mapNot {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, q9a n bank (f u))
      (gn : qeu m roots v) : qeu n bank (f v) := by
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
theorem qne {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, q9a n bank (f v))
    (bound : q1hu nb n bank (f goal) minimum) :
    q1hu nb m roots goal minimum := by
  intro values build hit
  suffices q9a n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (qke f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact q31 (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)
theorem q9h {mask nb : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, q9a mask big w) (build : qel mask small nb values) :
    qel mask big nb values := by
  simpa using qke id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply build
theorem qe1 {nb mask goal minimum : Nat} {old new : List Nat}
    (lower : q1hu nb mask old goal minimum) (supply : ∀ w ∈ new, q9a mask old w) :
    q1hu nb mask new goal minimum := by
  apply qne id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower
def qih (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask
def q1eb (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b
theorem qe0 (d : Bool) (a b : Nat) : q1eb d a b = q1eb d b a := by
  cases d <;> simp [q1eb, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Nat}
def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ qih mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ qih mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ qih mask a ∧ qih mask b ∧ a ≠ b ∧
      q1eb d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (q1eb d a b) U))
theorem LiveWord.stop {target : Nat} (hp : qih mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qih mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : qih mask a) (hb : qih mask b) (hab : a ≠ b)
    (hfresh : q1eb d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q1eb d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : qih mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qih mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : qih mask a) (hb : qih mask b) (hab : a ≠ b)
      (hfresh : q1eb d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q1eb d a b) U)),
      motive k t (insert (q1eb d a b) U) tail →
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
theorem q55 {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, qih mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem qcl {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : q1eb d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def q18q (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬qih mask w
def qb8 (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  ∃ a ∈ ws, qih mask a ∧ w = mask ^^^ a
def q9s (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ qih mask a ∧ qih mask b ∧
    a ≠ b ∧ out = q1eb d a b
theorem qbr {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q18q mask w z ∨ q9s mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ LiveWord mask target k' t S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := q55 h z hm
      rcases hz with hr | ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (q1eb d a b)
        have ht : LiveWord mask target k t (insert (q1eb d a b) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : q1eb d a b ∉ insert a (insert b U) := by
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
theorem qee {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q18q mask w z ∨ qb8 mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ t' ≤ t + 1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := q55 h z hm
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
def q1gz (mask word : Nat) : Prop := word &&& mask = word
theorem q34 {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, q1gz mask w) (aw : q9a mask bank word) :
    q1gz mask word := by
  rcases aw with rfl | rfl | hw
  · simp [q1gz]
  · simp [q1gz]
  · exact all _ hw
theorem qk0 {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q1gz mask w) (g : q12s mask bank out) :
    q1gz mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have ma := q34 all ha
    unfold q1gz at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := q34 all ha
    have mb := q34 all hb
    simp only [q1gz] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := q34 all ha
    have mb := q34 all hb
    unfold q1gz at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
theorem q5y {bank : List Nat}
    (all : ∀ w ∈ bank, q1gz mask w) (d : Bool) {a b : Nat}
    (ha : q9a mask bank a) (hb : q9a mask bank b) :
    q18q mask bank (q1eb d a b) ∨ q9s mask bank (q1eb d a b) := by
  have c0 : q18q mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q18q mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : q9a mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ qih mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := q34 all ha
  have mb : b &&& mask = b := q34 all hb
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
  · rw [qe0]
    cases d
    · exact Or.inl (by simpa [q1eb] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q1eb, hz] using c0)
      · exact Or.inl (by simpa [q1eb, hm] using cm)
      · exact Or.inl (by simpa [q1eb, q18q] using (Or.inl hv : q18q mask bank b))
  · rw [hma, qe0]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q1eb, hz] using c0)
      · exact Or.inl (by simpa [q1eb, hm] using cm)
      · exact Or.inl (by simpa [q1eb, mb, q18q] using (Or.inl hv : q18q mask bank b))
    · exact Or.inl (by simpa [q1eb, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [q1eb] using c0)
    · exact Or.inl (by simpa [q1eb, q18q] using (Or.inl ha' : q18q mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [q1eb, ma, q18q] using (Or.inl ha' : q18q mask bank a))
    · exact Or.inl (by simpa [q1eb, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [q1eb, q18q] using (Or.inl ha' : q18q mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem q1i {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q1gz mask w) (gate : qca mask bank out) :
    q18q mask bank out ∨ q9s mask bank out := by
  rcases gate with ⟨a, b, ha, hb, h | h⟩
  · subst out; exact q5y all false ha hb
  · subst out; exact q5y all true ha hb
theorem q2n {bank : List Nat} {out : Nat}
    (gate : qeu mask bank out) :
    q18q mask bank out ∨ qb8 mask bank out := by
  have c0 : q18q mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q18q mask bank mask := Or.inr fun h => h.2 rfl
  rcases gate with ⟨a, ha, rfl⟩
  by_cases zh : a = 0
  · subst zh; exact Or.inl (by simpa using cm)
  by_cases mh : a = mask
  · subst mh; exact Or.inl (by simpa using c0)
  exact Or.inr ⟨a, (ha.resolve_left zh).resolve_left mh, ⟨zh, mh⟩, rfl⟩
theorem q1p {roots values : List Nat} {nb : Nat}
    (all : ∀ w ∈ roots, q1gz mask w) (builds : qel mask roots nb values)
    (hit : q9a mask (values ++ roots) target) (p : qih mask target) :
    ∃ k t S, k ≤ values.length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots nb with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have ht : q9a mask (ws ++ w :: roots) target :=
      Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    have stepMono {nb' : Nat} (gm : qca mask roots w)
        (tl : qel mask (w :: roots) nb' ws) (hle : nb' ≤ nb) :
        ∃ k t S, k ≤ (w :: ws).length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ u ∈ S, u ∈ roots := by
      have next : ∀ v ∈ w :: roots, q1gz mask v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact qk0 all (Or.inr gm)
        · exact all _ hv
      obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
      have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
      obtain ⟨k', S', hk', hl, hsub⟩ := qbr live (q1i all gm) available
      exact ⟨k', t, S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
    cases nb with
    | zero =>
      exact stepMono builds.1 builds.2 (Nat.le_refl 0)
    | succ nb =>
      rcases builds with ⟨gm, tl⟩ | ⟨gn, tl⟩
      · exact stepMono gm tl (Nat.le_refl _)
      · have next : ∀ v ∈ w :: roots, q1gz mask v := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact qk0 all (Or.inl gn)
          · exact all _ hv
        obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
        have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
        obtain ⟨k', t', S', hk', htn, hl, hsub⟩ := qee live (q2n gn) available
        exact ⟨k', t', S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
theorem q7m {x w : Nat} {ws : List Nat} :
    x ∈ qh1 w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [qh1]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: qh1 w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem q2m {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (qh1 w ws).Nodup := by
  induction ws with
  | nil => simp [qh1]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: qh1 w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [q7m, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem q8n (w : Nat) (ws : List Nat) :
    (qh1 w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [q7m]
theorem qco {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
theorem q3e {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    qqi a b op keep % 4 = keep ∧
    qqi a b op keep / 4 % 3 = op ∧
    qqi a b op keep / (4 * 3 * 64) = a ∧
    qqi a b op keep / (4 * 3) % 64 = b := by
  unfold qqi
  omega
def qvw (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w
theorem qkl {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (qvw save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem qjd (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ qvw save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem q18o {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (qvw (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [qvw, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [qvw, hw, qco nd, eq]
theorem qff {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (qvw (decide (b ∈ U)) b (qvw (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := q18o nd eq
  rw [x] at h
  exact q18o (qkl nd _ _) h
theorem q167 {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem qh6 {mask fuel remNot a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hr : remNot ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : qih mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    qgw mask (qqi a a 2 keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot - 1, qh1 (mask ^^^ x) (qvw (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := q3e (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [qgw, ke, op, aa, bb, hx]
  simp [hf, hr, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, qvw]
theorem qf5 {mask fuel remNot a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : qih mask (q1eb d x y)) (fresh : q1eb d x y ∉ ws) :
    qgw mask (qqi a b (if d then 1 else 0) keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot, qh1 (q1eb d x y)
        (qvw (keep.testBit 1) y (qvw (keep.testBit 0) x ws)),
        (q1eb d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := q3e (a := a) hb64 oh hk
  simp only [qgw, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, qvw, q1eb, qih]
def qjg (mask : Nat) (target : Nat)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.2.1.Nodup ∧ ∃ k, k ≤ state.1 ∧ LiveWord mask target k state.2.1 state.2.2.1.toFinset
def qt7 (mask : Nat) (state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.2.1.length ∧
    ((a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    qgw mask (qqi a b op keep) state = some child
theorem q92 {mask fuel u k : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k u (insert (mask ^^^ x) U)) :
    ∃ child, qt7 mask (fuel, u + 1, ws, history) child ∧ qjg mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := q167 xm
  have p := q55 tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by unfold keep; cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := qvw save x ws
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, u, qh1 (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, Nat.succ_ne_zero u, keepLt⟩, ?_⟩, ?_⟩
  · have eq := qh6 (fuel := fuel) (remNot := u + 1) (history := history) ha (by omega)
      (by omega) (Nat.succ_ne_zero u) keepLt hx p fn
    rw [keepBit] at eq
    simpa [child] using eq
  · refine ⟨q2m (qkl nd save x) (fun h => fn (qjd save x ws _ h)),
      k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k u (qh1 (mask ^^^ x) rest).toFinset
    rw [q8n, q18o nd he]
    exact tail
theorem q3x {mask fuel remNot k : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : q1eb d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k remNot (insert (q1eb d x y) U)) :
    ∃ child, qt7 mask (fuel, remNot, ws, history) child ∧ qjg mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := q167 xm
  have hy : ws.getD b 0 = y := q167 ym
  let v := q1eb d x y
  have p := q55 tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep; cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := qvw saveY y (qvw saveX x ws)
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, remNot, qh1 v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := qf5 (fuel := fuel) (remNot := remNot) (history := history) d hab hb (by omega)
      (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨q2m (qkl (qkl nd saveX x) saveY y)
      (fun h => fn (qjd saveX x ws _ (qjd saveY y _ _ h))), k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k remNot (qh1 v rest).toFinset
    rw [q8n, qff nd xy he]
    exact tail
theorem qcd {mask : Nat} {target : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.2.1.length ≤ 64) (h : qjg mask target state) :
    (state.2.1 = 0 ∧ target ∈ state.2.2.1) ∨
      ∃ child, qt7 mask state child ∧ qjg mask target child := by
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
    · exact q92 nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← q167 xm, same, q167 ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact q3x nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : q1eb d y x ∉ insert y (insert x U) := by
        rw [qe0 d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k remNot (insert (q1eb d y x) U) := by
        rw [qe0 d y x]; exact tail
      exact q3x nd width cap eq' xy.symm (by omega) fresh' tail'
theorem q2z (base : List Nat) (token : Nat) : (qru base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then qru ws (token >>> 1)
      else w :: qru ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem qpg (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (qru base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [qru]⟩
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
    · change (if code &&& 1 == 0 then qru ws (code >>> 1)
        else w :: qru ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem qk4 {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : qyd i j mask)
    (all : ∀ w ∈ S, qyd i j w) : qyd i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [qyd, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [qyd, q1eb, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem q47 {i : Nat} (mt : q1gz mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def qyb (rows : Nat) : Nat := 2 ^ rows - 1
theorem q1ho (v : BitVec rows) : (~~~v).toNat = qyb rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem q44 (bank : List (BitVec rows)) (i : Nat) :
    q9a (qyb rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def qjt (m g : Nat) : Nat → Nat → Finset Nat → Prop
  | 0, _, s => g ∈ s
  | n + 1, 0, s => qjt m g n 0 s ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qjt m g n 0 (insert (q1eb d a b) s))
  | n + 1, t + 1, s => qjt m g n (t + 1) s ∨
      (∃ a ∈ s, qjt m g n t (insert (m ^^^ a) s)) ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qjt m g n (t + 1) (insert (q1eb d a b) s))
theorem qfx {m g : Nat} {n t : Nat} {s q : Finset Nat} (sub : s ⊆ q)
    (h : qjt m g n t s) : qjt m g n t q := by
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
theorem q8m {m g : Nat} {n t1 t2 : Nat} {s : Finset Nat} (hle : t1 ≤ t2)
    (h : qjt m g n t1 s) : qjt m g n t2 s := by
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
abbrev qka (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m
def q1f3 (m : Nat) (s : Finset Nat) := s.filter (qka m)
def qcm (m : Nat) (s : Finset Nat) := s.image fun w => w &&& m
theorem q1i9 {m a : Nat} {s : Finset Nat} (ha : a ∉ s) :
    (q1f3 m (insert a s)).card = (q1f3 m s).card + (if qka m a then 1 else 0) := by
  by_cases f : qka m a <;> simp [q1f3, Finset.filter_insert, f, ha]
theorem q1ic (m a : Nat) (s : Finset Nat) :
    (q1f3 m (insert a s)).card ≤ (q1f3 m s).card + (if qka m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [q1i9 old]
theorem q1i7 (m a : Nat) (s : Finset Nat) :
    qcm m (insert a s) = insert (a &&& m) (qcm m s) := Finset.image_insert ..
theorem q1hv {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem qmz (m a b : Nat) (d : Bool) :
    q1eb d a b &&& m = q1eb d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [q1eb, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem q1i5 {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    qka m (mask ^^^ a) ↔ qka m a := by
  unfold qka
  rw [q1hv sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
theorem q1ht {m a b : Nat} {d : Bool} (ha : qka m a) (hb : qka m b) :
    qka m (q1eb d a b) := by
  unfold qka at *
  rw [qmz]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [q1eb, ha, hb]
theorem ql5 {m a b : Nat} {d : Bool} (h : qka m a ∨ qka m b) :
    q1eb d a b &&& m = 0 ∨ q1eb d a b &&& m = m ∨
      q1eb d a b &&& m = a &&& m ∨ q1eb d a b &&& m = b &&& m := by
  rw [qmz]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := qc9 m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha | ha) | (hb | hb) <;> cases d <;>
    simp [q1eb, *, top1, top2, right1, right2]
def q66 (m : Nat) (s : Finset Nat) := insert 0 (insert m (qcm m s))
theorem qbo {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat)
    (submask : mask &&& m = m) (properGoal : ¬ qka m goal) :
    ∃ n, n + (q1f3 m s).card ≤ k ∧ qjt m (goal &&& m) n t (q66 m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0, ?_, ?_⟩
    · simp only [q1f3, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ q66 m {goal}
      simp [q66, qcm]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n, cap, built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [q1i9 nn] at cap
    have card := q1ic m a u
    have old : a &&& m ∈ q66 m (insert a u) := by simp [q66, q1i7]
    by_cases f : qka m a
    · have ff := (q1i5 submask a).mpr f
      simp only [f, ff, ite_true] at cap card
      refine ⟨n, by omega, q8m (Nat.le_succ t) (qfx ?_ built)⟩
      intro w hw
      simp only [q66, q1i7, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (q1i5 submask a).mp f
      simp only [f, nf, ite_false] at cap card
      refine ⟨n + 1, by omega, Or.inr (Or.inl ⟨_, old, qfx ?_ built⟩)⟩
      intro w hw
      simp only [q66, q1i7, Finset.mem_insert] at hw ⊢
      rw [q1hv submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := q1eb d a b
    obtain ⟨n, cap, built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (q1f3 m (insert v u)).card ≤ k at cap
    rw [q1i9 nn] at cap
    have ca := q1ic m a (insert b u)
    have cb := q1ic m b u
    by_cases simple : qka m a ∨ qka m b
    · have budget : n + (q1f3 m (insert a (insert b u))).card ≤ k + 1 := by
        by_cases fa : qka m a <;> by_cases fb : qka m b <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | have vf : qka m v := q1ht fa fb; simp only [vf, ite_true] at cap; omega | omega | tauto
      refine ⟨n, budget, qfx ?_ built⟩
      intro w hw
      simp only [q66, q1i7, Finset.mem_insert] at hw ⊢
      rcases hw with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := ql5 (d := d) simple
        tauto
      · tauto
    · have fa : ¬qka m a := fun h => simple (Or.inl h)
      have fb : ¬qka m b := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have ha : a &&& m ∈ q66 m (insert a (insert b u)) := by simp [q66, q1i7]
      have hb : b &&& m ∈ q66 m (insert a (insert b u)) := by simp [q66, q1i7]
      have sub : q66 m (insert v u) ⊆ insert (q1eb d (a &&& m) (b &&& m))
          (q66 m (insert a (insert b u))) := by
        intro w hw
        simp only [q66, q1i7, Finset.mem_insert] at hw ⊢
        rw [qmz] at hw
        tauto
      refine ⟨n + 1, by omega, ?_⟩
      cases t with
      | zero => exact Or.inr ⟨a &&& m, ha, b &&& m, hb, d, qfx sub built⟩
      | succ t => exact Or.inr (Or.inr ⟨a &&& m, ha, b &&& m, hb, d, qfx sub built⟩)
theorem q2x {mask : Nat} {bank : List Nat} {v : Nat} :
    qhg mask bank v = true ↔ q9a mask bank v := by
  simp [qhg, q9a, or_assoc]
theorem q7 {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : q46 mask bank v a b = true) : qca mask bank v := by
  simp only [q46, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, q2x] at h
  exact ⟨a, b, h.1.1, h.1.2, h.2⟩
theorem q9 {mask : Nat} {bank : List Nat} {v a : Nat}
    (h : q7e mask bank v a = true) : qeu mask bank v := by
  simp only [q7e, Bool.and_eq_true, beq_iff_eq, q2x] at h
  exact ⟨a, h.1, h.2⟩
theorem q4 (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) :
    let r := q63 mask needed recipes bank
    qel mask bank r.2 r.1 := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change
      (let v := w &&& mask
       let res :=
         if needed.contains v && !qhg mask bank v then
           if q46 mask bank v (a &&& mask) (b &&& mask) then
             let r := q63 mask needed recipes (v :: bank)
             (v :: r.1, r.2)
           else if q7e mask bank v (a &&& mask) then
             let r := q63 mask needed recipes (v :: bank)
             (v :: r.1, r.2 + 1)
           else q63 mask needed recipes bank
         else q63 mask needed recipes bank
       qel mask bank res.2 res.1)
    dsimp only
    split
    · split
      · rename_i _ hm
        have htl := ih ((w &&& mask) :: bank)
        have hgm := q7 hm
        dsimp only at htl ⊢
        cases hr : (q63 mask needed recipes ((w &&& mask) :: bank)).2 with
        | zero => rw [hr] at htl; exact ⟨hgm, htl⟩
        | succ n => rw [hr] at htl; exact Or.inl ⟨hgm, htl⟩
      · split
        · rename_i _ _ hn
          exact Or.inr ⟨q9 hn, ih ((w &&& mask) :: bank)⟩
        · exact ih bank
    · exact ih bank
theorem q6j (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    qqa mask words = (q1f3 mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : q10a mask w = true ↔ qka mask w := by
      simp [q10a, qka]
    change (if q10a mask w then qqa mask ws + 1 else qqa mask ws) = _
    rw [List.toFinset_cons, q1i9 fresh, ih nd.2]
    by_cases h : qka mask w
    · simp [h, bool.mpr h]
    · have no : q10a mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
theorem q89 {mask nb1 nb2 : Nat} {roots first second : List Nat}
    (left : qel mask roots nb1 first)
    (right : qel mask (first ++ roots) nb2 second) :
    qel mask roots (nb1 + nb2) (first ++ second) := by
  have permWeak {nb : Nat} {bank other vals : List Nat} (perm : bank.Perm other)
      (h : qel mask bank nb vals) : qel mask other nb vals :=
    q9h (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h
  induction first generalizing roots nb1 with
  | nil => exact q3a (Nat.le_add_left nb2 nb1) right
  | cons w ws ih =>
    have right' : qel mask (ws ++ w :: roots) nb2 second :=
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
theorem q2o {mask goal n t : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : qjt mask goal n t pool) (supply : ∀ w ∈ pool, q9a mask bank w) :
    ∃ values, values.length ≤ n ∧ qel mask bank t values ∧
      q9a mask (values ++ bank) goal := by
  induction n generalizing t pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have addMono {w : Nat} (g : qca mask bank w)
        (tail : qjt mask goal n t (insert w pool)) :
        ∃ values, values.length ≤ n + 1 ∧ qel mask bank t values ∧
          q9a mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, q9a mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact q31 (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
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
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [q1eb]⟩ h
    | succ t =>
      rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
      · obtain ⟨values, cap, build, hit⟩ := ih h supply
        exact ⟨values, by omega, build, hit⟩
      · have growing : ∀ v ∈ insert (mask ^^^ a) pool, q9a mask ((mask ^^^ a) :: bank) v := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inr (Or.inr List.mem_cons_self)
          · exact q31 (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
        obtain ⟨values, budget, build, hit⟩ := ih h growing
        refine ⟨(mask ^^^ a) :: values, by simp only [List.length_cons]; omega,
          Or.inr ⟨⟨a, supply a ha, rfl⟩, build⟩, ?_⟩
        rcases hit with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [q1eb]⟩ h
theorem qm {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {bound : (Nat × Nat × List Nat × Nat × Nat)}
    (known : q1hu bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1)
    (submask : mask &&& bound.2.1 = bound.2.1)
    (viable : qjg mask target state) :
    qbq target state bound = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k remNot ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let r := q63 cut (qd8 cut stock ws history) history.reverse stock
  change (decide (remNot ≤ boundNb) && (target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - qqa cut ws < minimum then
      if (qfu cut stock ws).length + (fuel - qqa cut ws) < minimum then
        if (qd8 cut stock ws history).length + (fuel - qqa cut ws) < minimum then
          decide (r.2 + remNot ≤ boundNb) &&
            decide (r.1.length + (fuel - qqa cut ws) < minimum) &&
            ws.all (fun w => qhg cut (r.1 ++ stock) (w &&& cut))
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
  have pn : ¬qka cut target := by simpa [qka, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := qbo live cut submask pn
  rw [← q6j cut nd] at hn
  change n + qqa cut ws ≤ k at hn
  have supply : ∀ w ∈ q66 cut ws.toFinset, q9a cut (r.1 ++ stock) w := by
    intro w hw
    simp only [q66, qcm, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact q2x.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := q2o build supply
  have rBuilt : qel cut stock r.2 r.1 := q4 cut _ history.reverse stock
  have both := q3a notFit (q89 rBuilt built)
  have hit : q9a cut ((r.1 ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact q31 (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (r.1 ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem q10 {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (known : q1i0 bounds) (submask : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (viable : qjg mask target state) :
    qb1 target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (qbq target state bound || qb1 target bounds state) = false
    rw [qm (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
def qer (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem qnd (f : (Fin rows → Bool)) (i : Fin rows) :
    (qer f).getLsbD i.val = f i := by
  simp only [qer, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem qnc (a b : (Fin rows → Bool)) :
    qer (fun i => a i && b i) = qer a &&& qer b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, qnd a ⟨i, hi⟩, qnd b ⟨i, hi⟩, qnd _ ⟨i, hi⟩]
theorem qzr (a b : (Fin rows → Bool)) :
    qer (fun i => a i || b i) = qer a ||| qer b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, qnd a ⟨i, hi⟩, qnd b ⟨i, hi⟩, qnd _ ⟨i, hi⟩]
def qlx (f : (Fin rows → Bool)) : Nat := (qer f).toNat
def q18n (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  qlx fun i => word.testBit (sourceIndex i).val
theorem qlk : qlx (fun _ : Fin rows => false) = 0 := by
  have eq : qer (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [qnd _ ⟨i, hi⟩]
    simp
  simp [qlx, eq]
theorem qg6 (sourceIndex : Fin rows → Fin rows) : q18n sourceIndex 0 = 0 := by
  simpa [q18n] using (qlk (rows := rows))
theorem qj5 (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q18n sourceIndex (a &&& b) = q18n sourceIndex a &&& q18n sourceIndex b := by
  simp only [q18n, Nat.testBit_and, qlx, qnc, BitVec.toNat_and]
theorem qq0 (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q18n sourceIndex (a ||| b) = q18n sourceIndex a ||| q18n sourceIndex b := by
  simp only [q18n, Nat.testBit_or, qlx, qzr, BitVec.toNat_or]
theorem qi9 (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q18n sourceIndex (a ^^^ b) = q18n sourceIndex a ^^^ q18n sourceIndex b := by
  have eq : qer (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      qer (fun i => a.testBit (sourceIndex i).val) ^^^
      qer (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, qnd _ ⟨i, hi⟩, qnd _ ⟨i, hi⟩, qnd _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [q18n, qlx, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem q5 (sourceIndex : Fin rows → Fin rows)
    {nb oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : q1hu nb oldMask bank src minimum)
    (masks : q18n sourceIndex newMask = oldMask)
    (goal : q18n sourceIndex dst = src)
    (supply : ∀ w ∈ roots, q9a oldMask bank (q18n sourceIndex w)) :
    q1hu nb newMask roots dst minimum := by
  apply qne (q18n sourceIndex) (qg6 sourceIndex) masks
    (fun w => by rw [qi9, masks]) (qj5 sourceIndex) (qq0 sourceIndex) supply
  rwa [goal]
theorem qk8 (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (q18n sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  qnd _ i
theorem q3n (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (q18n sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (qer _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem qjl (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : q1gz (qyb rows) a) (bb : q1gz (qyb rows) b)
    (eq : q18n sourceIndex a = q18n sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [qk8, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, qyb, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
theorem q1ft (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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
theorem q1gx (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1hj (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1i4 (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1ib (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
def qf9 (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem qiy {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : qf9 goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := q1eb op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (qcl tail).2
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
    · exact q1ft goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q1gx a b e i h1 h2 h3) (fun e i h1 h2 h3 => q1hj a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact q1ft goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q1i4 a b e i h1 h2 h3) (fun e i h1 h2 h3 => q1ib a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)
theorem qdc {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
        · exact ⟨a, Finset.mem_insert_self .., q1gx a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q1hj a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., q1i4 a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q1ib a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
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
def qfd (w : (Nat × Nat × Nat)) : Nat := w.1
def qgx (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
def q6d (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p && !w.testBit n) &&
    stock.all (fun x => x == w || !x.testBit p || x.testBit n)
theorem qk {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : qgx mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    qfd entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [qgx, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp, mn⟩, tp⟩, tn⟩, unequal⟩, rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, qyd p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [qfd, e] using hx)
    simpa [hw, qyd] using h
  have agree := qk4 live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [qyd, tp, falseBit] at agree
theorem q2 {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : q6d mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    qfd entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [q6d, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, _⟩, tp⟩, tn⟩, _⟩, rest⟩ := ok
  have falseBit : target.testBit n = false := by simpa using tn
  obtain ⟨u, hu, up, un⟩ := qdc live tp falseBit
  have h := List.all_eq_true.mp rest u (sub u hu)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', up, un] at h
  rcases h with (rfl | h) | h
  · exact hu
  · simp at h
  · simp at h
theorem q3 {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : witnesses.all (q6d mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    (witnesses.map qfd).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact q2 (List.all_eq_true.mp ok entry mem) sub live
theorem q8 {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : qih mask target)
    (masked : ∀ w ∈ stock, q1gz mask w)
    (ok : witnesses.all (q6d mask target stock) = true)
    (bound : minimum ≤ (witnesses.map qfd).toFinset.card - 1) :
    q1hu 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q1p masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have card := Finset.card_le_card (q3 ok sub live)
  have size := (qcl live).2
  omega
theorem ql {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : qih mask target)
    (masked : ∀ w ∈ stock, q1gz mask w)
    (ok : witnesses.all (q6d mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : qih cut (target &&& cut))
    (supplies : ∀ w ∈ stock, q9a cut cutStock (w &&& cut))
    (known : q1hu 0 cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (q1f3 cut (witnesses.map qfd).toFinset).card) :
    q1hu 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q1p masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have subW := q3 ok sub live
  have subFlat : q1f3 cut (witnesses.map qfd).toFinset ⊆ q1f3 cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬qka cut target := by simpa [qka, qih] using cutProper
  obtain ⟨n, budget, built⟩ := qbo live cut submask pf
  have starts : ∀ w ∈ q66 cut S, q9a cut cutStock w := by
    intro w hw
    simp only [q66, qcm, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys, len, built', out⟩ := q2o built starts
  have lower := known ys built' out
  omega
def q2i (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
def q18j (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ q18n select mask = mask ∧ q18n select goal = goal
def q1fj (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def qrg (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem q8y : qrg (fun _ => 0) := by
  simp [qrg]
theorem qg0 {f g : Nat → Nat} (hf : qrg f) (hg : qrg g) :
    qrg (fun w => f w ||| g w) := by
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
theorem q8q (mask n : Nat) : qrg (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem q5v (mask n : Nat) : qrg (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem q8d (move : (List (Nat × Nat) × List (Nat × Nat))) : qrg (q1fj move) := by
  obtain ⟨left, right⟩ := move
  unfold q1fj
  apply qg0
  · induction left with
    | nil => exact q8y
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qg0 (q8q part count) ih
  · induction right with
    | nil => exact q8y
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qg0 (q5v part count) ih
def q1a4 (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (q1fj step w)) move) w
theorem qfi : qrg id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem qad {f g : Nat → Nat} (hf : qrg f) (hg : qrg g) :
    qrg (fun w => f (g w)) := by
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
theorem qa5 (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : qrg (q1a4 move) := by
  induction move with
  | nil => exact qfi
  | cons op ops ih =>
    change qrg (fun w => q1a4 ops (q1fj op w))
    exact qad ih (q8d op)
theorem q98 (select : Fin rows → Fin rows) : qrg (q18n select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (q18n select w).testBit ii.val = true ↔ _
    rw [qk8]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (q18n select (2 ^ (select ii).val)).testBit ii.val = true
      rw [qk8, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (q18n select (2^j)).testBit ii.val = true at bit
      rw [qk8, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [q3n _ _ _ (Nat.le_of_not_gt inside)]
    simp [q3n _ _ _ (Nat.le_of_not_gt inside)]
theorem qn {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : q1gz (qyb rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q1a4 move (2 ^ i.val) = q18n select (2 ^ i.val))
    {w : Nat} (masked : q1gz mask w) : q1a4 move w = q18n select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [qa5, q98]
  have source {j : Nat} (bit : w.testBit j = true) :
      q1a4 move (2^j) = q18n select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, qyb, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem qb7 {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      q18n select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (q18n select (2 ^ j.val)).testBit pos.val = _
    rw [qk8, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [q3n _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem q3i {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : q1gz (qyb rows) mask)
    (gm : q1gz mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q1a4 move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : q1a4 move mask = mask) (sameGoal : q1a4 move goal = goal) :
    q18j mask goal select ∧ ∀ w, q1gz mask w → q1a4 move w = q18n select w := by
  have agree {w : Nat} (hw : q1gz mask w) : q1a4 move w = q18n select w :=
    qn bm (fun i h => (basis i h).trans (qb7 left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [q1gz])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem qg8 {mask w : Nat} (bm : q1gz (qyb rows) mask)
    (bw : q1gz mask w) : q1gz (qyb rows) w := by
  unfold q1gz at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem q2r {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : q18j mask goal select) (maskBounds : q1gz (qyb rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, q1gz mask w) :
    LiveWord mask goal k t (S.image (q18n select)) := by
  let f := q18n select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : q1gz mask a) (mb : q1gz mask b) :
      f a = f b → a = b :=
    qjl select auto.1 (qg8 maskBounds ma) (qg8 maskBounds mb)
  have proper {a : Nat} (ma : q1gz mask a) (ha : qih mask a) :
      qih mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [q1gz]) (eq.trans (qg6 select).symm)),
      fun eq => ha.2 (inj ma (by simp [q1gz]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : q1gz mask v)
      (ms : ∀ w ∈ S, q1gz mask w) : f v ∉ S.image f := by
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
    have mv : q1gz mask v := by
      apply qk0 (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, q1gz mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change q18n select (mask ^^^ a) = _
      rw [qi9, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := q1eb op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : q1gz mask v := by
      apply qk0 (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, q1eb]⟩
    have hnew : ∀ w ∈ insert v U, q1gz mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = q1eb op (f a) (f b) := by
      cases op
      · exact qj5 ..
      · exact qq0 ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht
def qcb (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => qh1 (q1a4 m w) next) ws
theorem qk3 {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, q1a4 m w = q18n select w) :
    (qcb m ws).toFinset = ws.toFinset.image (q18n select) := by
  induction ws with
  | nil => simp [qcb]
  | cons w ws ih =>
    change (qh1 (q1a4 m w) (qcb m ws)).toFinset = _
    rw [q8n, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def q13b (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0
def qqw (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows
theorem qav (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (qqw w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (qqw w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]
def qky (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := qqw w chart.val
def q17n (mask goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, mask.testBit (q13b chart i.val) = true ∧ goal.testBit (q13b chart i.val) = true) ∧
  (∀ i : Fin 12, mask.testBit (q13b chart (12 + i.val)) = true ∧ goal.testBit (q13b chart (12 + i.val)) = false)
def qiv (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (q17n mask goal c) (by unfold q17n; infer_instance)
theorem qcc {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : qiv mask goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    q17n mask goal c := by
  subst chart
  unfold q17n
  exact of_decide_eq_true ok
theorem qdn (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (qky chart w).testBit i = w.testBit (q13b chart i) := by
  exact qav w chart.val i (by rw [chart.property]; exact hi)
theorem qct {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q17n mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (q13b chart i) = true := (ok.1 ⟨i, hi⟩).1
theorem q13k {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q17n mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (q13b chart i) = true := (ok.1 ⟨i, hi⟩).2
theorem qdu {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q17n mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (q13b chart (12 + i)) = true := (ok.2 ⟨i, hi⟩).1
theorem q14w {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q17n mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (q13b chart (12 + i)) = false := (ok.2 ⟨i, hi⟩).2
theorem q2u {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : q17n mask goal chart) (nd : ws.Nodup) (kw : qf9 goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (qky chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (q13b chart p) (q13b chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (qky chart w))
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
      exact (rectangle _ _ _ _ (q13k ok hp) (q13k ok hp') (q14w ok hn)
        (q14w ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (q13k ok (show q / 12 < 12 by omega))
        (q14w ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (q13k ok hp) (q14w ok hn)).2
      change (label (q / 12) (q % 12)).testBit (q13b chart (q / 12)) = true ∧
        (label (q / 12) (q % 12)).testBit (q13b chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (qky chart w) (q / 12) (q % 12) hp hn
        ((qdn chart w (by omega)).trans h.1)
        ((qdn chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw
theorem qiz {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : q17n mask goal chart) (tight : ws.length = fuel + 1)
    (viable : qjg mask goal (fuel, 0, ws, [])) : PackedRect.rectOK1 (ws.map (qky chart)) = true := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qcl live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 0 ≤ k + 1 at card
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  exact q2u ok nd (qiy live hk)
def qgp (mask : Nat) (sign : Nat → Bool) (w : Nat) : Nat :=
  if sign w then mask ^^^ w else w
def qv (mask goal : Nat) (ws : Finset Nat) (sign : Nat → Bool) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ ws ∧ (qgp mask sign (f e i)).testBit e = true ∧
        (qgp mask sign (f e i)).testBit i = false) ∧
    (∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
theorem q61 (mask goal : Nat) (D D' : Finset Nat) (sign sign' : Nat → Bool)
    (u v w : Nat) (c : Nat → Nat → Bool) (f : Nat → Nat → Nat)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D ∧ sign x = sign' x)
    (hf : ∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ D' ∧ (qgp mask sign' (f e i)).testBit e = true ∧
        (qgp mask sign' (f e i)).testBit i = false)
    (hr : ∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qgp mask sign' w).testBit e = true → (qgp mask sign' w).testBit i = false →
      c e i = true → (qgp mask sign u).testBit e = true ∧ (qgp mask sign u).testBit i = false)
    (hcv : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qgp mask sign' w).testBit e = true → (qgp mask sign' w).testBit i = false →
      c e i = false → (qgp mask sign v).testBit e = true ∧ (qgp mask sign v).testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    qv mask goal D sign := by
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
      exact ⟨hmem, by simpa [qgp, hsg] using h2, by simpa [qgp, hsg] using h3⟩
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
theorem q1ee (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hai : a.testBit i <;> cases hbi : b.testBit i <;> simp_all
theorem q1cf (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q1ha (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> simp_all
theorem q1h9 (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q1n {mask goal : Nat} {k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (tight : S.card + t = k + 1) :
    ∃ sign : Nat → Bool, qv mask goal S sign := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, _⟩ := live
    refine ⟨fun _ => false, fun _ _ => goal, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    intro e i _ he _ hi
    exact ⟨by simp, by simpa [qgp] using he, by simpa [qgp] using hi⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, rfl, rfl, pa, fresh, tail⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · let v := mask ^^^ a
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have tailSize := (qcl tail).2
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
          (qgp mask sign a).testBit r = (qgp mask sign' v).testBit r := by
        simp only [qgp, sign, ite_true, v]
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
            by simpa [qgp, sign, hne] using h2,
            by simpa [qgp, sign, hne] using h3⟩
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
    · let v := q1eb op a b
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have vB : v ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
      have tailSize := (qcl tail).2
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
        have hwa : qgp mask sign a = a := by simp [qgp, hsa, hs]
        have hwb : qgp mask sign b = b := by simp [qgp, hsb, hs]
        have hwv : qgp mask sign' v = q1eb op a b := by simp [qgp, s, hs, v]
        cases op
        · exact q61 mask goal _ _ sign sign' a b v (fun _ i => !(a.testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1gx a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1hj a b e i h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
        · exact q61 mask goal _ _ sign sign' a b v (fun e _ => a.testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1i4 a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1ib a b e i h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
      | true =>
        have hwa : qgp mask sign a = mask ^^^ a := by simp [qgp, hsa, hs]
        have hwb : qgp mask sign b = mask ^^^ b := by simp [qgp, hsb, hs]
        have hwv : qgp mask sign' v = mask ^^^ q1eb op a b := by simp [qgp, s, hs, v]
        cases op
        · exact q61 mask goal _ _ sign sign' a b v (fun e _ => (mask ^^^ a).testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1ee mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1cf mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
        · exact q61 mask goal _ _ sign sign' a b v (fun _ i => !((mask ^^^ a).testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1ha mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1h9 mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
theorem q1 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    {ws : List Nat} {sign : Nat → Bool}
    (ok : q17n mask goal chart) (nd : ws.Nodup) (kw : qv mask goal ws.toFinset sign) :
    PackedRect.avOK1Cov (ws.map (fun w => PackedRect.rectW (qky chart (qgp mask sign w)))) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (q13b chart p) (q13b chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (qky chart (qgp mask sign w)))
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
      exact (rectangle _ _ _ _ (qct ok hp) (q13k ok hp) (qct ok hp') (q13k ok hp')
        (qdu ok hn) (q14w ok hn) (qdu ok hn') (q14w ok hn')
        (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt q (by decide)
      have member := (good _ _ (qct ok hp) (q13k ok hp) (qdu ok hn) (q14w ok hn)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (qct ok hp) (q13k ok hp) (qdu ok hn) (q14w ok hn)).2
      change (qgp mask sign (label (q / 12) (q % 12))).testBit (q13b chart (q / 12)) = true ∧
        (qgp mask sign (label (q / 12) (q % 12))).testBit (q13b chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (qky chart (qgp mask sign w)) (q / 12) (q % 12) hp hn
        ((qdn chart _ (by omega)).trans h.1)
        ((qdn chart _ (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1Cov_sound partition
  simpa only [List.map_map, Function.comp_def, part] using hw
def qdg {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem q67 {α : Type} (word : Nat) (cont : Nat → α) :
    qdg word cont = cont word := by cases word <;> rfl
def qam (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => qdg w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem q3k (words : List Nat) (cont : List Nat → Bool) :
    qam words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change qdg w (fun v => qam ws (fun rest => cont (v :: rest))) = _
    rw [q67, ih]
def q36 (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    qdg (fuel - qqa mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        qam (qfu mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            qam (q77 mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                let r := q63 mask needed history.reverse stock
                qam r.1 (fun replay =>
                  decide (r.2 + remNot ≤ boundNb) && decide (replay.length + remaining < lower) &&
                    ws.all (fun w => qhg mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)
theorem q14 (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) :
    q36 target state bound = qbq target state bound := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, mask, stock, lower, goal⟩ := bound
  simp [q36, qbq, q3k, q67, Nat.blt_eq]
def q2p (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => q36 target state bound || later) bounds
theorem qy (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    q2p target bounds state = qb1 target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (q36 target state bound || q2p target bounds state) =
      (qbq target state bound || qb1 target bounds state)
    rw [q14, ih]
def q3o (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (qfd entry))
def qur (mask : Nat) (stock : List Nat) (fuel remNot : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (qm1 stock fuel remNot token) else none
      else (previous (parent - 1)).bind (qgw mask token)) (fuel + 1)) i
def q1hw (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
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
               | some m => saved.2.2.1 == qcb m state.2.2.1
def qde (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      qdg (p &&& w) (fun up =>
        qdg (n &&& w) (fun down =>
          rest up down &&
            qdg (p ^^^ up) (fun offP =>
              qdg (if directed then n else n ^^^ down) (rest offP))))) ws
theorem qj3 {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem qh {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : qde directed ws positive negative = false) :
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
      qdg (positive &&& w) (fun up =>
        qdg (negative &&& w) (fun down =>
          qde directed ws up down &&
            qdg (positive ^^^ up) (fun offP =>
              qdg (if directed then negative else negative ^^^ down)
                (qde directed ws offP))))) = false at fail
    simp only [q67, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p, n, hp, hn, agree⟩ := ih off
      have hp' := qj3 hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply qj3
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
theorem q1l {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : q1gz mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    qde directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : qde directed ws goal (mask ^^^ goal) = false := by
    cases h : qde directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, agree⟩ := qh openPair
  have pm := q47 goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => q47 goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := qk4 live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode, qyd] using agree w (List.mem_toFinset.mp hw))
    simp [qyd, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w, hw, a, b⟩ := qdc live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same
def qhl (ws : List Nat) : Nat → Nat → (Nat × Nat) :=
  List.rec
    (fun p n => if Nat.beq p 0 || Nat.beq n 0 then (0, 0) else (p, n))
    (fun w _ rest p n =>
      if Nat.beq p 0 || Nat.beq n 0 then (0, 0)
      else
        qdg (p &&& w) (fun up =>
          qdg (n &&& w) (fun down =>
            let r1 := rest up down
            qdg (p ^^^ up) (fun offP =>
              let r2 := rest offP n
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))) ws
theorem q2j {ws : List Nat} {positive negative : Nat} :
    (∀ p, (qhl ws positive negative).1.testBit p = true →
      ∃ n, positive.testBit p = true ∧ negative.testBit n = true ∧
        ∀ w ∈ ws, w.testBit p = true → w.testBit n = true) ∧
    (∀ n, (qhl ws positive negative).2.testBit n = true →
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
        else qdg (positive &&& w) (fun up =>
          qdg (negative &&& w) (fun down =>
            let r1 := qhl ws up down
            qdg (positive ^^^ up) (fun offP =>
              let r2 := qhl ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).1.testBit p = true at hp
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, q67, Nat.testBit_or, Bool.or_eq_true] at hp
        rcases hp with h1 | h2
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).1 p h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨n, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).1 p h2
          have hpo := qj3 hp'
          refine ⟨n, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hp
    · intro n hn
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0)
        else qdg (positive &&& w) (fun up =>
          qdg (negative &&& w) (fun down =>
            let r1 := qhl ws up down
            qdg (positive ^^^ up) (fun offP =>
              let r2 := qhl ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).2.testBit n = true at hn
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, q67, Nat.testBit_or, Bool.or_eq_true] at hn
        rcases hn with h1 | h2
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).2 n h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨p, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).2 n h2
          have hpo := qj3 hp'
          refine ⟨p, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hn
theorem q1o {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
        obtain ⟨w, hw, wp, wn⟩ := qdc tail hp hn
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
          cases op <;> simp only [q1eb, Bool.false_eq_true, ite_true, ite_false,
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
              · exact ⟨a, Finset.mem_insert_self .., q1gx a b p n wp wn (by simp [ha])⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q1hj a b p n wp wn (by cases h' : a.testBit n <;> simp_all)⟩
            · by_cases ha : a.testBit p = true
              · exact ⟨a, Finset.mem_insert_self .., q1i4 a b p n wp wn ha⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q1ib a b p n wp wn (by cases h' : a.testBit p <;> simp_all)⟩
          · exact Or.inl ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU), wp, wn⟩
        · exact Or.inr hneg
theorem q83 {mask goal : Nat} {ws : List Nat} {k : Nat}
    (goalMask : q1gz mask goal) (live : LiveWord mask goal k 1 ws.toFinset) :
    let miss := qhl ws goal (mask ^^^ goal)
    qde true ws miss.2 miss.1 = true := by
  dsimp only
  by_contra fail
  have openPair : qde true ws (qhl ws goal (mask ^^^ goal)).2
      (qhl ws goal (mask ^^^ goal)).1 = false := by
    cases h : qde true ws (qhl ws goal (mask ^^^ goal)).2
        (qhl ws goal (mask ^^^ goal)).1 <;> simp_all
  obtain ⟨n1, p2, hn1, hp2, hfall⟩ := qh openPair
  obtain ⟨p1, hp1, hmn1, hall1⟩ := (q2j (ws := ws) (positive := goal) (negative := mask ^^^ goal)).2 n1 hn1
  obtain ⟨n2, hp2g, hmn2, hall2⟩ := (q2j (ws := ws) (positive := goal) (negative := mask ^^^ goal)).1 p2 hp2
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => q47 goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have xn1 := negInfo hmn1
  have xn2 := negInfo hmn2
  obtain ⟨h, hmono, hsep⟩ := q1o live
  have hn1_h : h.testBit n1 = true := by
    rcases hsep p1 n1 (q47 goalMask hp1) hp1 xn1.1 xn1.2 with ⟨w, hw, wp, wn⟩ | ⟨_, h1⟩
    · have := hall1 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h1
  have hp2_h : h.testBit p2 = false := by
    rcases hsep p2 n2 (q47 goalMask hp2g) hp2g xn2.1 xn2.2 with ⟨w, hw, wp, wn⟩ | ⟨h0, _⟩
    · have := hall2 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h0
  have hcont := hmono n1 p2 (fun w hw => by simpa using hfall w (List.mem_toFinset.mp hw)) hn1_h
  simp [hp2_h] at hcont
def qn3 (ws : List Nat) (idx p n seenP seenN : Nat) (acc : Nat × Nat) : Nat × Nat :=
  if Nat.beq p 0 || Nat.beq n 0 then acc
  else match ws with
  | [] => (acc.1 ||| seenP, acc.2 ||| seenN)
  | w :: rest =>
    qdg (p &&& w) fun p1 =>
      qdg (n &&& w) fun n1 =>
        qdg (p ^^^ p1) fun p0 =>
          qdg (n ^^^ n1) fun n0 =>
            let a1 := qn3 rest (idx + 1) p1 n1 seenP seenN acc
            let a2 := qn3 rest (idx + 1) p0 n0 seenP seenN a1
            if Nat.beq seenP 0 && Nat.beq seenN 0 then
              let bit := 1 <<< idx
              let a3 := qn3 rest (idx + 1) p1 n0 bit 0 a2
              qn3 rest (idx + 1) p0 n1 0 bit a3
            else a2
def qc (mask : Nat) (c : { rows : List Nat // rows.length = 24 })
    (fpMask fnMask : Nat) : List Nat → Nat → Nat → (List Nat → Bool) → Bool
  | [], _, _, k => k []
  | w :: rest, idx, ambig, k =>
    if fpMask.testBit idx then
      qdg (PackedRect.rectW (qky c w)) fun rw =>
        qc mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if fnMask.testBit idx then
      qdg (PackedRect.rectW (qky c (mask ^^^ w))) fun rw =>
        qc mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if ambig == 0 then false
    else
      qdg (PackedRect.rectW (qky c w)) fun rwP =>
        qdg (PackedRect.rectW (qky c (mask ^^^ w))) fun rwN =>
          qc mask c fpMask fnMask rest (idx + 1) (ambig - 1) (fun tl => k (rwP :: tl) && k (rwN :: tl))
def q5e (mask goal : Nat) (c : { rows : List Nat // rows.length = 24 }) (ws : List Nat) : Bool :=
  let u := qn3 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)
  if !Nat.beq (u.1 &&& u.2) 0 then true
  else qc mask c u.1 u.2 ws 0 4 (fun rws => !PackedRect.avOK1Cov rws)
theorem q6c {mask : Nat} {all : List Nat} {sign : Nat → Bool} {f : Nat → Nat → Nat}
    {ws : List Nat} {idx p n seenP seenN : Nat} {acc : Nat × Nat}
    (hDrop : all.drop idx = ws)
    (hAcc : (∀ j, acc.1.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, acc.2.testBit j = true → sign (all.getD j 0) = true))
    (hAct : ∀ p' n', p.testBit p' = true → n.testBit n' = true →
      (seenP = 0 ∧ seenN = 0 →
        f p' n' ∈ ws ∧ mask.testBit p' = true ∧ mask.testBit n' = true ∧
        (qgp mask sign (f p' n')).testBit p' = true ∧
        (qgp mask sign (f p' n')).testBit n' = false) ∧
      ((seenP ≠ 0 ∨ seenN ≠ 0) →
        (∀ u ∈ ws, u.testBit p' = u.testBit n') →
        (∀ j, seenP.testBit j = true → sign (all.getD j 0) = false) ∧
        (∀ j, seenN.testBit j = true → sign (all.getD j 0) = true))) :
    (∀ j, (qn3 ws idx p n seenP seenN acc).1.testBit j = true → sign (all.getD j 0) = false) ∧
    (∀ j, (qn3 ws idx p n seenP seenN acc).2.testBit j = true → sign (all.getD j 0) = true) := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! hall
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i; simp [hall i]
  have sepNe {u : Nat} {p' n' : Nat} (hmp : mask.testBit p' = true) (hmn : mask.testBit n' = true)
      (h1 : (qgp mask sign u).testBit p' = true)
      (h2 : (qgp mask sign u).testBit n' = false)
      (heq : u.testBit p' = u.testBit n') : False := by
    cases hs : sign u <;> simp only [qgp, hs, Bool.false_eq_true, ite_false, ite_true,
      Nat.testBit_xor, hmp, hmn, heq] at h1 h2
    · exact Bool.noConfusion (h1.symm.trans h2)
    · exact Bool.noConfusion (h1.symm.trans h2)
  induction ws generalizing idx p n seenP seenN acc with
  | nil =>
    unfold qn3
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
    unfold qn3
    by_cases h0 : (Nat.beq p 0 || Nat.beq n 0) = true
    · simp only [h0, ite_true]; exact hAcc
    · simp only [h0, Bool.false_eq_true, ite_false, q67]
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
      have hA1 : (∀ j, (qn3 rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (qn3 rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).2.testBit j = true →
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
      have hA2 : (∀ j, (qn3 rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (qn3 rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (qn3 rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (qn3 rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).2.testBit j = true →
            sign (all.getD j 0) = true) := by
        apply ih hDrop' hA1
        intro p' n' hp' hn'
        have hp0 := qj3 hp'
        have hn0 := qj3 hn'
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
          have hn0 := qj3 hn'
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
                simp only [qgp, hs, ite_true, Nat.testBit_xor, hmp, hp'.2] at h1
                simp at h1
            exact ⟨fun j hj => by rw [bitTest j hj, hwEq]; exact hsw, fun j hj => by simp at hj⟩)
        apply ih hDrop' hA3
        intro p' n' hp' hn'
        have hp0 := qj3 hp'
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
              simp only [qgp, hs, Bool.false_eq_true, ite_false] at h1
              rw [hp0.2] at h1; simp at h1
          exact ⟨fun j hj => by simp at hj, fun j hj => by rw [bitTest j hj, hwEq]; exact hsw⟩
      · simp only [hsz, ite_false]
        exact hA2
theorem q0 {mask : Nat} {c : { rows : List Nat // rows.length = 24 }}
    {all xs : List Nat} {idx fpMask fnMask ambig : Nat} {sign : Nat → Bool} {k : List Nat → Bool}
    (hDrop : all.drop idx = xs)
    (hMask : (∀ j, fpMask.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, fnMask.testBit j = true → sign (all.getD j 0) = true))
    (hok : qc mask c fpMask fnMask xs idx ambig k = true) :
    k (xs.map (fun w => PackedRect.rectW (qky c (qgp mask sign w)))) = true := by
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
    unfold qc at hok
    cases hfp : fpMask.testBit idx
    · cases hfn : fnMask.testBit idx
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false] at hok
        cases ambig with
        | zero => simp at hok
        | succ ambig =>
          simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false, q67] at hok
          have r := ih hDrop' hok
          rcases Bool.and_eq_true_iff.mp r with ⟨rP, rN⟩
          cases hs : sign w
          · simpa [qgp, hs] using rP
          · simpa [qgp, hs] using rN
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false, ite_true, q67] at hok
        have hs : sign w = true := by rw [← hwEq]; exact hMask.2 idx hfn
        simpa [qgp, hs] using ih hDrop' hok
    · simp only [hfp, ite_true, q67] at hok
      have hs : sign w = false := by rw [← hwEq]; exact hMask.1 idx hfp
      simpa [qgp, hs] using ih hDrop' hok
theorem q7d {mask goal fuel : Nat} {c : { rows : List Nat // rows.length = 24 }} {ws : List Nat}
    (goalMask : q1gz mask goal) (ok : q17n mask goal c) (tight : ws.length = fuel)
    (viable : qjg mask goal (fuel, 1, ws, [])) :
    q5e mask goal c ws = false := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qcl live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 1 ≤ k + 1 at card
  have hk : ws.toFinset.card + 1 = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  obtain ⟨sign, skw⟩ := q1n live hk
  have rectTrue := q1 ok nd skw
  obtain ⟨f, hf, _⟩ := skw
  apply Bool.eq_false_iff.mpr
  intro hbad
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => q47 goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have hU := q6c (all := ws) (sign := sign) (f := f) (ws := ws) (idx := 0)
    (p := goal) (n := mask ^^^ goal) (seenP := 0) (seenN := 0) (acc := (0, 0))
    (by simp) ⟨fun j h => by simp at h, fun j h => by simp at h⟩ (fun p' n' hp' hn' => by
      have pm := q47 goalMask hp'
      have nm := negInfo hn'
      have fspec := hf p' n' pm hp' nm.1 nm.2
      exact ⟨fun _ => ⟨List.mem_toFinset.mp fspec.1, pm, nm.1, fspec.2.1, fspec.2.2⟩,
        fun hne _ => False.elim (hne.elim (fun h => h rfl) (fun h => h rfl))⟩)
  unfold q5e at hbad
  dsimp only at hbad
  by_cases hcon : (Nat.beq ((qn3 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
      (qn3 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0) = false
  · have hne : ((qn3 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qn3 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) ≠ 0 := by
      intro hz; simp [hz] at hcon
    have hex : ∃ j, ((qn3 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qn3 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2).testBit j = true := by
      by_contra! hall
      apply hne; apply Nat.eq_of_testBit_eq; intro i; simp [hall i]
    obtain ⟨j, hj⟩ := hex
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact Bool.noConfusion ((hU.1 j hj.1).symm.trans (hU.2 j hj.2))
  · have hzt : Nat.beq ((qn3 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qn3 ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0 = true := by
      cases h : Nat.beq _ 0 <;> simp_all
    simp only [hzt, Bool.not_true, Bool.false_eq_true, ite_false] at hbad
    have contra := q0 (all := ws) (idx := 0) (by simp) hU hbad
    simp [rectTrue] at contra
def q7j (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      qdg tag.1 (fun up => qdg tag.2 (fun down =>
        next (fun tail => k ((up, down) :: tail))))) tags) use
theorem q2v (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    q7j tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a, b⟩ := tag
    change qdg a (fun up => qdg b (fun down =>
      q7j rest (fun tail => use ((up, down) :: tail)))) = _
    simp only [q67, ih]
def qt (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2
def qbp (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))
def q8r (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0, 0, 0))
    (fun tag _ more k =>
      qdg (qt directed full tag) (fun column =>
        more (fun acc =>
          qdg (acc.1 ||| column) (fun once =>
            qdg (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              qdg (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once, twice, thrice)))))))
    tags) use
theorem q2w (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : q8r directed full tags use =
    use (tags.foldr (fun tag acc => qbp acc (qt directed full tag)) (0, 0, 0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change qdg (qt directed full tag) (fun column =>
      q8r directed full tags (fun acc =>
        qdg (acc.1 ||| column) (fun once =>
          qdg (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            qdg (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once, twice, thrice)))))) = _
    simp only [q67, ih]
    rfl
def qj8 (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      qdg (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset + shift))) 8) value 0
def q6n (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else qt directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else qt directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  qdg ((rest ||| qt directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [q1gv sample.1 18 (qj8 missing)])
def qat (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)
theorem qbn {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : q1gz mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : qat mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code, _, check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := qk4 live ((q47 masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, qyd] using pair)
    simp [qyd, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word, mem, on, off⟩ := qdc live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode, on, off] at pair
def q15u (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           !qde true ws goal (mask ^^^ goal) ||
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (qky c)))
            else false)
         else
           !qde false ws goal (mask ^^^ goal) ||
           cut state ||
           (if remNot == 1 then
              (let miss := qhl ws goal (mask ^^^ goal)
               !qde true ws miss.2 miss.1) ||
              (if ws.length == fuel then
                 chart.any (fun c => q5e mask goal c ws)
               else false)
            else false))))
def q9r (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (qky c)))
            else false) ||
           !qde true ws goal (mask ^^^ goal)
         else
           cut state ||
           (if remNot == 1 then
              (if ws.length == fuel then
                 chart.any (fun c => q5e mask goal c ws)
               else false) ||
              (let miss := qhl ws goal (mask ^^^ goal)
               !qde true ws miss.2 miss.1)
            else false) ||
           !qde false ws goal (mask ^^^ goal))))
theorem q26 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    q9r mask goal chart cut state = q15u mask goal chart cut state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  unfold q9r q15u
  dsimp only
  congr 1; congr 1; congr 1
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true]
    cases qde true ws goal (mask ^^^ goal) <;> cases cut (fuel, 0, ws, history) <;> simp
  | succ r =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false]
    cases r with
    | zero =>
      simp only [beq_self_eq_true, ite_true]
      cases qde false ws goal (mask ^^^ goal) <;> cases cut (fuel, 1, ws, history) <;>
        cases (if ws.length == fuel then chart.any (fun c => q5e mask goal c ws) else false) <;>
        cases qde true ws (qhl ws goal (mask ^^^ goal)).2 (qhl ws goal (mask ^^^ goal)).1 <;> simp
    | succ r =>
      cases qde false ws goal (mask ^^^ goal) <;> cases cut (fuel, r + 2, ws, history) <;> simp
def qbf (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1
def qig (n fuel remNot token : Nat) : Bool :=
  let op := token / 4 % 3
  let nextRem := if op == 2 then remNot - 1 else remNot
  qbf n op (token % 4) + nextRem > (fuel - 1) + 1
def q1dt (ws : List Nat) (op keep x y : Nat) : List Nat :=
  qvw (op == 2 || keep.testBit 1) y (qvw (keep.testBit 0) x ws)
def qfa (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x
def q4t (mask : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (a b op keep x y out : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, remNot, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    let nextRem := if op == 2 then remNot - 1 else remNot
    some (fuel - 1, nextRem, qh1 out (q1dt ws op keep x y), (out, x, y) :: history)
theorem q19 {mask a b op keep : Nat} {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.2.1.getD a 0
    let y := state.2.2.1.getD b 0
    q4t mask state a b op keep x y (qfa mask op x y) =
      qgw mask (qqi a b op keep) state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨keepEq, opEq, aEq, bEq⟩ := q3e (a := a) hb hop hk
  simp only [qgw, keepEq, opEq, aEq, bEq]
  rfl
def qew (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, q1gv positive width i, q1gv negative width i) :: next (i + 1)) stock) 0
def qij (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token
def qit (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank
def qch (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank
def qjw (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4 * 3 * 64)) (0, 0, 0)
  let y := bank.getD (token / (4 * 3) % 64) (0, 0, 0)
  let tag := (qfa mask op x.1 y.1, qfa full op x.2.1 y.2.1, qfa full op x.2.2 y.2.2)
  qch tag (qit (op == 2 || keep.testBit 1) y.1 (qit (keep.testBit 0) x.1 bank))
def qbw (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then qij root token
      else qjw mask (qyb width) token (previous (parent - 1))) (fuel + 1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags
def qdy (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& qyb 512) ||| (tail <<< 512)) ws
def qb2 (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n
def qgt (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512 * a)) ||| (if right then 0 else 1 <<< (512 * b))
def q8l (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    qdg code (fun code =>
      qdg (code &&& 511) (fun p =>
        qdg (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))
theorem qg7 {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (qdy ws).testBit (512 * i + row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& qyb 512) ||| (qdy ws <<< 512)).testBit (512 * i + row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [qyb, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512 * i.succ + row := by omega
      have offset : 512 * i.succ + row - 512 = 512 * i + row := by omega
      have past : ¬ 512 * i.succ + row < 512 := by omega
      simp [crossed, offset, qyb, Nat.testBit_two_pow_sub_one, past, ih hi]
theorem qfz {length i : Nat} (inside : i < length) :
    (qb2 length).testBit (512 * i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (qb2 length <<< 512)).testBit (512 * i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512 * i.succ := by omega
      have offset : 512 * i.succ - 512 = 512 * i := by omega
      simp [crossed, offset, ih hi]
def q1h (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat))
    (tags : List (Nat × Nat)) : Bool :=
  let (fuel, remNot, ws, _) := state
  let n := ws.length
  (n ≤ 64) && (remNot != 0 || !ws.contains goal) &&
  qdg (qdy ws) (fun packed =>
    qdg (qb2 n) (fun marks =>
      q7j tags (fun tags =>
    qdg (qyb sample.2) (fun full =>
      q8r false full tags (fun normal =>
        q8r true full tags (fun tight =>
          let visit := fun a b op retains =>
            qdg (ws.getD a 0) (fun x =>
              qdg (ws.getD b 0) (fun y =>
                qdg (qfa mask op x y) (fun out =>
                  if out == 0 || out == mask || ws.contains out then true else
                    let xs := tags.getD a (0, 0)
                    let ys := tags.getD b (0, 0)
                    qdg (qfa full op xs.1 ys.1) (fun up =>
                      qdg (qfa full op xs.2 ys.2) (fun down =>
                        let nextRem := if op == 2 then remNot - 1 else remNot
                        let directed := nextRem == 0
                        qqy 0 retains (fun keep =>
                          let token := qqi a b op keep
                          if qig n fuel remNot token then true else
                            let pairs := q6n sample full normal tight xs ys (up, down) directed op keep
                            let erased := qgt a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                            if q8l mask goal packed marks erased out directed pairs then true
                            else match q4t mask state a b op keep x y out with
                            | none => true
                            | some (cfuel, crem, cws, chist) => qam cws (fun forced =>
                              let child := (cfuel, crem, forced, chist)
                              reference token child || q9r mask goal chart cut child)))))))
          if remNot == 0 then
            let binRet := if n > fuel then 1 else if n == fuel then 3 else 4
            qqy 0 n (fun a =>
              qqy (a + 1) (n - (a + 1)) (fun b =>
                qqy 0 2 (fun op => visit a b op binRet)))
          else
            let r := remNot - 1
            let unRet := if n + r > fuel then 0 else if n + r == fuel then 1 else 2
            let binRet := if n + r > fuel then 0 else if n + r == fuel then 1 else if n + r + 1 == fuel then 3 else 4
            qqy 0 n (fun a =>
              visit a a 2 unRet && qqy (a + 1) (n - (a + 1)) (fun b =>
                qqy 0 2 (fun op => visit a b op binRet)))))))))
def qjh (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem q64 {mask : Nat} {ws : List Nat} (ok : qjh mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, q1gz mask w := by
  simp only [qjh, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
def qdo (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat))))
    (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, remNot, ws, history) => qam ws (fun forced =>
      qjh mask forced && q1h mask goal chart cut
        (q1hw count states moves links (i + 1)) (fuel, remNot, forced, history) sample (tags i))
def qaf (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel remNot : Nat) : Bool :=
  qqy 0 (2 ^ stock.length) fun token =>
    let state := qm1 stock fuel remNot token
    !q3o witnesses state.2.2.1 || q15u mask goal chart cut state || reference token state
theorem qc7 {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q1gz mask goal) (chartOK : ∀ c, chart = some c → q17n mask goal c)
    (viable : qjg mask goal state) (noCut : cut state = false) :
    q15u mask goal chart cut state = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  have ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qcl live).2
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
      simp [q15u, fit0, hm]
    · have dir := q1l (directed := true) masked live (fun _ => rfl)
      by_cases tight : ws.length = fuel + 1
      · have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (qky c))) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qjg mask goal (fuel, 0, ws, []) := viable
            have ok := qiz (chartOK c opt) tight vt
            simp [ok]
        simp [q15u, fit0, hz, tight, dir, noCut, noChart]
      · simp [q15u, fit0, hz, tight, dir, noCut]
  | succ rem =>
    have hpos : fuel ≠ 0 := by
      intro hz; subst hz
      have kz : k = 0 := by omega
      subst k
      obtain ⟨h0, _, _⟩ := live
      exact Nat.succ_ne_zero rem h0
    have hne0 : (rem + 1 == 0) = false := by simp
    have hne0' : (rem + 1 != 0) = true := by simp
    have sep := q1l (directed := false) masked live (by simp)
    cases rem with
    | zero =>
      have ch1 := q83 masked live
      by_cases tight : ws.length = fuel
      · have noChart : chart.any (fun c => q5e mask goal c ws) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qjg mask goal (fuel, 1, ws, []) := viable
            have ok := q7d masked (chartOK c opt) tight vt
            simp [ok]
        simp [q15u, fit, hpos, tight, sep, ch1, noCut, noChart]
      · simp [q15u, fit, hpos, tight, sep, ch1, noCut]
    | succ rem =>
      simp [q15u, fit, hpos, sep, noCut]
theorem q2y (w : Nat) (ws : List Nat) :
    (qh1 w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: qh1 w ws).length = _
    split <;> simp [ih]
theorem q8x (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (qvw keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [qvw]
theorem qd9 {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qgw mask token state = some child)
    (wide : qig state.2.2.1.length state.1 state.2.1 token = true) :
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
  let rest := qvw b y (qvw a x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then remNot == 0 || i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qh1 z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qh1 z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  rw [← eq]
  change (qh1 z rest).length + nextRem > fuel - 1 + 1
  rw [q2y]
  have h1 := q8x a x ws
  have h2 := q8x b y (qvw a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 + nextRem > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
theorem qi0 {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ qvw keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [qvw, nd.mem_erase_iff, and_comm] using h
  · simpa [qvw] using h
theorem qdt {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (qvw keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd
theorem qa {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : q8l mask goal (qdy ws) (qb2 ws.length)
      (qgt a b left right) out directed pairs = true) :
    qat mask goal directed
      (out :: qvw right (ws.getD b 0) (qvw left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code, mem, verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code, mem, ?_⟩
  simp only [q67, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp, hn⟩, neg⟩, List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := qi0 (qdt nd left (ws.getD a 0)) later
  have leftMem := qi0 nd rightMem.1
  obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (qgt a b left right).testBit (512 * i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512 * j)).testBit (512 * i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512 * j ≠ 512 * i by omega]
    simp [qgt, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := qb2 ws.length
  let signal := qdy ws
  have mark : marks.testBit (512 * i) = true := qfz inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512 * i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, qg7 inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512 * i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ qgt a b left right)).testBit (512 * i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px, nx, pt, nt, Nat.testBit_and, Nat.testBit_xor, mark, omitted, p, n] at h ⊢
theorem qck {mask goal a b op keep out : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q1gz mask goal) (viable : qjg mask goal child)
    (parent : state.2.2.1.Nodup) (eval : q4t mask state a b op keep
      (state.2.2.1.getD a 0) (state.2.2.1.getD b 0) out = some child) (pairs : List Nat) :
    q8l mask goal (qdy state.2.2.1) (qb2 state.2.2.1.length)
      (qgt a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      ((if op == 2 then state.2.1 - 1 else state.2.1) == 0) pairs = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := qa parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := q1dt ws op keep x y
  let nextRem := if op == 2 then remNot - 1 else remNot
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qh1 out bank, (out, x, y) :: history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h, h'] at eval
  have eq : (fuel - 1, nextRem, qh1 out bank, (out, x, y) :: history) = child := by simpa [h, h'] using eval
  subst child
  obtain ⟨nd, k, cap, live⟩ := viable
  have same : (out :: bank).toFinset = (qh1 out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, q7m]
  have openBank := qbn (pairs := pairs) (directed := nextRem == 0) masked
    (show LiveWord mask goal k nextRem (out :: bank).toFinset by rwa [same])
    (fun h0 => beq_iff_eq.mp h0)
  exact Bool.noConfusion (closed.symm.trans openBank)
theorem qid {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {ref : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : q1h mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : qgw mask (qqi a b op keep) state = some child)
    (masked : q1gz mask goal) (viable : qjg mask goal child) (nd : state.2.2.1.Nodup)
    (openChild : q15u mask goal chart cut child = false) :
    ref (qqi a b op keep) child = true := by
  have narrow : qig state.2.2.1.length state.1 state.2.1 (qqi a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := qd9 eval h
    obtain ⟨f, rn, w, path⟩ := child
    simp [q15u, tooMany] at openChild
  have openChild' : q9r mask goal chart cut child = false := by
    rwa [q26]
  have fuelPos : 0 < state.1 := by
    obtain ⟨f, rn, w, h⟩ := state
    change 0 < f
    by_contra hf
    have hf0 : f = 0 := by omega
    simp [qgw, hf0] at eval
  obtain ⟨fuel, remNot, ws, history⟩ := state
  dsimp only at ha legal eval nd narrow fuelPos
  have notStale : ∀ {x y out : Nat},
      q4t mask (fuel, remNot, ws, history) a b op keep x y out = some child →
      (out == 0 || out == mask || ws.contains out) = false := by
    intro x y out hd
    by_contra hst
    have hst' : (out == 0 || out == mask || ws.contains out) = true := by
      cases h : (out == 0 || out == mask || ws.contains out) <;> simp_all
    unfold q4t at hd
    simp only [q4t] at *
    simp at hd
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hst'
    rcases hst' with (h | h) | h <;> simp_all
  have tbSmall : (0 : Nat).testBit 0 = false ∧ (0 : Nat).testBit 1 = false ∧
      (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧
      (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧
      (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
  simp only [q1h, q2v, q67, q2w,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have body := checked.2
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true] at body
    rcases legal with ⟨_, _, hne, _⟩ | ⟨ab, hb, hop, hk⟩
    · exact False.elim (hne rfl)
    · have fields := q19 (mask := mask) (state := (fuel, 0, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qbf ws.length op keep ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q3e (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qbf ws.length op keep ≤ fuel - 1 + 1 := by
          simpa [qig, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length > fuel then 1 else if ws.length == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qbf, hop2, Bool.false_or] at hfit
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
      have atA := qdb body (i := a) (Nat.zero_le _) (by simpa using ha)
      have atB := qdb atA (i := b) (by omega) (by omega)
      have atOp := qdb atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qdb atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qck (state := (fuel, 0, ws, history)) masked viable nd direct
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q3k, early, openChild', Bool.or_false] using atKeep
  | succ rem =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false] at body
    have atA := qdb body (i := a) (Nat.zero_le _) (by simpa using ha)
    rcases Bool.and_eq_true_iff.mp atA with ⟨unary, binary⟩
    rcases legal with ⟨rfl, rfl, _, hk⟩ | ⟨ab, hb, hop, hk⟩
    · have fields := q19 (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := a) (op := 2) (keep := keep) (by omega) (by decide) (by omega)
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qbf ws.length 2 keep + rem ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q3e (a := a) (by omega : a < 64) (by decide : 2 < 3) (by omega : keep < 4)
        have h : qbf ws.length 2 keep + rem ≤ fuel - 1 + 1 := by
          simpa [qig, ke, oe] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0 else if ws.length + (rem + 1 - 1) == fuel then 1 else 2) := by
        simp only [qbf, beq_self_eq_true, Bool.true_or, ite_true, Nat.sub_zero] at hfit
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
      have atKeep := qdb unary (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qck (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q3k, early, openChild', Bool.or_false] using atKeep
    · have fields := q19 (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qbf ws.length op keep + (rem + 1) ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q3e (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qbf ws.length op keep + (rem + 1) ≤ fuel - 1 + 1 := by
          simpa [qig, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0
          else if ws.length + (rem + 1 - 1) == fuel then 1
          else if ws.length + (rem + 1 - 1) + 1 == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qbf, hop2, Bool.false_or] at hfit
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
      have atB := qdb binary (i := b) (by omega) (by omega)
      have atOp := qdb atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qdb atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qck (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q3k, early, openChild', Bool.or_false] using atKeep
theorem q50 {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qgw mask token state = some child)
    (masked : ∀ w ∈ state.2.2.1, q1gz mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.2.1, q1gz mask w := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := qvw (op == 2 || keep.testBit 1) y (qvw (keep.testBit 0) x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qh1 z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qh1 z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega, ?_⟩
  have read (i : Nat) : q9a mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : q1gz mask z := by
    apply qk0 masked
    unfold z
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inl rfl⟩
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inr rfl⟩
    · exact Or.inl ⟨x, read _, rfl⟩
  intro w hw
  rcases q7m.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply qjd (keep.testBit 0) x ws w
    exact qjd (op == 2 || keep.testBit 1) y _ w other
def qkc (mask goal : Nat) (width : Nat)
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, q18j mask goal select ∧
      ∀ w, q1gz mask w → q1a4 m w = q18n select w
def q14a (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) :
    Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray
def qd {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& qyb width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q1a4 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q1a4 move mask = mask ∧ q1a4 move goal = goal
def q2q {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& qyb width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q1a4 move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q1a4 move mask = mask ∧ q1a4 move goal = goal)
theorem qi {width : Nat} {mask goal : Nat}
    {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : q2q mask goal entry = true) : qd mask goal entry := by
  rcases entry with ⟨move, select, inverse⟩
  unfold qd
  exact of_decide_eq_true ok
theorem q2s {width : Nat} {mask goal : Nat}
    {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (q2q mask goal) = true) :
    qkc mask goal width (q14a cert) := by
  intro i m get
  simp only [q14a, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move, select, inverse⟩
    obtain ⟨left, right, bm, gm, basis, mm, mg⟩ :=
      qi (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, q3i left right bm gm basis mm mg⟩
theorem qno {mask goal : Nat} {width count : Nat}
    {states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : q1gz (qyb width) mask)
    (valid : qkc mask goal width moves)
    (masked : ∀ w ∈ state.2.2.1, q1gz mask w)
    (ok : q1hw count states moves links parent token state = true)
    {k : Nat} (live : LiveWord mask goal k state.2.1 state.2.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧ saved.2.1 = state.2.1 ∧
      LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  unfold q1hw at ok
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
          have same : saved.2.2.1 = qcb m state.2.2.1 := beq_iff_eq.mp last
          rw [same, qk3 (fun w hw => agree w (masked w hw))]
          exact q2r auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
theorem qfn {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : q1gz (qyb width) mask)
    (goalMask : q1gz mask goal)
    (chartOK : ∀ c, chart = some c → q17n mask goal c)
    (cutSound : ∀ s, qjg mask goal s → cut s = false)
    (autos : qkc mask goal width moves)
    (verified : qqy 0 count (qdo mask goal chart cut count
      (qur mask stock fuel remInit forest) moves links sample tags) = true) :
    ∀ cap i saved, i < count → qur mask stock fuel remInit forest i = some saved →
      saved.1 = cap → ∀ k, k ≤ cap → ¬LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k kBound live
    rcases s with ⟨remaining, remNot, words, history⟩
    let s : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, remNot, words, history)
    let states := qur mask stock fuel remInit forest
    change states i = some s at stateEq
    have checked := qdb verified (Nat.zero_le i) (by simpa using iBound)
    change qdo mask goal chart cut count states moves links sample tags i = true at checked
    simp only [qdo, stateEq, q3k, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := q64 checked.1
    have ok := checked.2
    have viable : qjg mask goal s := ⟨nd, k, sFuel ▸ kBound, live⟩
    have scanned := ok
    simp only [q1h, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases qcd wide viable with ⟨hr0, hit⟩ | ⟨child, possible, cv⟩
    · change remNot = 0 at hr0
      have hmem : words.contains goal = true := List.contains_iff_mem.mpr hit
      change (remNot != 0 || !words.contains goal) = true at absent
      rw [hr0, hmem] at absent
      simp at absent
    obtain ⟨a, b, op, keep, ha, legal, eval⟩ := possible
    have r := qid ok ha legal eval goalMask cv nd (qc7 goalMask chartOK cv (cutSound _ cv))
    have ⟨less, cm⟩ := q50 eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, _, tail⟩ :=
      qno maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' fits tail
theorem qeh {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1gz (qyb width) mask)
    (goalMask : q1gz mask goal)
    (chartOK : ∀ c, chart = some c → q17n mask goal c)
    (autos : qkc mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1gz mask w) (stockNd : stock.Nodup)
    (known : q1i0 bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qaf mask goal chart (q2p goal bounds) witnesses
      (q1hw count (qur mask stock fuel remInit forest) moves links 0)
      stock fuel remInit = true)
    (nodeCheck : qqy 0 count (qdo mask goal chart (q2p goal bounds)
      count (qur mask stock fuel remInit forest) moves links sample tags) = true)
    {k : Nat} {S : Finset Nat} (hk : k ≤ fuel) (sub : ∀ w ∈ S, w ∈ stock)
    (ess : ∀ entry ∈ witnesses, qfd entry ∈ S)
    (live : LiveWord mask goal k remInit S) : False := by
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token, tokenBound, eq⟩ := qpg stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := qm1 stock fuel remInit token
  have eq' : state.2.2.1.toFinset = S := eq
  have v : qjg mask goal state := ⟨(q2z stock token).nodup stockNd, k, hk, by rwa [eq']⟩
  have cutOpen (s : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (h : qjg mask goal s) :
      q2p goal bounds s = false := by
    rw [qy]
    exact q10 known submasks h
  have openRoot := qc7 goalMask chartOK v (cutOpen _ v)
  have allowed : q3o witnesses state.2.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact ess entry mem
  have checked := qdb rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!q3o witnesses state.2.2.1 || q15u mask goal chart (q2p goal bounds) state ||
    q1hw count (qur mask stock fuel remInit forest) moves links 0 token state) = true at checked
  simp only [allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := qfn maskBounds goalMask chartOK cutOpen autos nodeCheck
  have still : LiveWord mask goal k remInit state.2.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.2.1, q1gz mask w := by
    intro w hw
    exact stockMasked _ ((q2z stock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, _, plan⟩ := qno maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k hk plan
theorem qcf {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1gz (qyb width) mask)
    (goalMask : q1gz mask goal) (proper : qih mask goal)
    (chartOK : ∀ c, chart = some c → q17n mask goal c)
    (autos : qkc mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1gz mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (q6d mask goal stock) = true)
    (known : q1i0 bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qaf mask goal chart (q2p goal bounds) witnesses
      (q1hw count (qur mask stock fuel 0 forest) moves links 0)
      stock fuel 0 = true)
    (nodeCheck : qqy 0 count (qdo mask goal chart (q2p goal bounds)
      count (qur mask stock fuel 0 forest) moves links sample tags) = true) :
    q1hu 0 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q1p stockMasked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  exact qeh maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
    (by omega) sub (fun e he => q2 (List.all_eq_true.mp essential e he) sub live) live
theorem qkb {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1gz (qyb width) mask)
    (goalMask : q1gz mask goal) (proper : qih mask goal)
    (chartOK : ∀ c, chart = some c → q17n mask goal c)
    (autos : qkc mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1gz mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (qgx mask goal stock) = true)
    (mono : q1hu 0 mask stock goal (fuel + 1))
    (known : q1i0 bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qaf mask goal chart (q2p goal bounds) witnesses
      (q1hw count (qur mask stock fuel 1 forest) moves links 0)
      stock fuel 1 = true)
    (nodeCheck : qqy 0 count (qdo mask goal chart (q2p goal bounds)
      count (qur mask stock fuel 1 forest) moves links sample tags) = true) :
    q1hu 1 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q1p stockMasked build hit proper
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · have pf : ¬qka mask goal := by
      unfold qka; rw [goalMask]; exact fun h => h.elim proper.1 proper.2
    have sm : mask &&& mask = mask := by simp
    obtain ⟨n, hn, built⟩ := qbo live mask sm pf
    have starts : ∀ w ∈ q66 mask S, q9a mask stock w := by
      intro w hw
      simp only [q66, qcm, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [stockMasked _ (sub _ hx)]
        exact Or.inr (Or.inr (sub _ hx))
    obtain ⟨ys, len, built', out⟩ := q2o built starts
    rw [goalMask] at out
    have lo := mono ys built' out
    omega
  · exact qeh maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
      (by omega) sub (fun e he => qk (List.all_eq_true.mp essential e he) sub live) live
def q4s (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := q1gv index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let code := q1gv data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid + 1) hi
      else none) trials) offset (offset + size)
def q3l (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem qb {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, q1gz mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
theorem q15 {ws : List Nat}
    (h : (ws.dedup.length == ws.length) = true) : ws.Nodup :=
  List.nodup_iff_length_dedup_eq.mpr (beq_iff_eq.mp h)
theorem q39 {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => qhg oldMask old (rename w)) = true) :
    ∀ w ∈ new, q9a oldMask old (rename w) := by
  intro w hw
  exact q2x.mp (List.all_eq_true.mp h w hw)
def qje {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def q1d9 {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [qje bank g]
theorem qkf {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem qpe {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem q10l {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem qia {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (qje bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [qje, PEqualNP.CircuitLowerBounds.GateOp.eval, qpe, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qkf bank i.val k
  · simp only [qje, PEqualNP.CircuitLowerBounds.GateOp.eval, q10l, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qkf bank i.val k
  · simp only [qje, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, qkf]
theorem qem {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl q1d9 bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (q1d9 bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [q1d9, List.map_append, List.map_cons, List.map_nil,
        qia bank i g (hfan g List.mem_cons_self).1]
    rw [ih (q1d9 bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
theorem q6 {mask w : Nat} {bank : List Nat}
    (av : q9a mask bank w) : qca mask bank w :=
  ⟨w, w, av, av, Or.inl (by simp)⟩
theorem q3g {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op = .and ∨ g.op = .or) (hlen : g.inputs.length ≤ 2) :
    qca (qyb rows) (bank.map BitVec.toNat) (qje bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  have zeroAv : q9a (qyb rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : q9a (qyb rows) (bank.map BitVec.toNat) (qyb rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact q6 (by simpa [qje, qyb] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact q6 (by simpa [qje] using q44 bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, q44 bank a, q44 bank b,
            Or.inl (by simp [qje, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact q6 (by simpa [qje] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact q6 (by simpa [qje] using q44 bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, q44 bank a, q44 bank b,
            Or.inr (by simp [qje, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
theorem q60 {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate) (hop : g.op = .not) :
    qeu (qyb rows) (bank.map BitVec.toNat) (qje bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  subst hop
  have zeroAv : q9a (qyb rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  cases ins with
  | nil => exact ⟨0, zeroAv, by simpa [qje] using q1ho (0 : BitVec rows)⟩
  | cons a _ => exact ⟨_, q44 bank a, by simpa [qje] using q1ho (bank.getD a 0)⟩
theorem qk6 {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate) (nb : Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2)
    (hnot : (gs.filter fun g => @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.not)
      (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb) :
    ∃ vs, vs.length = gs.length ∧ qel (qyb rows) (bank.map BitVec.toNat) nb vs ∧
      ∀ v ∈ gs.foldl q1d9 bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  letI : DecidableEq PEqualNP.CircuitLowerBounds.GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  induction gs generalizing bank nb with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := qje bank g
    have hg := hfan g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, g'.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g'.inputs.length ≤ 2 := fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')
    have hop := hg.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have eq : (q1d9 bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [q1d9, v]
    have swapSup : ∀ u ∈ bank.map BitVec.toNat ++ [v.toNat],
        q9a (qyb rows) (v.toNat :: bank.map BitVec.toNat) u := by
      intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    rcases hop with hAnd | hOr | hNot
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hAnd] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (q1d9 bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qel (qyb rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        q9h swapSup build
      have gm := q3g bank g (Or.inl hAnd) hg.2
      refine ⟨v.toNat :: xs, by simp [len], ?_, ?_⟩
      · cases nb with
        | zero => exact ⟨gm, b'⟩
        | succ nb => exact Or.inl ⟨gm, b'⟩
      · intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hOr] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (q1d9 bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qel (qyb rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        q9h swapSup build
      have gm := q3g bank g (Or.inr hOr) hg.2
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
        obtain ⟨xs, len, build, sub⟩ := ih (q1d9 bank g) nb hrest hnot'
        rw [eq] at build
        have b' : qel (qyb rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
          q9h swapSup build
        have gn := q60 bank g hNot
        refine ⟨v.toNat :: xs, by simp [len], Or.inr ⟨gn, b'⟩, ?_⟩
        intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem qev {nb m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : q1hu nb m1 b1 g1 min) : q1hu nb m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h
theorem qe7 {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl q1d9 raw).getD C.output 0 = goal := by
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
  have hbits := qem raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← qkf]
theorem q6t {n m nb : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : q1hu nb (qyb (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ nb ∧ C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hnot, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := qk6 raw C.gates nb hfan hnot
  let eb := C.gates.foldl q1d9 raw
  have same : eb.getD C.output 0 = goal := qe7 raw goal A hRaw hGoal C hfan hrep
  have av : q9a (qyb (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega
theorem qe {nb mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : q1hu nb mask stock goal min) : q1hu nb mask raw goal min := by
  have hs : ∀ w ∈ raw, q9a mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  exact qe1 bound hs
theorem qhm {m g w : Nat} : qkc m g w #[] := fun _ _ h => by simp at h
theorem qvt {m t : Nat} (h : (!(t == 0) && !(t == m)) = true) : qih m t := by
  have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨fun e => by simp [e] at h1, fun e => by simp [e] at h2⟩
theorem qiw {m : Nat} {bs : List (Nat × Nat × List Nat × Nat × Nat)}
    (h : bs.all (fun b => m &&& b.2.1 == b.2.1) = true) : ∀ b ∈ bs, m &&& b.2.1 = b.2.1 :=
  fun b hb => beq_iff_eq.mp (List.all_eq_true.mp h b hb)
theorem q1i6 {r nb om nm src dst min : Nat} {bank roots : List Nat}
    (f : Fin r → Fin r) (o : q1hu nb om bank src min)
    (h : ((q18n f nm == om) && (q18n f dst == src) && roots.all (fun w => qhg om bank (q18n f w))) = true := by decide +kernel) :
    q1hu nb nm roots dst min := by
  have ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h0, h2⟩ := (Bool.and_eq_true _ _).mp h1
  exact q5 f o (beq_iff_eq.mp h0) (beq_iff_eq.mp h2) (q39 h3)
theorem q1gq {m t min : Nat} {st : List Nat} (w : List (Nat × Nat × Nat))
    (h : ((!(t == 0) && !(t == m)) && st.all (fun x => x &&& m == x) && w.all (q6d m t st)) = true := by decide +kernel)
    (hb : min ≤ (w.map qfd).toFinset.card - 1 := by decide +kernel) :
    q1hu 0 m st t min := by
  have ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h0, h2⟩ := (Bool.and_eq_true _ _).mp h1
  exact q8 (witnesses := w) (qvt h0) (qb h2) h3 hb
theorem q1fa {m t min cut cg prior : Nat} {st cs : List Nat} (w : List (Nat × Nat × Nat))
    (kn : q1hu 0 cut cs cg prior)
    (h : ((!(t == 0) && !(t == m)) && st.all (fun x => x &&& m == x) && w.all (q6d m t st) && (m &&& cut == cut) && (!((t &&& cut) == 0) && !((t &&& cut) == cut)) && st.all (fun x => qhg cut cs (x &&& cut)) && (t &&& cut == cg)) = true := by decide +kernel)
    (hb : min ≤ prior + (q1f3 cut (w.map qfd).toFinset).card := by decide +kernel) :
    q1hu 0 m st t min := by
  have ⟨h0, hcg⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h1, h6⟩ := (Bool.and_eq_true _ _).mp h0
  have ⟨h2, h5⟩ := (Bool.and_eq_true _ _).mp h1
  have ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h2
  have ⟨h7, h8⟩ := (Bool.and_eq_true _ _).mp h3
  have ⟨h9, h10⟩ := (Bool.and_eq_true _ _).mp h7
  have e : cg = t &&& cut := (beq_iff_eq.mp hcg).symm
  exact ql (witnesses := w) (cut := cut) (qvt h9) (qb h10) h8 (beq_iff_eq.mp h4) (qvt h5) (q39 (old := cs) h6) (e ▸ kn) hb
theorem q1hh {m g width fuel count : Nat} {st : List Nat}
    {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : Nat → Nat × Nat} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : Nat → Nat → Option (Nat × Nat)} {sample : Nat × Nat}
    {tags : Nat → List (Nat × Nat)}
    {bs : List (Nat × Nat × List Nat × Nat × Nat)} {w : List (Nat × Nat × Nat)}
    (autos : qkc m g width moves) (kn : q1i0 bs)
    (rc : qaf m g chart (q2p g bs) w (q1hw count (qur m st fuel 0 forest) moves links 0) st fuel 0 = true)
    (nc : qqy 0 count (qdo m g chart (q2p g bs) count (qur m st fuel 0 forest) moves links sample tags) = true)
    (h : ((m &&& qyb width == m) && (g &&& m == g) && (!(g == 0) && !(g == m)) && qiv m g chart && st.all (fun x => x &&& m == x) && (st.dedup.length == st.length) && w.all (q6d m g st) && bs.all (fun b => m &&& b.2.1 == b.2.1)) = true := by decide +kernel) :
    q1hu 0 m st g (fuel + 1) := by
  have ⟨h1, h8⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h2, h7⟩ := (Bool.and_eq_true _ _).mp h1
  have ⟨h3, h6⟩ := (Bool.and_eq_true _ _).mp h2
  have ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h3
  have ⟨h9, h10⟩ := (Bool.and_eq_true _ _).mp h4
  have ⟨h11, h12⟩ := (Bool.and_eq_true _ _).mp h9
  have ⟨h13, h14⟩ := (Bool.and_eq_true _ _).mp h11
  exact qcf (beq_iff_eq.mp h13) (beq_iff_eq.mp h14) (qvt h12) (qcc h10) autos (qb h5) (q15 h6) h7 kn (qiw h8) rc nc
theorem q1he {m g width fuel count prior : Nat} {st : List Nat}
    {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : Nat → Nat × Nat} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : Nat → Nat → Option (Nat × Nat)} {sample : Nat × Nat}
    {tags : Nat → List (Nat × Nat)}
    {bs : List (Nat × Nat × List Nat × Nat × Nat)} {w : List (Nat × Nat × Nat)}
    (autos : qkc m g width moves) (mo : q1hu 0 m st g prior) (kn : q1i0 bs)
    (rc : qaf m g chart (q2p g bs) w (q1hw count (qur m st fuel 1 forest) moves links 0) st fuel 1 = true)
    (nc : qqy 0 count (qdo m g chart (q2p g bs) count (qur m st fuel 1 forest) moves links sample tags) = true)
    (h : ((m &&& qyb width == m) && (g &&& m == g) && (!(g == 0) && !(g == m)) && qiv m g chart && st.all (fun x => x &&& m == x) && (st.dedup.length == st.length) && w.all (qgx m g st) && bs.all (fun b => m &&& b.2.1 == b.2.1) && decide (fuel + 1 ≤ prior)) = true := by decide +kernel) :
    q1hu 1 m st g (fuel + 1) := by
  have ⟨h0, h15⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h1, h8⟩ := (Bool.and_eq_true _ _).mp h0
  have ⟨h2, h7⟩ := (Bool.and_eq_true _ _).mp h1
  have ⟨h3, h6⟩ := (Bool.and_eq_true _ _).mp h2
  have ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h3
  have ⟨h9, h10⟩ := (Bool.and_eq_true _ _).mp h4
  have ⟨h11, h12⟩ := (Bool.and_eq_true _ _).mp h9
  have ⟨h13, h14⟩ := (Bool.and_eq_true _ _).mp h11
  exact qkb (beq_iff_eq.mp h13) (beq_iff_eq.mp h14) (qvt h12) (qcc h10) autos (qb h5) (q15 h6) h7 (q2l (of_decide_eq_true h15) mo) kn (qiw h8) rc nc
def q1ia := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
def q1i8 := 0x95fc30d
def q1hm := 0x31031
abbrev q1gy := q1i8 &&& q1hm
abbrev qc8 := q3l q1hm q1ia [0,6,10,11,2]
def qep := q2i qc8 [262148,12,1056772,532492,795148]
theorem q1ab : q1hu 0 q1hm qc8 q1gy 4 := q1gq qep
def q1hr := 0x35035
abbrev q1h8 := q1i8 &&& q1hr
abbrev qdp := q3l q1hr q1ia [0,6,8,10,11,2]
def qf7 := q2i qdp [262148,12,525316,1318916,794636,1057292]
theorem q1ah : q1hu 0 q1hr qdp q1h8 5 := q1gq qf7
def q1hs := 0xaeb000
abbrev q1i2 := q1i8 &&& q1hs
abbrev qd7 := q3l q1hs q1ia [2,6,7,9,11,3]
def qfp := q2i qd7 [794124,7701,1057292,1319948,271381,534037]
theorem q1ef : q1hu 0 q1hs qd7 q1i2 5 := q1gq qfp
def q1hb := 0x2c02cb
abbrev q1hq := q1i8 &&& q1hb
abbrev qe3 := q3l q1hb q1ia [0,1,6,7,9,3]
def q1h6 : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1d0 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,18,19,0,0,0,0,0,0,0,6,1,7,21,6,6,6,6,6,6,6,6],rfl⟩
def qy2 := (0x2a130084c2a12030482a09030242a030080c0e00030000200,11)
def qg4 := q2i qe3 [524289,6,1050113,266773,1319942,796181]
def q1az := q4s 0xec03100a4601 0x4328a31c2028493429345c403328931c1028003f 7 3 12 3 1 3
def q1hy := qjo 3 15 0x3100c9a4328326880a081f8
def q1gt := qbw q1hb 11 (qew qe3 0x3c0078c0061c3001f 0x2a855041a28853209 11) 6 q1hy
def q120 := qur q1hb qe3 6 0 q1hy
def qgy (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d65542434503ce34c2ca4c81c1144482180 6 i.val)
def q3t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d65542434503ce34c2ca4c81c1144482180 6 i.val)
def qk1 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffff3fdb5, 0), (0x2, 5), (0x200, 10), (0x8, 15)], [(0x40, 5), (0x80000, 10), (0x40000, 15)])],qgy,q3t)]
def q1c2 := q14a qk1
set_option maxHeartbeats 0 in
theorem q19t : qkc q1hb q1hq 36 q1c2 := q2s (by decide +kernel)
def q18c := qdo q1hb q1hq q1d0 (q2p q1hq q1h6) 6 q120 q1c2 q1az qy2 q1gt
def q10i (t : Nat) : Bool := let s := qm1 qe3 6 0 t; !q3o qg4 s.2.2.1 || q15u q1hb q1hq q1d0 (q2p q1hq q1h6) s || q1hw 6 q120 q1c2 q1az 0 t s
set_option maxHeartbeats 0 in
theorem qax : qqy 0 64 q10i = true := by decide +kernel
theorem q183 : qaf q1hb q1hq q1d0 (q2p q1hq q1h6) qg4 (q1hw 6 q120 q1c2 q1az 0) qe3 6 0 = true := qax
set_option maxHeartbeats 0 in
theorem quc : qqy 0 6 q18c = true := by decide +kernel
theorem qt3 : qqy 0 6 q18c = true := quc
theorem q1bu : q1i0 q1h6 := show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q1fi : q1hu 0 q1hb qe3 q1hq 7 := q1hh q19t q1bu q183 qt3
def q1hi := 0x2cb00b
abbrev q1h2 := q1i8 &&& q1hi
abbrev qdv := q3l q1hi q1ia [0,2,6,7,9,3]
def q1hz (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d65544d245038b2892073c634c1440c2040 6 i.val)
theorem q1g8 : q1hu 0 q1hi qdv q1h2 7 := q1i6 q1hz q1fi
def q1gw := 0x34d340
abbrev q1h7 := q1i8 &&& q1gw
abbrev qcz := q3l q1gw q1ia [1,2,6,8,9,3]
def qf2 := q2i qcz [790534,1053190,4629,269845,1319942,533525]
theorem q1e8 : q1hu 0 q1gw qcz q1h7 5 := q1gq qf2
def q1hf := 0x659019
abbrev q1gs := q1i8 &&& q1hf
abbrev qc4 := q3l q1hf q1ia [0,2,6,9,10,3]
def q1h5 := (0,q1hf,qc4,7,q1gs)
def q1h3 : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1g0 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,15,16,18,22,0,0,0,0,0,0,12,4,21,12,12,12,12,12,12,12,12,12],rfl⟩
def qxb := (0xa85808160a84818120604008100a83c180f0a80c0803060000800,12)
def qfj := q2i qc4 [524292,12,787972,269845,1056780,1319948]
def q18l := q4s 0xcc8e1 0x332866342010d940931c1034003f 5 2 12 2 2 2
def q1gu := qjo 3 13 0xca182083421f8
def q1hg := qbw q1hf 12 (qew qc4 0xf00cc003c3030f000f 0xa28445a28192192445 12) 6 q1gu
def q130 := qur q1hf qc4 6 0 q1gu
def qiu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d03144cf45648e3552ca2481c6144002043 6 i.val)
def q4n (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d03144cf45648e3552ca2481c6144002043 6 i.val)
def qj9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d25544d64400ce3442ca2481c614c3c2050 6 i.val)
def q42 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d25544d64400ce3442ca2481c614c3c2050 6 i.val)
def qjs (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585cf3144d044300e3442ca2481c6155482056 6 i.val)
def q54 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585c01144c345258e3552ca2481c614c40204f 6 i.val)
def qgm : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfff9a6ff6, 0), (0x8001, 3), (0x10000, 6), (0x1000, 9)], [(0x40008, 3), (0x400000, 6), (0x200000, 9)])],qiu,q4n),([([(0xfffba6fe6, 0), (0x40000, 4), (0x10, 8), (0x8, 12), (0x1, 16)], [(0x400000, 4), (0x1000, 8), (0x8000, 12), (0x10000, 16)])],qj9,q42),([([(0xfff9a6fe6, 0), (0x10000, 2), (0x8000, 7), (0x10, 8), (0x1000, 9), (0x8, 13), (0x1, 15)], [(0x40000, 15), (0x200000, 17), (0x400000, 22)])],qjs,q54)]
def q1ds := q14a qgm
set_option maxHeartbeats 0 in
theorem q1a8 : qkc q1hf q1gs 36 q1ds := q2s (by decide +kernel)
def q1e2 := qdo q1hf q1gs q1g0 (q2p q1gs q1h3) 4 q130 q1ds q18l qxb q1hg
def qws (t : Nat) : Bool := let s := qm1 qc4 6 0 t; !q3o qfj s.2.2.1 || q15u q1hf q1gs q1g0 (q2p q1gs q1h3) s || q1hw 4 q130 q1ds q18l 0 t s
set_option maxHeartbeats 0 in
theorem qe2 : qqy 0 64 qws = true := by decide +kernel
theorem q1ag : qaf q1hf q1gs q1g0 (q2p q1gs q1h3) qfj (q1hw 4 q130 q1ds q18l 0) qc4 6 0 = true := qe2
set_option maxHeartbeats 0 in
theorem q12c : qqy 0 4 q1e2 = true := by decide +kernel
theorem qsi : qqy 0 4 q1e2 = true := q12c
theorem q1gj : q1i0 q1h3 := show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q1b3 : q1hu 0 q1hf qc4 q1gs 7 := q1hh q1a8 q1gj q1ag qsi
def q1hn := 0x8e3023
abbrev q1i3 := q1i8 &&& q1hn
abbrev qdk := q3l q1hn q1ia [0,2,6,7,11,3]
def q1hd : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1bo : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,17,18,19,0,0,0,0,0,0,0,0,12,1,13,5,23,12,12,12,12,12,12,12],rfl⟩
def qzo := (0x0,0)
def qey := q2i qdk [524289,12,270853,1057292,1319948,796183]
def q1ba := q4s 0x0 0x0 2 1 1 1 1 1
def q1gr : Nat → Nat × Nat := fun _ => (0,0)
def q1h1 := qbw q1hn 0 (qew qdk 0x0 0x0 0) 5 q1gr
def q11z := qur q1hn qdk 5 0 q1gr
def q17p := qdo q1hn q1i3 q1bo (q2p q1i3 q1hd) 0 q11z #[] q1ba qzo q1h1
def q128 (t : Nat) : Bool := let s := qm1 qdk 5 0 t; !q3o qey s.2.2.1 || q15u q1hn q1i3 q1bo (q2p q1i3 q1hd) s || q1hw 0 q11z #[] q1ba 0 t s
set_option maxHeartbeats 0 in
theorem qcu : qqy 0 64 q128 = true := by decide +kernel
theorem q1ed : qaf q1hn q1i3 q1bo (q2p q1i3 q1hd) qey (q1hw 0 q11z #[] q1ba 0) qdk 5 0 = true := qcu
theorem q13c : qqy 0 0 q17p = true := rfl
theorem q1es : q1i0 q1hd := show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q1c0 : q1hu 0 q1hn qdk q1i3 6 := q1hh (qhm (m:=q1hn) (g:=q1i3) (w:=36)) q1es q1ed q13c
def q1h0 := 0xa40a69
abbrev q1hl := q1i8 &&& q1h0
abbrev qdw := q3l q1h0 q1ia [0,1,6,9,11,3]
def q1hk : List (Nat × Nat × List Nat × Nat × Nat) := []
def q16r : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,18,0,0,0,0,0,0,0,0,6,5,11,21,23,6,6,6,6,6,6,6],rfl⟩
def q13a := (0x0,0)
def qea := q2i qdw [524293,6,787973,266773,1319942]
def q184 := q4s 0x0 0x0 2 1 1 1 1 1
def q1hp : Nat → Nat × Nat := fun _ => (0,0)
def q1h4 := qbw q1h0 0 (qew qdw 0x0 0x0 0) 4 q1hp
def q14m := qur q1h0 qdw 4 0 q1hp
def q1ga := qdo q1h0 q1hl q16r (q2p q1hl q1hk) 0 q14m #[] q184 q13a q1h4
def qu6 (t : Nat) : Bool := let s := qm1 qdw 4 0 t; !q3o qea s.2.2.1 || q15u q1h0 q1hl q16r (q2p q1hl q1hk) s || q1hw 0 q14m #[] q184 0 t s
set_option maxHeartbeats 0 in
theorem qcr : qqy 0 64 qu6 = true := by decide +kernel
theorem q1aa : qaf q1h0 q1hl q16r (q2p q1hl q1hk) qea (q1hw 0 q14m #[] q184 0) qdw 4 0 = true := qcr
theorem q12e : qqy 0 0 q1ga = true := rfl
theorem q164 : q1i0 q1hk := show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q18b : q1hu 0 q1h0 qdw q1hl 5 := q1hh (qhm (m:=q1h0) (g:=q1hl) (w:=36)) q164 q1aa q12e
def q1hx := 0xa69029
abbrev q1hc := q1i8 &&& q1hx
abbrev qd4 := q3l q1hx q1ia [0,2,6,9,11,3]
def q1i1 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da65859431344f40e34b2892074865d5102001143 6 i.val)
theorem q1d1 : q1hu 0 q1hx qd4 q1hc 7 := q1i6 q1i1 q1fi
def q1e4 := 0xaaaa80
abbrev q1c6 := q1i8 &&& q1e4
abbrev qae := q3l q1e4 q1ia [1,2,7,9,11,3]
def q1bv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da65835651244f4d038c5d52881851031c20402c9 6 i.val)
theorem qz7 : q1hu 0 q1e4 qae q1c6 6 := q1i6 q1bv q1c0
def q17i := 0xb2c02c0
abbrev q19u := q1i8 &&& q17i
abbrev qa7 := q3l q17i q1ia [1,3,6,7,9,4]
def q191 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c69759445054f4d238d30b2881442431c60816c0658 6 i.val)
theorem q14j : q1hu 0 q17i qa7 q19u 7 := q1i6 q191 q1fi
def q1du := 0xd340340
abbrev q16k := q1i8 &&& q1du
abbrev q84 := q3l q1du q1ia [1,3,6,8,9,4]
def q17d := (0,q1du,q84,7,q16k)
def q1e9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6575934586903db39250d3152ca1c5103086201009 6 i.val)
theorem qv9 : q1hu 0 q1du q84 q16k 7 := q1i6 q1e9 q1b3
def q1cy := 0xd34d000
abbrev q19z := q1i8 &&& q1cy
abbrev q6u := q3l q1cy q1ia [2,3,6,8,9,4]
def q1ai := (0,q1cy,q6u,7,q19z)
def q18s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c65759345869035b2d250a25520718510308c38100f 6 i.val)
theorem qt8 : q1hu 0 q1cy q6u q19z 7 := q1i6 q18s q1b3
def q1bz := 0xe38000e
abbrev q169 := q1i8 &&& q1bz
abbrev q94 := q3l q1bz q1ia [0,3,7,8,9,4]
def q1ch := (0,q1bz,q94,7,q169)
def q1fs (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c61759245054f4d438d30b2892076c665a1440c0042 6 i.val)
theorem qwj : q1hu 0 q1bz q94 q169 7 := q1i6 q1fs q1fi
def q1dy := 0x25025025
abbrev q18r := q1i8 &&& q1dy
abbrev q6k := q3l q1dy q1ia [0,2,6,8,11,4]
def q1eu := (0,q1dy,q6k,7,q18r)
def q1dh (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de71b65759551331244e40f34b28920760675a103001142 6 i.val)
theorem qso : q1hu 0 q1dy q6k q18r 7 := q1i6 q1dh q1fi
def q16b := 0x3c03cf
abbrev q1cl := q1i8 &&& q16b
abbrev q73 := q3l q16b q1ia [0,1,6,7,8,9,3]
def qcw := q2i q73 [524289,6,1049601,1312257,266773,1582086,796181]
theorem q11u : q1hu 0 q16b q73 q1cl 8 := q1fa qcw q1fi
def q16d := 0x659659
abbrev q1ca := q1i8 &&& q16d
abbrev q9d := q3l q16d q1ia [0,1,2,6,9,10,3]
def qbx := q2i q9d [786436,6,1050116,266773,531989,1318924,1582086]
theorem q12o : q1hu 0 q16d q9d q1ca 8 := q1fa qbx q1b3
def q1ao := 0x9e7027
abbrev q166 := q1i8 &&& q1ao
abbrev q74 := q3l q1ao q1ia [0,2,6,7,8,11,3]
def qbt := q2i q74 [524289,12,1049601,270853,1319436,1582092,796183]
theorem q10d : q1hu 0 q1ao q74 q166 7 := q1fa qbt q1c0
def q1b1 := 0xa69a69
abbrev q1gp := q1i8 &&& q1b1
abbrev q80 := q3l q1b1 q1ia [0,1,2,6,9,11,3]
def qcy := q2i q80 [786437,6,1050117,266773,531989,1319436,1582086]
theorem qv1 : q1hu 0 q1b1 q80 q1gp 8 := q1fa qcy q1d1
def q16e := 0xac0aeb
abbrev q16c := q1i8 &&& q16e
abbrev q7g := q3l q16e q1ia [0,1,6,7,9,11,3]
def qd1 := q2i q7g [524289,6,1050113,266773,1582086,796181]
theorem qzx : q1hu 0 q16e q7g q16c 7 := q1fa qd1 q1fi
def q1c4 := 0xaeb02b
abbrev q1gi := q1i8 &&& q1c4
abbrev q7k := q3l q1c4 q1ia [0,2,6,7,9,11,3]
def q1ce := (0,q1c4,q7k,8,q1gi)
def qc1 := q2i q7k [524289,12,1050113,269845,1319436,1582092,796181]
theorem qsm : q1hu 0 q1c4 q7k q1gi 8 := q1fa qc1 q1d1
def q172 := 0xaebac0
abbrev q1g7 := q1i8 &&& q172
abbrev qa2 := q3l q172 q1ia [1,2,6,7,9,11,3]
def qdx := q2i qa2 [1053190,4629,269845,1319436,1582086,533525,796181]
theorem quj : q1hu 0 q172 qa2 q1g7 7 := q1fa qdx qz7
def q17b := 0x15555015
abbrev q17u := q1i8 &&& q17b
abbrev q9g := q3l q17b q1ia [0,2,3,6,8,10,4]
def q19w := (0,q17b,q9g,8,q17u)
def q180 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75b65755344f31260034b2892071854167040c1394682 6 i.val)
theorem qu3 : q1hu 0 q17b q9g q17u 8 := q1i6 q180 q11u
def q1d2 := 0x1c71c01c
abbrev q1d7 := q1i8 &&& q1d2
abbrev qag := q3l q1d2 q1ia [0,2,3,8,9,10,4]
def q1da := (0,q1d2,qag,8,q1d7)
def q16q (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de7596174d244d54f6c330b28920718559070404050e682 6 i.val)
theorem qte : q1hu 0 q1d2 qag q1d7 8 := q1i6 q16q q11u
def q1dg := 0x1d01d01d
abbrev q1eh := q1i8 &&& q1dg
abbrev q8w := q3l q1dg q1ia [0,2,6,8,9,10,4]
def q16l := (0,q1dg,q8w,8,q1eh)
def q17k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de7595d65544d230f40e44d2ca2481c661b71a141003102 6 i.val)
theorem qtg : q1hu 0 q1dg q8w q1eh 8 := q1i6 q17k q11u
def q1c7 := 0x1d74001d
abbrev q1fh := q1i8 &&& q1c7
abbrev q6z := q3l q1c7 q1ia [0,3,6,8,9,10,4]
def q1e5 := (0,q1c7,q6z,8,q1fh)
def q1aj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de7595d34503ce55259434c2ca2481c66d871a1410c0102 6 i.val)
theorem q157 : q1hu 0 q1c7 q6z q1fh 8 := q1i6 q1aj q11u
def q18t := 0x269a6026
abbrev q17l := q1i8 &&& q18t
abbrev qap := q3l q18t q1ia [0,2,3,7,8,11,4]
def q1eg : List (Nat × Nat × List Nat × Nat × Nat) := []
def qvg : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[19,2,14,20,17,19,19,19,19,19,19,19,1,13,5,23,25,26,29,1,1,1,1,1],rfl⟩
def qpo := (0x34140b8502e130684c0a130084c2e11068440a1100844340e068383402028080202,15)
def qb3 := q2i qap [1049601,1050,269338,1319437,534017,796183]
def q14p := q4s 0x20807200701 0x59403334cc414936a640232890401028003f 7 3 12 3 1 3
def q1cr := qjo 3 15 0x2502c9b1334665040a081f8
def q1fg := qbw q18t 15 (qew qap 0xf0601f3c01f8000fc0007 0x10051aa140141552c4004440663 15) 6 q1cr
def qlf := qur q18t qap 6 0 q1cr
def qgb (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de65c6da75835654e4524d03d45cc2ca2481c60440c2140 6 i.val)
def q2k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de65c6da75835654e4524d03d45cc2ca2481c60440c2140 6 i.val)
def qg2 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfdd659fdd, 0), (0x20000, 2), (0x2000002, 4), (0x4000, 6), (0x2000, 10)], [(0x80000, 2), (0x20000020, 4), (0x100000, 6), (0x800000, 10)])],qgb,q2k)]
def q12q := q14a qg2
set_option maxHeartbeats 0 in
theorem qve : qkc q18t q17l 36 q12q := q2s (by decide +kernel)
def qvf := qdo q18t q17l qvg (q2p q17l q1eg) 6 qlf q12q q14p qpo q1fg
def qqu (t : Nat) : Bool := let s := qm1 qap 6 0 t; !q3o qb3 s.2.2.1 || q15u q18t q17l qvg (q2p q17l q1eg) s || q1hw 6 qlf q12q q14p 0 t s
set_option maxHeartbeats 0 in
theorem q7p : qqy 0 128 qqu = true := by decide +kernel
theorem q10k : qaf q18t q17l qvg (q2p q17l q1eg) qb3 (q1hw 6 qlf q12q q14p 0) qap 6 0 = true := q7p
set_option maxHeartbeats 0 in
theorem qmg : qqy 0 6 qvf = true := by decide +kernel
theorem qou : qqy 0 6 qvf = true := qmg
theorem qxe : q1i0 q1eg := show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem qxi : q1hu 0 q18t qap q17l 7 := q1hh qve qxe q10k qou
def q1b2 := 0x279c09c0
abbrev q1gh := q1i8 &&& q1b2
abbrev qar := q3l q1b2 q1ia [1,3,6,7,8,11,4]
def q1do (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6d72d669545421060f39218d30a2451036420531c0 6 i.val)
theorem q13h : q1hu 0 q1b2 qar q1gh 7 := q1i6 q1do qxi
def q1cd := 0x2db40b40
abbrev q17z := q1i8 &&& q1cd
abbrev q8p := q3l q1cd q1ia [1,3,6,8,9,11,4]
def qbg := q2i q8p [790534,4122,1053190,271366,533525,1585158]
theorem qyp : q1hu 0 q1cd q8p q17z 7 := q1fa qbg qv9
def q1fq := 0x659019640
abbrev q1g1 := q1i8 &&& q1fq
abbrev q7o := q3l q1fq q1ia [1,2,4,6,9,10,5]
def q18x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e07dd6998975a17957144db61241138f30d2c81c5103282049180 6 i.val)
theorem qx5 : q1hu 0 q1fq q7o q1g1 7 := q1i6 q18x qxi
def q1ge := 0xbc0bef
abbrev q1bn := q1i8 &&& q1ge
abbrev q6y := q3l q1ge q1ia [0,1,6,7,8,9,11,3]
def qdi := q2i q6y [524289,6,1049601,1312257,266773,1844230,796181]
theorem q12g : q1hu 0 q1ge q6y q1bn 8 := q1fa qdi q1fi
def q1bc := 0xbef02f
abbrev q1dc := q1i8 &&& q1bc
abbrev q6h := q3l q1bc q1ia [0,2,6,7,8,9,11,3]
def q1fm := (0,q1bc,q6h,9,q1dc)
def qbj := q2i q6h [524289,12,1049601,1312257,269845,1581580,1844236,796181]
theorem q10f : q1hu 0 q1bc q6h q1dc 9 := q1fa qbj q1g8
def q1gg := 0x2fbc0bc0
abbrev q17q := q1i8 &&& q1gg
abbrev q6r := q3l q1gg q1ia [1,3,6,7,8,9,11,4]
def qbd := q2i q6r [1052678,4122,1315334,271366,533525,796181,1847302]
theorem q10v : q1hu 0 q1gg q6r q17q 8 := q1fa qbd q14j
def q1au := 0xaebaeb
abbrev q1ad := q1i8 &&& q1au
abbrev q8h := q3l q1au q1ia [0,1,2,6,7,9,11,3]
def qd0 := q2i q8h [786433,6,1312257,266773,531989,1581580,1844230,1058325]
theorem q10w : q1hu 0 q1au q8h q1ad 9 := q1fa qd0 q1fi
def q1bq := 0xf3c03cf
abbrev q1fz := q1i8 &&& q1bq
abbrev q8a := q3l q1bq q1ia [0,1,3,6,7,8,9,4]
def qd5 := q2i q8a [786433,6,1311745,1574401,266266,533510,1058325,1847302]
theorem qwe : q1hu 0 q1bq q8a q1fz 9 := q1fa qd5 q1fi
def q16i := 0x1d75d01d
abbrev q18d := q1i8 &&& q16i
abbrev q78 := q3l q16i q1ia [0,2,3,6,8,9,10,4]
def q1fo : List (Nat × Nat × List Nat × Nat × Nat) := [q1h5,q1ai,q19w,q16l,q1da,q1e5]
def q14t : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,18,2,14,20,3,15,16,22,24,27,0,12,21,4,26,28,12,12,12,12,12,12,12],rfl⟩
def qn7 := (0xd06c2a1b0e0603418060602a160205834140a8502a12060481810020402a0f0603c340e060382a030200c38020d0080802060000800,24)
def qc2 := q2i q78 [786436,12,1049604,1312260,269338,1581068,533516,1847308]
def q10j := q4s 0x8a81006b4c0041320d01 0xb990071940c3341988119900301a0ef4c8929828cd02020060284866810070892c42c5850c8020ca01026000ff 8 3 13 4 2 3
def q1a7 := qjo 4 17 0x125817a62b1018668a328101418070809820ff0
def q1ek := qbw q16i 24 (qew q78 0xf80000061800c0066001819c38600307e000001f8000007f 0xb1011822083544c44091010808328244c440083282020825 24) 9 q1a7
def qnn := qur q16i q78 9 0 q1a7
def qet (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c61a65b5d030e4cf4564943552ca2481c6144002043 6 i.val)
def q32 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c61a65b5d030e4cf4564943552ca2481c6144002043 6 i.val)
def qfc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c5846505db5434cf45848034c2ca2481c615a50204e 6 i.val)
def q3d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c5846505db5434cf45848034c2ca2481c615a50204e 6 i.val)
def qex : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xff68a2ff6, 0), (0x1008001, 3), (0x14000, 6), (0x1000, 9)], [(0x8040008, 3), (0x500000, 6), (0x200000, 9)])],qet,q32),([([(0xff2aa3fe6, 0), (0x8000, 3), (0x400000, 5), (0x10000, 8), (0x1, 14), (0x8, 17), (0x10, 22)], [(0x40000, 3), (0x8000000, 5), (0x1000000, 8), (0x4000, 14), (0x100000, 17), (0x4000000, 22)])],qfc,q3d)]
def q10c := q14a qex
set_option maxHeartbeats 0 in
theorem qy3 : qkc q16i q18d 36 q10c := q2s (by decide +kernel)
def q12b := qdo q16i q18d q14t (q2p q18d q1fo) 9 qnn q10c q10j qn7 q1ek
def qoy (t : Nat) : Bool := let s := qm1 q78 9 0 t; !q3o qc2 s.2.2.1 || q15u q16i q18d q14t (q2p q18d q1fo) s || q1hw 9 qnn q10c q10j 0 t s
set_option maxHeartbeats 0 in
theorem q6x : qqy 0 256 qoy = true := by decide +kernel
theorem q11x : qaf q16i q18d q14t (q2p q18d q1fo) qc2 (q1hw 9 qnn q10c q10j 0) q78 9 0 = true := q6x
set_option maxHeartbeats 0 in
theorem qm7 : qqy 0 9 q12b = true := by decide +kernel
theorem qon : qqy 0 9 q12b = true := qm7
theorem qzj : q1i0 q1fo := qbv (qbv (qbv (qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) q157) qte) qtg) qu3) qt8) q1b3
set_option maxHeartbeats 0 in
theorem qta : q1hu 0 q16i q78 q18d 10 := q1hh qy3 qzj q11x qon
def q1gl := 0x279c09e7
abbrev q19c := q1i8 &&& q1gl
abbrev q7n := q3l q1gl q1ia [0,1,3,6,7,8,11,4]
def qcp := q2i q7n [786433,6,1311745,266266,533510,1058327,1847302]
theorem q112 : q1hu 0 q1gl q7n q19c 8 := q1fa qcp q13h
def q1bs := 0x279e7027
abbrev q19k := q1i8 &&& q1bs
abbrev q6w := q3l q1bs q1ia [0,2,3,6,7,8,11,4]
def q1go := (0,q1bs,q6w,9,q19k)
def qcj := q2i q6w [786433,12,1311745,269338,1581580,533516,1058327,1847308]
theorem q106 : q1hu 0 q1bs q6w q19k 9 := q1fa qcj qso
def q16m := 0x2db40b6d
abbrev q1a5 := q1i8 &&& q16m
abbrev qac := q3l q16m q1ia [0,1,3,6,8,9,11,4]
def q193 : List (Nat × Nat × List Nat × Nat × Nat) := [q17d]
def qyk : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,18,2,8,20,3,9,24,27,0,0,0,6,21,5,11,23,26,29,6,6,6,6,6],rfl⟩
def qps := (0xd06c2a1b0d0600c180d0502a140a8480c120a8240c090d0200c080a80c0a030d0080a02030000a00,18)
def qd3 := q2i qac [786437,6,1049605,1312261,266266,533510,1847302]
def qxp := q4s 0x5caa54198800000081a983201 0x37c4c9cd036c4c999014640565005636118d436345a50979414a500733618cd42334e313b9c4dc71329642a1906164024ca8832904ca000bf 9 4 12 4 2 4
def q1bf := qjo 4 15 0x1950b29166c4cd4b1b1e353c686cd099408bf0
def q19j := qbw q16m 18 (qew qac 0xf00000000c0cc030cc3300c3c0000f00003f 0xa8220001546882a088115091a20115080015 18) 8 q1bf
def qsc := qur q16m qac 8 0 q1bf
def qe5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de5dc51565275669b4d84503ce34c2ca2091c6144083040 6 i.val)
def q3j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de5dc51565275669b4d84503ce34c2ca2091c6144083040 6 i.val)
def qej (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c61a65b2d61884c94503ce34c5ca4941d5144002043 6 i.val)
def q2e (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c61a65b2d61884c94503ce34c5ca4941d5144002043 6 i.val)
def qfy (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de5dc4956542d61894c84503ce34c74a61b1da144003042 6 i.val)
def q2t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de2dc2066497566984db4503ce34c5ca5121d5144080043 6 i.val)
def qen : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfd24bfcf3, 0), (0x104, 1), (0x200000, 5), (0x840000, 6), (0x100000, 7)], [(0x208, 1), (0x4000000, 5), (0x21000000, 6), (0x8000000, 7)])],qe5,q3j),([([(0xff64bf4b6, 0), (0x1000001, 3), (0x200, 9), (0x900, 12), (0x40, 15)], [(0x8000008, 3), (0x40000, 9), (0x900000, 12), (0x200000, 15)])],qej,q2e),([([(0xfd24bf4b2, 0), (0x1, 3), (0x100000, 4), (0x200000, 5), (0x800000, 6), (0x40000, 9), (0x100, 10), (0x200, 11), (0x800, 12), (0x40, 15)], [(0x8, 1), (0x4, 2), (0x1000000, 15), (0x20000000, 18), (0x8000000, 19), (0x4000000, 20)])],qfy,q2t)]
def qwu := q14a qen
set_option maxHeartbeats 0 in
theorem q13p : qkc q16m q1a5 36 qwu := q2s (by decide +kernel)
def q11c := qdo q16m q1a5 qyk (q2p q1a5 q193) 10 qsc qwu qxp qps q19j
def qqg (t : Nat) : Bool := let s := qm1 qac 8 0 t; !q3o qd3 s.2.2.1 || q15u q16m q1a5 qyk (q2p q1a5 q193) s || q1hw 10 qsc qwu qxp 0 t s
set_option maxHeartbeats 0 in
theorem q9j : qqy 0 256 qqg = true := by decide +kernel
theorem q105 : qaf q16m q1a5 qyk (q2p q1a5 q193) qd3 (q1hw 10 qsc qwu qxp 0) qac 8 0 = true := q9j
set_option maxHeartbeats 0 in
theorem qnt : qqy 0 10 q11c = true := by decide +kernel
theorem qpb : qqy 0 10 q11c = true := qnt
theorem qxz : q1i0 q193 := qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qv9
set_option maxHeartbeats 0 in
theorem qz6 : q1hu 0 q16m qac q1a5 9 := q1hh q13p qxz q105 qpb
def q1dq := 0x3c03c03cf
abbrev q1dd := q1i8 &&& q1dq
abbrev qa0 := q3l q1dq q1ia [0,1,3,6,7,8,9,5]
def qdd := q2i qa0 [786433,6,1311745,1574401,266272,533510,1058325]
theorem qt4 : q1hu 0 q1dq qa0 q1dd 8 := q1fa qdd q1fi
def q1eq := 0x3cf3c03c0
abbrev q1gk := q1i8 &&& q1eq
abbrev q6p := q3l q1eq q1ia [1,3,4,6,7,8,9,5]
def qau := q2i q6p [1314822,4122,1577478,271366,795669,1058325,536582]
theorem q14s : q1hu 0 q1eq q6p q1gk 8 := q1fa qau q14j
def q18z := 0x74075d01d
abbrev q1di := q1i8 &&& q18z
abbrev q8s := q3l q18z q1ia [0,2,3,6,8,9,10,5]
def q1bk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8df75c6da79948c60085754f4c344d2ca24888759018480550e042 6 i.val)
theorem qvz : q1hu 0 q18z q8s q1di 9 := q1i6 q1bk qz6
def q179 := 0x75d01d740
abbrev q1g9 := q1i8 &&& q179
abbrev q8g := q3l q179 q1ia [1,2,4,6,8,9,10,5]
def qbu := q2i q8g [1052678,4122,1315334,269338,1581068,536582,798746]
theorem q132 : q1hu 0 q179 q8g q1g9 8 := q1fa qbu qx5
def q196 := 0x2fbef02f
abbrev q17c := q1i8 &&& q196
abbrev q8j := q3l q196 q1ia [0,2,3,6,7,8,9,11,4]
def q16f : List (Nat × Nat × List Nat × Nat × Nat) := [q1ai,q1eu,q1ch,q1ce,q1fm,q1go]
def qzc : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,18,19,2,14,20,3,15,17,24,27,0,12,1,13,21,5,23,25,26,29,12,12,12],rfl⟩
def qkn := (0x3a1b0d06c2e1b0a86c3a180d0601a18060603a140d0502e140a8503a130b84c2a130284c02130a84818120c8441a11060440a11008442a0f0603c340e0c838180e0b80c2a030080c3a020d0083202008081a00060000200,39)
def qbh := q2i q8j [786433,12,1311745,1574401,269338,1843724,533516,1058325,2109452]
def qyq := q4s 0x5caa400990024200004458a00002883201 0x3064040ca3264098131634cb8d00c33432531325843160e34c28d02404c1c9604340e5591af64631934658a1931433420ca22058080d001ff 9 4 13 4 1 4
def q1cw := qjo 4 17 0x1ec82c6411a658cd064b0ac5851a62a5318680a328192c10d00806821ff0
def q1cb := qbw q196 39 (qew q8j 0x7f8000000000001f0001e000018e0003c000e3c0007c000000f0060000e01ffc0000000007fe0000000003ff 0x6664081870a8ad020480202481040111000081001004c889d0100244804606c810c000c00b12030000c18089 39) 10 q1cw
def qr2 := qur q196 q8j 10 0 q1cw
def qfk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de65c61a75b35630e44f4d04945d52ca2481c6044002143 6 i.val)
def q3f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de65c61a75b35630e44f4d04945d52ca2481c6044002143 6 i.val)
def qez : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfd4410fd4, 0), (0x20000, 2), (0x1008001, 3), (0x2000002, 4), (0x4000, 6), (0x1000, 9), (0x2000, 10)], [(0x80000, 2), (0x8040008, 3), (0x20000020, 4), (0x100000, 6), (0x200000, 9), (0x800000, 10)])],qfk,q3f)]
def quo := q14a qez
set_option maxHeartbeats 0 in
theorem qu9 : qkc q196 q17c 36 quo := q2s (by decide +kernel)
def qwz := qdo q196 q17c qzc (q2p q17c q16f) 14 qr2 quo qyq qkn q1cb
def qok (t : Nat) : Bool := let s := qm1 q8j 10 0 t; !q3o qbh s.2.2.1 || q15u q196 q17c qzc (q2p q17c q16f) s || q1hw 14 qr2 quo qyq 0 t s
set_option maxHeartbeats 0 in
theorem q8b : qqy 0 256 qok = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q35 : qqy 256 256 qok = true := by decide +kernel
theorem q38 : qqy 0 512 qok = true := (@q2d 0 256 256 qok q8b q35)
theorem q15w : qaf q196 q17c qzc (q2p q17c q16f) qbh (q1hw 14 qr2 quo qyq 0) q8j 10 0 = true := q38
set_option maxHeartbeats 0 in
theorem qs3 : qqy 0 14 qwz = true := by decide +kernel
theorem qqv : qqy 0 14 qwz = true := qs3
theorem qwa : q1i0 q16f := qbv (qbv (qbv (qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) q106) q10f) qsm) qwj) qso) qt8
set_option maxHeartbeats 0 in
theorem qyj : q1hu 0 q196 q8j q17c 11 := q1hh qu9 qwa q15w qqv
def q1bi := 0x2fbefbc0
abbrev q19f := q1i8 &&& q1bi
abbrev qa8 := q3l q1bi q1ia [1,2,3,6,7,8,9,11,4]
def qd2 := q2i qa8 [1314822,4122,1577478,269338,1843724,533510,795669,1058325,2109446]
theorem q10p : q1hu 0 q1bi qa8 q19f 10 := q1fa qd2 q14j
def q1ep := 0x3cf3c03cf
abbrev q1dn := q1i8 &&& q1ep
abbrev q90 := q3l q1ep q1ia [0,1,3,4,6,7,8,9,5]
def qc5 := q2i q90 [1048577,6,1573889,1836545,266266,533510,1320469,798726]
theorem qzb : q1hu 0 q1ep q90 q1dn 9 := q1fa qc5 q1fi
def q160 := 0x79e79e01e
abbrev q1cn := q1i8 &&& q160
abbrev q9m := q3l q160 q1ia [0,2,3,4,7,8,9,10,5]
def qbe := q2i q9m [1311745,1050,1574401,269338,1843213,534017,1058325,800277]
theorem qww : q1hu 0 q160 q9m q1cn 9 := q1fa qbe qwj
def q1gf := 0x9e79e7027
abbrev q1a6 := q1i8 &&& q1gf
abbrev q86 := q3l q1gf q1ia [0,2,3,4,6,7,8,11,5]
def qcs := q2i q86 [1048577,12,1573889,269338,1843724,533516,1320471,798732]
theorem q153 : q1hu 0 q1gf q86 q1a6 9 := q1fa qcs qso
def q1f5 := 0x3fffffc0
abbrev q1bt := q1i8 &&& q1f5
abbrev q9q := q3l q1f5 q1ia [1,2,3,6,7,8,9,10,11,4]
def qda := q2i q9q [1314822,4122,1577478,269338,1843212,2105868,533510,795669,1058325,2371590]
theorem qu2 : q1hu 0 q1f5 q9q q1bt 11 := q1fa qda q14j
def q1bg := 0xbefbef02f
abbrev q17o := q1i8 &&& q1bg
abbrev qaa := q3l q1bg q1ia [0,2,3,4,6,7,8,9,11,5]
def qaz := q2i qaa [1048577,12,1573889,1836545,269338,2105868,533516,1320469,798732]
theorem que : q1hu 0 q1bg qaa q17o 11 := q1fa qaz qyj
def q1e6 := 0x3fffffff
abbrev q1d8 := q1i8 &&& q1e6
abbrev q9x := q3l q1e6 q1ia [0,1,2,3,6,7,8,9,10,11,4]
def qbi := q2i q9x [1048577,6,1573889,1836545,266266,531482,2105356,2368012,795654,1320469,2633734]
theorem qxn : q1hu 0 q1e6 q9x q1d8 13 := q1fa qbi qta
def q19a := 0xfffffffff
abbrev q190 := q1i8 &&& q19a
abbrev q96 := q3l q19a q1ia [0,1,2,3,4,6,7,8,9,10,11,5]
def qdj := q2i q96 [1310721,6,1836033,2098689,266266,531482,2367500,2630156,795654,1582613,1060870]
theorem qwi : q1hu 0 q19a q96 q190 13 := q1fa qdj qvz
def q19v := 0x31031
abbrev q1at := q1i8 &&& q19v
abbrev q79 := q3l q19v q1ia [0,6,10,11,2]
def q1dp := (1,q19v,q79,4,q1at)
def q1b4 : List (Nat × Nat × List Nat × Nat × Nat) := []
def qy0 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,16,17,0,0,0,0,0,0,0,0,0,4,5,12,4,4,4,4,4,4,4,4,4],rfl⟩
def qqe := (0x60440a11060000a00,4)
def qbb := q2i q79 []
def q13v := q4s 0x2 0x1903 4 2 5 1 1 2
def q16a := qjo 2 7 0x240c
def q16g := qbw q19v 4 (qew q79 0xcc033 0xa50a5 4) 3 q16a
def qns := qur q19v q79 3 1 q16a
def q15c := qdo q19v q1at qy0 (q2p q1at q1b4) 2 qns #[] q13v qqe q16g
def qkj (t : Nat) : Bool := let s := qm1 q79 3 1 t; !q3o qbb s.2.2.1 || q15u q19v q1at qy0 (q2p q1at q1b4) s || q1hw 2 qns #[] q13v 0 t s
set_option maxHeartbeats 0 in
theorem q91 : qqy 0 32 qkj = true := by decide +kernel
theorem q10h : qaf q19v q1at qy0 (q2p q1at q1b4) qbb (q1hw 2 qns #[] q13v 0) q79 3 1 = true := q91
set_option maxHeartbeats 0 in
theorem qkx : qqy 0 2 q15c = true := by decide +kernel
theorem qod : qqy 0 2 q15c = true := qkx
theorem qui : q1i0 q1b4 := show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem qwr : q1hu 1 q19v q79 q1at 4 := q1he (qhm (m:=q19v) (g:=q1at) (w:=36)) q1ab qui q10h qod
def q1be := 0x249240
abbrev q1f6 := q1i8 &&& q1be
abbrev qa4 := q3l q1be q1ia [1,2,6,9,3]
def q1cz := (1,q1be,qa4,4,q1f6)
def q19s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d65134503c938d2d52881c5103306081012 6 i.val)
theorem qyw : q1hu 1 q1be qa4 q1f6 4 := q1i6 q19s qwr
def q1ej := 0x28028a
abbrev q1cq := q1i8 &&& q1ej
abbrev q71 := q3l q1ej q1ia [0,1,7,9,3]
def q18y := (1,q1ej,q71,4,q1cq)
def q1bp (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d65124502433ce35530b2881851c1102013 6 i.val)
theorem qyi : q1hu 1 q1ej q71 q1cq 4 := q1i6 q1bp qwr
def q1c3 := 0x28a280
abbrev q1dw := q1i8 &&& q1c3
abbrev qan := q3l q1c3 q1ia [1,2,7,9,3]
def q18g := (1,q1c3,qan,4,q1dw)
def q19i (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d65124503c938c2d5288185103347081013 6 i.val)
theorem qyr : q1hu 1 q1c3 qan q1dw 4 := q1i6 q19i qwr
def q1cx := 0x2c02c0
abbrev q1a9 := q1i8 &&& q1cx
abbrev q6q := q3l q1cx q1ia [1,6,7,9,3]
def q17r := (1,q1cx,q6q,4,q1a9)
def q1c5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d651140f4d238d3152ca2051031c6081009 6 i.val)
theorem q12n : q1hu 1 q1cx q6q q1a9 4 := q1i6 q1c5 qwr
def q18i := 0x2cb000
abbrev q1bl := q1i8 &&& q18i
abbrev qa1 := q3l q18i q1ia [2,6,7,9,3]
def q1df := (1,q18i,qa1,4,q1bl)
def q1d4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d651140e4d22ca25520718510334c08100f 6 i.val)
theorem q15m : q1hu 1 q18i qa1 q1bl 4 := q1i6 q1d4 qwr
def q1av := 0x8e3000
abbrev q18k := q1i8 &&& q1av
abbrev qal := q3l q1av q1ia [2,6,7,11,3]
def q1fv := (1,q1av,qal,4,q18k)
def q1fe (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585955103ce4d22ca25720718510334c081011 6 i.val)
theorem qwp : q1hu 1 q1av qal q18k 4 := q1i6 q1fe qwr
def q1gm := 0xaaa000
abbrev q1b0 := q1i8 &&& q1gm
abbrev q88 := q3l q1gm q1ia [2,7,9,11,3]
def q1by := (1,q1gm,q88,4,q1b0)
def q1fc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da65859449038c44f2ca24d2071851035d5081013 6 i.val)
theorem q15g : q1hu 1 q1gm q88 q1b0 4 := q1i6 q1fc qwr
def q187 := 0x35035
abbrev q1am := q1i8 &&& q187
abbrev q9o := q3l q187 q1ia [0,6,8,10,11,2]
def q1c1 : List (Nat × Nat × List Nat × Nat × Nat) := [q1dp]
def qvd : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,2,14,16,17,0,0,0,0,0,0,0,4,5,12,4,4,4,4,4,4,4,4,4],rfl⟩
def qll := (0x0,0)
def qdm := q2i q9o []
def qzl := q4s 0x0 0x0 2 1 1 1 1 1
def q18w : Nat → Nat × Nat := fun _ => (0,0)
def q1cu := qbw q187 0 (qew q9o 0x0 0x0 0) 4 q18w
def qlo := qur q187 q9o 4 1 q18w
def q15t := qdo q187 q1am qvd (q2p q1am q1c1) 0 qlo #[] qzl qll q1cu
def qrl (t : Nat) : Bool := let s := qm1 q9o 4 1 t; !q3o qdm s.2.2.1 || q15u q187 q1am qvd (q2p q1am q1c1) s || q1hw 0 qlo #[] qzl 0 t s
set_option maxHeartbeats 0 in
theorem q9k : qqy 0 64 qrl = true := by decide +kernel
theorem q122 : qaf q187 q1am qvd (q2p q1am q1c1) qdm (q1hw 0 qlo #[] qzl 0) q9o 4 1 = true := q9k
theorem qln : qqy 0 0 q15t = true := rfl
theorem q12f : q1i0 q1c1 := qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qwr
set_option maxHeartbeats 0 in
theorem q14x : q1hu 1 q187 q9o q1am 5 := q1he (qhm (m:=q187) (g:=q1am) (w:=36)) q1ah q12f q122 qln
def q18f := 0x780780
abbrev q1cs := q1i8 &&& q18f
abbrev q7v := q3l q18f q1ia [1,7,8,9,10,3]
def q1fy := (1,q18f,q7v,5,q1cs)
def q16w (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d24503ce5933543152c61440c2287048009 6 i.val)
theorem qub : q1hu 1 q18f q7v q1cs 5 := q1i6 q16w q14x
def q1f2 := 0xaeb000
abbrev q19m := q1i8 &&& q1f2
abbrev q82 := q3l q1f2 q1ia [2,6,7,9,11,3]
def q17j := (1,q1f2,q82,5,q19m)
def q1b6 : List (Nat × Nat × List Nat × Nat × Nat) := [q1fv,q1by]
def qyz : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[15,17,18,19,15,15,15,15,15,15,15,15,12,13,21,23,12,12,12,12,12,12,12,12],rfl⟩
def qmm := (0x0,0)
def qc6 := q2i q82 []
def qsk := q4s 0x0 0x0 2 1 1 1 1 1
def q1ak : Nat → Nat × Nat := fun _ => (0,0)
def q168 := qbw q1f2 0 (qew q82 0x0 0x0 0) 4 q1ak
def qmp := qur q1f2 q82 4 1 q1ak
def q12v := qdo q1f2 q19m qyz (q2p q19m q1b6) 0 qmp #[] qsk qmm q168
def qlt (t : Nat) : Bool := let s := qm1 q82 4 1 t; !q3o qc6 s.2.2.1 || q15u q1f2 q19m qyz (q2p q19m q1b6) s || q1hw 0 qmp #[] qsk 0 t s
set_option maxHeartbeats 0 in
theorem q9z : qqy 0 64 qlt = true := by decide +kernel
theorem q15d : qaf q1f2 q19m qyz (q2p q19m q1b6) qc6 (q1hw 0 qmp #[] qsk 0) q82 4 1 = true := q9z
theorem qqb : qqy 0 0 q12v = true := rfl
theorem q119 : q1i0 q1b6 := qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) q15g) qwp
set_option maxHeartbeats 0 in
theorem qti : q1hu 1 q1f2 q82 q19m 5 := q1he (qhm (m:=q1f2) (g:=q19m) (w:=36)) q1ef q119 q15d qqb
def q178 := 0x1b6c0000
abbrev q17m := q1i8 &&& q178
abbrev q8z := q3l q178 q1ia [3,6,7,9,10,4]
def q1bh := (1,q178,q8z,5,q17m)
def q1de (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75a5d44503ce34c2ca5932522151c61440c271905801b 6 i.val)
theorem qxs : q1hu 1 q178 q8z q17m 5 := q1i6 q1de q14x
def q1bw := 0x2d02d000
abbrev q17e := q1i8 &&& q1bw
abbrev q9u := q3l q1bw q1ia [2,6,8,9,11,4]
def q1aw := (1,q1bw,q9u,5,q17e)
def q1as (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de7195d65544d240d2ca44e24f20c1c61440c275a05b018 6 i.val)
theorem qwh : q1hu 1 q1bw q9u q17e 5 := q1i6 q1as q14x
def q189 := 0x39039000
abbrev q1fl := q1i8 &&& q189
abbrev q95 := q3l q189 q1ia [2,6,9,10,11,4]
def q17f := (1,q189,q95,5,q1fl)
def q15y (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de6995d65544d238d2ca45024f20c1c61440c275c05b018 6 i.val)
theorem q11e : q1hu 1 q189 q95 q1fl 5 := q1i6 q15y q14x
def q188 := 0x2c02cb
abbrev q16n := q1i8 &&& q188
abbrev q6i := q3l q188 q1ia [0,1,6,7,9,3]
def q1e1 := (1,q188,q6i,6,q16n)
def q16u : List (Nat × Nat × List Nat × Nat × Nat) := [q17r]
def q13o : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,18,19,0,0,0,0,0,0,0,6,1,7,21,6,6,6,6,6,6,6,6],rfl⟩
def qpz := (0xa84c0e130084c2a12030482a09038240c090a80c0203030000200,12)
def qb5 := q2i q6i []
def qza := q4s 0xb100a1000000009109 0x40206ca020e1c3aa87250d881acc2e905a306c40b800f 8 4 10 4 1 4
def q1bm := qjo 4 14 0x1080e832860d8035006c017007040f0
def q171 := qbw q188 12 (qew q6i 0xf8007ce0018307000f 0x9489486250924b2205 12) 5 q1bm
def qr4 := qur q188 q6i 5 1 q1bm
def qf6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d65542434503ce34c2ca4c81c1144482180 6 i.val)
def q30 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d65542434503ce34c2ca4c81c1144482180 6 i.val)
def qeq : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffff3fdb5, 0), (0x2, 5), (0x200, 10), (0x8, 15)], [(0x40, 5), (0x80000, 10), (0x40000, 15)])],qf6,q30)]
def qtn := q14a qeq
set_option maxHeartbeats 0 in
theorem qum : qkc q188 q16n 36 qtn := q2s (by decide +kernel)
def quy := qdo q188 q16n q13o (q2p q16n q16u) 9 qr4 qtn qza qpz q171
def qob (t : Nat) : Bool := let s := qm1 q6i 5 1 t; !q3o qb5 s.2.2.1 || q15u q188 q16n q13o (q2p q16n q16u) s || q1hw 9 qr4 qtn qza 0 t s
set_option maxHeartbeats 0 in
theorem q6s : qqy 0 64 qob = true := by decide +kernel
theorem qto : qaf q188 q16n q13o (q2p q16n q16u) qb5 (q1hw 9 qr4 qtn qza 0) q6i 5 1 = true := q6s
set_option maxHeartbeats 0 in
theorem qph : qqy 0 9 quy = true := by decide +kernel
theorem qny : qqy 0 9 quy = true := qph
theorem q121 : q1i0 q16u := qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) q12n
set_option maxHeartbeats 0 in
theorem q13z : q1hu 1 q188 q6i q16n 6 := q1he qum q1fi q121 qto qny
def q16x := 0x2cb00b
abbrev q1em := q1i8 &&& q16x
abbrev q8e := q3l q16x q1ia [0,2,6,7,9,3]
def q1dr := (1,q16x,q8e,6,q1em)
def q1gd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d65544d245038b2892073c634c1440c2040 6 i.val)
theorem q13t : q1hu 1 q16x q8e q1em 6 := q1i6 q1gd q13z
def q1a1 := 0x34d340
abbrev q1cv := q1i8 &&& q1a1
abbrev q9e := q3l q1a1 q1ia [1,2,6,8,9,3]
def q18u : List (Nat × Nat × List Nat × Nat × Nat) := [q1cz]
def q10u : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[8,14,9,15,18,20,8,8,8,8,8,8,6,12,21,6,6,6,6,6,6,6,6,6],rfl⟩
def qog := (0x2a140a8480c120a83c180e,5)
def qay := q2i q9e []
def q14z := q4s 0x19 0x71a034 3 1 10 1 1 1
def q1eo := qjo 2 12 0xc690d0
def q1ew := qbw q1a1 5 (qew q9e 0x3828b060 0x35a01424 5) 4 q1eo
def qp4 := qur q1a1 q9e 4 1 q1eo
def qwn := qdo q1a1 q1cv q10u (q2p q1cv q18u) 2 qp4 #[] q14z qog q1ew
def qoi (t : Nat) : Bool := let s := qm1 q9e 4 1 t; !q3o qay s.2.2.1 || q15u q1a1 q1cv q10u (q2p q1cv q18u) s || q1hw 2 qp4 #[] q14z 0 t s
set_option maxHeartbeats 0 in
theorem q9l : qqy 0 64 qoi = true := by decide +kernel
theorem q140 : qaf q1a1 q1cv q10u (q2p q1cv q18u) qay (q1hw 2 qp4 #[] q14z 0) q9e 4 1 = true := q9l
set_option maxHeartbeats 0 in
theorem qpw : qqy 0 2 qwn = true := by decide +kernel
theorem qni : qqy 0 2 qwn = true := qpw
theorem q12j : q1i0 q18u := qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qyw
set_option maxHeartbeats 0 in
theorem q125 : q1hu 1 q1a1 q9e q1cv 5 := q1he (qhm (m:=q1a1) (g:=q1cv) (w:=36)) q1e8 q12j q140 qni
def q18h := 0x38038e
abbrev q18m := q1i8 &&& q18h
abbrev q8u := q3l q18h q1ia [0,1,7,8,9,3]
def q1bj := (1,q18h,q8u,5,q18m)
def q1g3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d65544934502483c738d0c23012ca185100 6 i.val)
theorem qz3 : q1hu 1 q18h q8u q18m 5 := q1i6 q1g3 q125
def q1ar := 0x659019
abbrev q16j := q1i8 &&& q1ar
abbrev q9n := q3l q1ar q1ia [0,2,6,9,10,3]
def q1ax := (1,q1ar,q9n,6,q16j)
def q1f4 : List (Nat × Nat × List Nat × Nat × Nat) := []
def qw7 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,15,16,18,22,0,0,0,0,0,0,12,4,21,12,12,12,12,12,12,12,12,12],rfl⟩
def qpc := (0x2a16020582a12060481810020402a0f0603c2a030200c0800,11)
def qb9 := q2i q9n []
def q101 := q4s 0xb1920009 0x1838aca040e603a287340d981ac42e205a806c20b800f 8 4 10 2 3 4
def q17x := qjo 3 8 0xe3e2b878
def q1ct := qbw q1ar 11 (qew q9n 0x3c066003c6043c007 0x28a223a2832064223 11) 5 q17x
def qlc := qur q1ar q9n 5 1 q17x
def qeg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d03144cf45648e3552ca2481c6144002043 6 i.val)
def q37 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d03144cf45648e3552ca2481c6144002043 6 i.val)
def qeb (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d25544d64400ce3442ca2481c614c3c2050 6 i.val)
def q3c (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d25544d64400ce3442ca2481c614c3c2050 6 i.val)
def qei (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585cf3144d044300e3442ca2481c6155482056 6 i.val)
def q2f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585c01144c345258e3552ca2481c614c40204f 6 i.val)
def qf4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d61144d045200e34c2ca2481c61550c204f 6 i.val)
def q33 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d61144d045200e34c2ca2481c61550c204f 6 i.val)
def qfe (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585c35544cf44048e34c2ca2481c6144582050 6 i.val)
def q3b (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585c35544cf44048e34c2ca2481c6144582050 6 i.val)
def qek (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585c03144d24433ce3552ca2481c6144402056 6 i.val)
def q3h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585c03144d24433ce3552ca2481c6144402056 6 i.val)
def qe4 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfff9a6ff6, 0), (0x8001, 3), (0x10000, 6), (0x1000, 9)], [(0x40008, 3), (0x400000, 6), (0x200000, 9)])],qeg,q37),([([(0xfffba6fe6, 0), (0x40000, 4), (0x10, 8), (0x8, 12), (0x1, 16)], [(0x400000, 4), (0x1000, 8), (0x8000, 12), (0x10000, 16)])],qeb,q3c),([([(0xfff9a6fe6, 0), (0x10000, 2), (0x8000, 7), (0x10, 8), (0x1000, 9), (0x8, 13), (0x1, 15)], [(0x40000, 15), (0x200000, 17), (0x400000, 22)])],qei,q2f),([([(0xfffda7fee, 0), (0x10000, 2), (0x1, 15), (0x10, 17)], [(0x40000, 2), (0x8000, 15), (0x200000, 17)])],qf4,q33),([([(0xfffba7ff6, 0), (0x8000, 3), (0x1, 16), (0x8, 19)], [(0x40000, 3), (0x10000, 16), (0x400000, 19)])],qfe,q3b),([([(0xfff9eeff6, 0), (0x1000, 9), (0x8, 13), (0x1, 22)], [(0x200000, 9), (0x10000, 13), (0x400000, 22)])],qek,q3h)]
def q107 := q14a qe4
set_option maxHeartbeats 0 in
theorem q15x : qkc q1ar q16j 36 q107 := q2s (by decide +kernel)
def qux := qdo q1ar q16j qw7 (q2p q16j q1f4) 4 qlc q107 q101 qpc q1ct
def qry (t : Nat) : Bool := let s := qm1 q9n 5 1 t; !q3o qb9 s.2.2.1 || q15u q1ar q16j qw7 (q2p q16j q1f4) s || q1hw 4 qlc q107 q101 0 t s
set_option maxHeartbeats 0 in
theorem q9t : qqy 0 64 qry = true := by decide +kernel
theorem qwk : qaf q1ar q16j qw7 (q2p q16j q1f4) qb9 (q1hw 4 qlc q107 q101 0) q9n 5 1 = true := q9t
set_option maxHeartbeats 0 in
theorem qkr : qqy 0 4 qux = true := by decide +kernel
theorem qpv : qqy 0 4 qux = true := qkr
theorem q12i : q1i0 q1f4 := show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q10z : q1hu 1 q1ar q9n q16j 6 := q1he q15x q1b3 q12i qwk qpv
def q165 := 0x659640
abbrev q1g2 := q1i8 &&& q165
abbrev q9i := q3l q165 q1ia [1,2,6,9,10,3]
def q1ey := (1,q165,q9i,6,q1g2)
def q1dl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d455349644e34b20714424318a0813c0310 6 i.val)
theorem q11t : q1hu 1 q165 q9i q1g2 6 := q1i6 q1dl q13z
def q173 := 0x8e3023
abbrev q1et := q1i8 &&& q173
abbrev q9p := q3l q173 q1ia [0,2,6,7,11,3]
def q18a := (1,q173,q9p,6,q1et)
def q16s : List (Nat × Nat × List Nat × Nat × Nat) := [q1fv]
def qyf : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,17,18,19,0,0,0,0,0,0,0,0,12,1,13,5,23,12,12,12,12,12,12,12],rfl⟩
def qrf := (0xb84c1a130084c2e12060482e11068441811028441800028000200,12)
def qby := q2i q9p []
def qxv := q4s 0xb10000a10000910009 0x46505070414443a807270dac1a982e205a306c20b800f 8 4 10 4 1 4
def q1a3 := qjo 4 14 0x32880d802e007142d006c028205c00f0
def q1fw := qbw q173 12 (qew q9p 0xf80078e00187078007 0x94094a6210944b420b 12) 5 q1a3
def qov := qur q173 q9p 5 1 q1a3
def qfr (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6583165540124503ce1572ca2481c63440c2053 6 i.val)
def q2h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6583165540124503ce1572ca2481c63440c2053 6 i.val)
def qft : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfff77cfde, 0), (0x20, 8), (0x1000, 11), (0x1, 19)], [(0x2000, 8), (0x800000, 11), (0x80000, 19)])],qfr,q2h)]
def qyg := q14a qft
set_option maxHeartbeats 0 in
theorem q124 : qkc q173 q1et 36 qyg := q2s (by decide +kernel)
def q13e := qdo q173 q1et qyf (q2p q1et q16s) 9 qov qyg qxv qrf q1fw
def qqm (t : Nat) : Bool := let s := qm1 q9p 5 1 t; !q3o qby s.2.2.1 || q15u q173 q1et qyf (q2p q1et q16s) s || q1hw 9 qov qyg qxv 0 t s
set_option maxHeartbeats 0 in
theorem q9v : qqy 0 64 qqm = true := by decide +kernel
theorem q139 : qaf q173 q1et qyf (q2p q1et q16s) qby (q1hw 9 qov qyg qxv 0) q9p 5 1 = true := q9v
set_option maxHeartbeats 0 in
theorem qkh : qqy 0 9 q13e = true := by decide +kernel
theorem qos : qqy 0 9 q13e = true := qkh
theorem q11i : q1i0 q16s := qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qwp
set_option maxHeartbeats 0 in
theorem q13s : q1hu 1 q173 q9p q1et 6 := q1he q124 q1c0 q11i q139 qos
def q1fd := 0xa40a69
abbrev q18v := q1i8 &&& q1fd
abbrev q7t := q3l q1fd q1ia [0,1,6,9,11,3]
def q17t := (1,q1fd,q7t,5,q18v)
def q1e7 : List (Nat × Nat × List Nat × Nat × Nat) := []
def q12l : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,18,0,0,0,0,0,0,0,0,6,5,11,21,23,6,6,6,6,6,6,6],rfl⟩
def qle := (0xb8482a120304816090a80c0c00,6)
def qds := q2i q7t []
def qy1 := q4s 0x1 0x2e 2 1 6 1 1 1
def q1dj := qjo 1 7 0x5c
def q181 := qbw q1fd 6 (qew q7t 0xe001b9103 0xca4489340 6) 4 q1dj
def qnx := qur q1fd q7t 4 1 q1dj
def qtb := qdo q1fd q18v q12l (q2p q18v q1e7) 1 qnx #[] qy1 qle q181
def qki (t : Nat) : Bool := let s := qm1 q7t 4 1 t; !q3o qds s.2.2.1 || q15u q1fd q18v q12l (q2p q18v q1e7) s || q1hw 1 qnx #[] qy1 0 t s
set_option maxHeartbeats 0 in
theorem q6o : qqy 0 64 qki = true := by decide +kernel
theorem q13q : qaf q1fd q18v q12l (q2p q18v q1e7) qds (q1hw 1 qnx #[] qy1 0) q7t 4 1 = true := q6o
set_option maxHeartbeats 0 in
theorem qqf : qqy 0 1 qtb = true := by decide +kernel
theorem qrt : qqy 0 1 qtb = true := qqf
theorem q12m : q1i0 q1e7 := show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q100 : q1hu 1 q1fd q7t q18v 5 := q1he (qhm (m:=q1fd) (g:=q18v) (w:=36)) q18b q12m q13q qrt
def q16y := 0xa69029
abbrev q1b5 := q1i8 &&& q16y
abbrev q9y := q3l q16y q1ia [0,2,6,9,11,3]
def q1bx := (1,q16y,q9y,6,q1b5)
def q1d5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da65859431344f40e34b2892074865d5102001143 6 i.val)
theorem qzt : q1hu 1 q16y q9y q1b5 6 := q1i6 q1d5 q13z
def q1c8 := 0xa69a40
abbrev q1al := q1i8 &&& q1c8
abbrev q72 := q3l q1c8 q1ia [1,2,6,9,11,3]
def q1cm := (1,q1c8,q72,6,q1al)
def q162 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da65831651344f49038d5d52881c51031820402c9 6 i.val)
theorem qx2 : q1hu 1 q1c8 q72 q1al 6 := q1i6 q162 q13s
def q19y := 0xaaa02a
abbrev q1ei := q1i8 &&& q19y
abbrev q7s := q3l q19y q1ia [0,2,7,9,11,3]
def q1gb := (1,q19y,q7s,6,q1ei)
def q19d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da65835651244f4d038c5d52ca2481c6044080143 6 i.val)
theorem qvu : q1hu 1 q19y q7s q1ei 6 := q1i6 q19d q13s
def q163 := 0xaaaa80
abbrev q1gc := q1i8 &&& q163
abbrev q7b := q3l q163 q1ia [1,2,7,9,11,3]
def q16z := (1,q163,q7b,6,q1gc)
def q177 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da65835651244f4d038c5d52881851031c20402c9 6 i.val)
theorem q14k : q1hu 1 q163 q7b q1gc 6 := q1i6 q177 q13s
def q1fn := 0xd340340
abbrev q161 := q1i8 &&& q1fn
abbrev q8f := q3l q1fn q1ia [1,3,6,8,9,4]
def q16v := (1,q1fn,q8f,6,q161)
def q199 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6575934586903db39250d3152ca1c5103086201009 6 i.val)
theorem qvh : q1hu 1 q1fn q8f q161 6 := q1i6 q199 q10z
def q19l := 0x19640640
abbrev q1fk := q1i8 &&& q19l
abbrev q7u := q3l q19l q1ia [1,3,6,9,10,4]
def q1br := (1,q19l,q7u,6,q1fk)
def q1c9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75a65751345054f59238d30b2071442432860816c0718 6 i.val)
theorem q13u : q1hu 1 q19l q7u q1fk 6 := q1i6 q1c9 q13z
def q1cj := 0x1a69a000
abbrev q1g6 := q1i8 &&& q1cj
abbrev q97 := q3l q1cj q1ia [2,3,7,9,10,4]
def q1e3 := (1,q1cj,q97,6,q1g6)
def q1d3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75a61751244e54c4d62ca2481c61446c365c0813c0350 6 i.val)
theorem qva : q1hu 1 q1cj q97 q1g6 6 := q1i6 q1d3 q13z
def q19q := 0x1c700700
abbrev q19r := q1i8 &&& q19q
abbrev q7c := q3l q19q q1ia [1,3,8,9,10,4]
def q1g4 := (1,q19q,q7c,6,q19r)
def q1fx (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de7596174d245054f59438d30b1c61446c371a081240288 6 i.val)
theorem q118 : q1hu 1 q19q q7c q19r 6 := q1i6 q1fx q13z
def q19g := 0x25000965
abbrev q192 := q1i8 &&& q19g
abbrev q85 := q3l q19g q1ia [0,1,6,8,11,4]
def q1f9 := (1,q19g,q85,5,q192)
def q1fu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de71b6575957546934984503ce34c2ca2091c6144083040 6 i.val)
theorem qw5 : q1hu 1 q19g q85 q192 5 := q1i6 q1fu q100
def q194 := 0x269a6000
abbrev q1cg := q1i8 &&& q194
abbrev q99 := q3l q194 q1ia [2,3,7,8,11,4]
def q1dv := (1,q194,q99,5,q1cg)
def q1ci (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de71b6165527505cf3112ca2481c66454c40cd68250100e 6 i.val)
theorem qz5 : q1hu 1 q194 q99 q1cg 5 := q1i6 q1ci q100
def q1dx := 0x340340340
abbrev q1fb := q1i8 &&& q1dx
abbrev qaj := q3l q1dx q1ia [1,3,6,8,9,5]
def q17v := (1,q1dx,qaj,5,q1fb)
def q1fp (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e27dd71b6996175938515503c938d30b2877854840c6802501008 6 i.val)
theorem qxo : q1hu 1 q1dx qaj q1fb 5 := q1i6 q1fp q100
def q1af := 0x34d000340
abbrev q17w := q1i8 &&& q1af
abbrev q87 := q3l q1af q1ia [1,4,6,8,9,5]
def q1b8 := (1,q1af,q87,5,q17w)
def q1ea (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e27dd7195d65544d28116903c838d30b2877856040c68426c1009 6 i.val)
theorem q11r : q1hu 1 q1af q87 q17w 5 := q1i6 q1ea q100
def q185 := 0x38038000e
abbrev q1co := q1i8 &&& q185
abbrev q6g := q3l q185 q1ia [0,3,7,8,9,5]
def q1ae := (1,q185,q6g,5,q1co)
def q1f0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e279d71b6996175928515503c338d30b2897c84c7181805504002 6 i.val)
theorem qug : q1hu 1 q185 q6g q1co 5 := q1i6 q1f0 q100
def q1f1 := 0x659019000
abbrev q17a := q1i8 &&& q1f1
abbrev q93 := q3l q1f1 q1ia [2,4,6,9,10,5]
def q1g5 := (1,q1f1,q93,5,q17a)
def q186 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e07dd6995d65544d289170e3502ca2481c67856040cc8426c100f 6 i.val)
theorem qt5 : q1hu 1 q1f1 q93 q17a 5 := q1i6 q186 q100
def q1fr := 0x3c03cf
abbrev q1ap := q1i8 &&& q1fr
abbrev q8c := q3l q1fr q1ia [0,1,6,7,8,9,3]
def q17g := (1,q1fr,q8c,7,q1ap)
def q1bd : List (Nat × Nat × List Nat × Nat × Nat) := [q1bj,q1e1]
def qvl : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,2,8,3,9,18,19,20,0,0,0,0,6,1,7,21,6,6,6,6,6,6,6,6],rfl⟩
def qkq := (0x2a140a84c0e130084c2a12030482a09038200c080a80c0202030000200,13)
def qbk := q2i q8c []
def q15k := q4s 0x8179007100695a3c00002a002104 0x901c380e28c910634902a3814364c9866cb3343014124c86050101c7037941b840da002f 8 3 12 4 1 3
def q16h := qjo 4 16 0x6f0932633663346324a02a731a80287028606e09323028306d001c102f0
def q1ev := qbw q1fr 13 (qew q8c 0x7e00091034700060c0e000f 0x65232900003128248964205 13) 6 q16h
def qpi := qur q1fr q8c 6 1 q16h
def q11l := qdo q1fr q1ap qvl (q2p q1ap q1bd) 15 qpi #[] q15k qkq q1ev
def ql0 (t : Nat) : Bool := let s := qm1 q8c 6 1 t; !q3o qbk s.2.2.1 || q15u q1fr q1ap qvl (q2p q1ap q1bd) s || q1hw 15 qpi #[] q15k 0 t s
set_option maxHeartbeats 0 in
theorem q6m : qqy 0 128 ql0 = true := by decide +kernel
theorem q11n : qaf q1fr q1ap qvl (q2p q1ap q1bd) qbk (q1hw 15 qpi #[] q15k 0) q8c 6 1 = true := q6m
set_option maxHeartbeats 0 in
theorem qlb : qqy 0 15 q11l = true := by decide +kernel
theorem ql4 : qqy 0 15 q11l = true := qlb
theorem qsw : q1i0 q1bd := qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) q13z) qz3
set_option maxHeartbeats 0 in
theorem q15p : q1hu 1 q1fr q8c q1ap 7 := q1he (qhm (m:=q1fr) (g:=q1ap) (w:=36)) q11u qsw q11n ql4
def q1aq := 0x3cf00f
abbrev q1en := q1i8 &&& q1aq
abbrev qas := q3l q1aq q1ia [0,2,6,7,8,9,3]
def q1gn := (1,q1aq,qas,7,q1en)
def q1ff (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d65544d24502ca2481c63ce34c1440c2040 6 i.val)
theorem q102 : q1hu 1 q1aq qas q1en 7 := q1i6 q1ff q15p
def q17y := 0x659659
abbrev q1b7 := q1i8 &&& q17y
abbrev q7w := q3l q17y q1ia [0,1,2,6,9,10,3]
def q1a0 := (1,q17y,q7w,7,q1b7)
def q1ex : List (Nat × Nat × List Nat × Nat × Nat) := [q1ax,q1ey]
def qz9 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,15,16,18,22,0,0,0,0,0,6,12,4,10,21,6,6,6,6,6,6,6],rfl⟩
def qpt := (0x0,0)
def qcq := q2i q7w []
def qx4 := q4s 0x0 0x0 2 1 1 1 1 1
def q16t : Nat → Nat × Nat := fun _ => (0,0)
def q15z := qbw q17y 0 (qew q7w 0x0 0x0 0) 6 q16t
def qqp := qur q17y q7w 6 1 q16t
def qy9 := qdo q17y q1b7 qz9 (q2p q1b7 q1ex) 0 qqp #[] qx4 qpt q15z
def qqc (t : Nat) : Bool := let s := qm1 q7w 6 1 t; !q3o qcq s.2.2.1 || q15u q17y q1b7 qz9 (q2p q1b7 q1ex) s || q1hw 0 qqp #[] qx4 0 t s
set_option maxHeartbeats 0 in
theorem q7y : qqy 0 128 qqc = true := by decide +kernel
theorem qxk : qaf q17y q1b7 qz9 (q2p q1b7 q1ex) qcq (q1hw 0 qqp #[] qx4 0) q7w 6 1 = true := q7y
theorem qpn : qqy 0 0 qy9 = true := rfl
theorem qvb : q1i0 q1ex := qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) q11t) q10z
set_option maxHeartbeats 0 in
theorem qxf : q1hu 1 q17y q7w q1b7 7 := q1he (qhm (m:=q17y) (g:=q1b7) (w:=36)) q12o qvb qxk qpn
def q16o := 0x9e7027
abbrev q174 := q1i8 &&& q16o
abbrev q8k := q3l q16o q1ia [0,2,6,7,8,11,3]
def q16p := (1,q16o,q8k,7,q174)
def q19e : List (Nat × Nat × List Nat × Nat × Nat) := [q18a]
def q14e : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,2,14,17,18,19,20,0,0,0,0,0,12,1,13,5,23,12,12,12,12,12,12,12],rfl⟩
def qkz := (0x2e140b84c1a130084c2e12060482e11060440a1106838180e028080202060000200,15)
def qcx := q2i q8k []
def q15j := q4s 0x1caa0001084 0x5071b34403441c71bcc6e21b402f 7 3 10 3 1 3
def q195 := qjo 4 14 0x1bc334407140d41b806d007042f0
def q17h := qbw q16o 15 (qew q8k 0x1f8000e0403c7000180c0f8000f 0x194032a40000304a0a48959084d 15) 6 q195
def qmq := qur q16o q8k 6 1 q195
def q11v := qdo q16o q174 q14e (q2p q174 q19e) 8 qmq #[] q15j qkz q17h
def qr5 (t : Nat) : Bool := let s := qm1 q8k 6 1 t; !q3o qcx s.2.2.1 || q15u q16o q174 q14e (q2p q174 q19e) s || q1hw 8 qmq #[] q15j 0 t s
set_option maxHeartbeats 0 in
theorem qa6 : qqy 0 128 qr5 = true := by decide +kernel
theorem q158 : qaf q16o q174 q14e (q2p q174 q19e) qcx (q1hw 8 qmq #[] q15j 0) q8k 6 1 = true := qa6
set_option maxHeartbeats 0 in
theorem qnw : qqy 0 8 q11v = true := by decide +kernel
theorem qq5 : qqy 0 8 q11v = true := qnw
theorem qtl : q1i0 q19e := qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) q13s
set_option maxHeartbeats 0 in
theorem qyx : q1hu 1 q16o q8k q174 7 := q1he (qhm (m:=q16o) (g:=q174) (w:=36)) q10d qtl q158 qq5
def q176 := 0xa69a69
abbrev q18p := q1i8 &&& q176
abbrev q9f := q3l q176 q1ia [0,1,2,6,9,11,3]
def q197 := (1,q176,q9f,7,q18p)
def q19h : List (Nat × Nat × List Nat × Nat × Nat) := [q1bx,q1cm]
def qwt : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,15,17,18,0,0,0,0,0,0,6,12,5,11,21,23,6,6,6,6,6,6],rfl⟩
def qo6 := (0x0,0)
def qcn := q2i q9f []
def qsn := q4s 0x0 0x0 2 1 1 1 1 1
def q170 : Nat → Nat × Nat := fun _ => (0,0)
def q1el := qbw q176 0 (qew q9f 0x0 0x0 0) 6 q170
def qlj := qur q176 q9f 6 1 q170
def qvr := qdo q176 q18p qwt (q2p q18p q19h) 0 qlj #[] qsn qo6 q1el
def qs8 (t : Nat) : Bool := let s := qm1 q9f 6 1 t; !q3o qcn s.2.2.1 || q15u q176 q18p qwt (q2p q18p q19h) s || q1hw 0 qlj #[] qsn 0 t s
set_option maxHeartbeats 0 in
theorem q70 : qqy 0 128 qs8 = true := by decide +kernel
theorem qxu : qaf q176 q18p qwt (q2p q18p q19h) qcn (q1hw 0 qlj #[] qsn 0) q9f 6 1 = true := q70
theorem qs5 : qqy 0 0 qvr = true := rfl
theorem qy6 : q1i0 q19h := qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qx2) qzt
set_option maxHeartbeats 0 in
theorem qyt : q1hu 1 q176 q9f q18p 7 := q1he (qhm (m:=q176) (g:=q18p) (w:=36)) qv1 qy6 qxu qs5
def q1er := 0xac0aeb
abbrev q18e := q1i8 &&& q1er
abbrev qah := q3l q1er q1ia [0,1,6,7,9,11,3]
def q1f7 := (1,q1er,qah,7,q18e)
def q1ac : List (Nat × Nat × List Nat × Nat × Nat) := [q17t,q1e1]
def q15h : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,18,19,0,0,0,0,0,0,0,6,1,7,5,11,21,23,6,6,6,6,6],rfl⟩
def qpj := (0xb84c2a130384c02130b8482a12030482a09058242a030280c0c00028000200,14)
def qb6 := q2i qah []
def q135 := q4s 0x2a021004 0x5936401c201c605f305e105d001f 6 3 12 3 1 3
def q1dk := qjo 3 15 0xbe24da00e405e0038817400f8
def q1ec := qbw q1er 14 (qew qah 0x3f800000078f000387018001f 0x335088a91503004084229040b 14) 6 q1dk
def qla := qur q1er qah 6 1 q1dk
def qzz := qdo q1er q18e q15h (q2p q18e q1ac) 7 qla #[] q135 qpj q1ec
def qqo (t : Nat) : Bool := let s := qm1 qah 6 1 t; !q3o qb6 s.2.2.1 || q15u q1er q18e q15h (q2p q18e q1ac) s || q1hw 7 qla #[] q135 0 t s
set_option maxHeartbeats 0 in
theorem q9b : qqy 0 128 qqo = true := by decide +kernel
theorem qvp : qaf q1er q18e q15h (q2p q18e q1ac) qb6 (q1hw 7 qla #[] q135 0) qah 6 1 = true := q9b
set_option maxHeartbeats 0 in
theorem qng : qqy 0 7 qzz = true := by decide +kernel
theorem qo9 : qqy 0 7 qzz = true := qng
theorem qwm : q1i0 q1ac := qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) q13z) q100
set_option maxHeartbeats 0 in
theorem qse : q1hu 1 q1er qah q18e 7 := q1he (qhm (m:=q1er) (g:=q18e) (w:=36)) qzx qwm qvp qo9
def q19n := 0xaeb02b
abbrev q1a2 := q1i8 &&& q19n
abbrev q8o := q3l q19n q1ia [0,2,6,7,9,11,3]
def q1f8 := (1,q19n,q8o,8,q1a2)
def q1an : List (Nat × Nat × List Nat × Nat × Nat) := [q1bx,q1gb,q18a,q1dr,q17j]
def q15o : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,15,17,18,19,0,0,0,0,0,0,12,1,13,5,21,23,12,12,12,12,12,12],rfl⟩
def qra := (0xb84c2a130684c18130084c2e120a8481812028482e110a8441a11060440a110a83c1a0f0603c2a030680c0a030080c1800028000200,24)
def qc3 := q2i q8o []
def q10x := q4s 0x8810008617e40007c10007a17430000007026e10000006c16630000000000000005c50000005825610005415024e10000004c1463441000000421000000385361341000321000301284014 0x310345f269bb10381a0300285c038a804150142cc4056668a40713c9b26934440508a4d1262023334420507e4d8f01b1d035380526c0a0c8201801c2a02054070b18e940122006840044918e910351e0682c07058148d3351803a280704809080110802008040201a020280c66a140a4180901011640feb41fab83ee807bca0f51c1e7003bda076800eaa01bd28375306d400be6817a702e9703f26076380dc38178001f 12 5 12 6 1 5
def q1e0 := qjo 6 18 0x1fc0034c40a2e934bc072e07e031029334a40a2a01ca41bc09369a4d2606e031021334864d220288417c09366c0d9b0356c0a5b0286c178004060071803f00c75401c54049403b00c74f0353c04500343c0dc03352007480292c070801220044802f00cd41029040d04012040a020110407c0
def q1db := qbw q19n 24 (qew q8o 0xff8000007c000003f8f80000078007007f8000007f 0xc6624084c4124222402811291108843119a408841b 24) 7 q1e0
def qow := qur q19n q8o 7 1 q1e0
def qg1 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da65835631444f4d048e5d52ca2481c6044002143 6 i.val)
def q2g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da65835631444f4d048e5d52ca2481c6044002143 6 i.val)
def qes : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfff514fd4, 0), (0x20000, 2), (0x8001, 3), (0x2, 4), (0x1000, 9), (0x2000, 10)], [(0x80000, 2), (0x40008, 3), (0x20, 4), (0x200000, 9), (0x800000, 10)])],qg1,q2g)]
def qt6 := q14a qes
set_option maxHeartbeats 0 in
theorem qyv : qkc q19n q1a2 36 qt6 := q2s (by decide +kernel)
def q12d := qdo q19n q1a2 q15o (q2p q1a2 q1an) 51 qow qt6 q10x qra q1db
def ql2 (t : Nat) : Bool := let s := qm1 q8o 7 1 t; !q3o qc3 s.2.2.1 || q15u q19n q1a2 q15o (q2p q1a2 q1an) s || q1hw 51 qow qt6 q10x 0 t s
set_option maxHeartbeats 0 in
theorem q8t : qqy 0 128 ql2 = true := by decide +kernel
theorem qu7 : qaf q19n q1a2 q15o (q2p q1a2 q1an) qc3 (q1hw 51 qow qt6 q10x 0) q8o 7 1 = true := q8t
set_option maxHeartbeats 0 in
theorem qmy : qqy 0 16 q12d = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qip : qqy 16 16 q12d = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qhh : qqy 32 16 q12d = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qk7 : qqy 48 3 q12d = true := by decide +kernel
theorem qg5 : qqy 0 51 q12d = true := (@q2d 0 32 19 q12d (@q2d 0 16 16 q12d qmy qip) (@q2d 32 16 3 q12d qhh qk7))
theorem qor : qqy 0 51 q12d = true := qg5
theorem qsy : q1i0 q1an := qbv (qbv (qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qti) q13t) q13s) qvu) qzt
set_option maxHeartbeats 0 in
theorem qvj : q1hu 1 q19n q8o q1a2 8 := q1he qyv qsm qsy qu7 qor
def q1b9 := 0xaebac0
abbrev q1dz := q1i8 &&& q1b9
abbrev q7a := q3l q1b9 q1ia [1,2,6,7,9,11,3]
def q17s := (1,q1b9,q7a,7,q1dz)
def q1cp : List (Nat × Nat × List Nat × Nat × Nat) := [q1fv,q17r,q1df,q17j,q1cm,q16z]
def q11d : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[9,15,17,18,19,9,9,9,9,9,9,9,6,12,7,13,11,21,23,6,6,6,6,6],rfl⟩
def qq1 := (0x2e130a84c0e130b8441a11058442a0f0683c2a09058240e09,11)
def qb4 := q2i q7a []
def qzp := q4s 0x498201caa0001084 0x1014141028386c74809042838e631c84388033 7 3 10 4 1 3
def q1d6 := qjo 4 14 0x2881cc31d407141241c807100a04330
def q19p := qbw q1b9 11 (qew q7a 0x1c007001fe000007c007 0x1a525121429200024123 11) 6 q1d6
def qqs := qur q1b9 q7a 6 1 q1d6
def q12k := qdo q1b9 q1dz q11d (q2p q1dz q1cp) 9 qqs #[] qzp qq1 q19p
def qrk (t : Nat) : Bool := let s := qm1 q7a 6 1 t; !q3o qb4 s.2.2.1 || q15u q1b9 q1dz q11d (q2p q1dz q1cp) s || q1hw 9 qqs #[] qzp 0 t s
set_option maxHeartbeats 0 in
theorem q7z : qqy 0 128 qrk = true := by decide +kernel
theorem qth : qaf q1b9 q1dz q11d (q2p q1dz q1cp) qb4 (q1hw 9 qqs #[] qzp 0) q7a 6 1 = true := q7z
set_option maxHeartbeats 0 in
theorem qr0 : qqy 0 9 q12k = true := by decide +kernel
theorem qnm : qqy 0 9 q12k = true := qr0
theorem qvq : q1i0 q1cp := qbv (qbv (qbv (qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) q14k) qx2) qti) q15m) q12n) qwp
set_option maxHeartbeats 0 in
theorem q138 : q1hu 1 q1b9 q7a q1dz 7 := q1he (qhm (m:=q1b9) (g:=q1dz) (w:=36)) quj qvq qth qnm
def q1ay := 0xb6d02d
abbrev q198 := q1i8 &&& q1ay
abbrev q7f := q3l q1ay q1ia [0,2,6,8,9,11,3]
def q19o := (1,q1ay,q7f,7,q198)
def q1ez (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da65859330e44f40d2ca2481c64945d5101002143 6 i.val)
theorem q137 : q1hu 1 q1ay q7f q198 7 := q1i6 q1ez q15p
def q182 := 0xb6db40
abbrev q19b := q1i8 &&& q182
abbrev q8v := q3l q182 q1ia [1,2,6,8,9,11,3]
def q19x := (1,q182,q8v,7,q19b)
def q1dm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6583164ce44f4903545d52871440c21810082c9 6 i.val)
theorem q115 : q1hu 1 q182 q8v q19b 7 := q1i6 q1dm qyx
def q1cc := 0xbae02e
abbrev q175 := q1i8 &&& q1cc
abbrev q7h := q3l q1cc q1ia [0,2,7,8,9,11,3]
def q1bb := (1,q1cc,q7h,7,q175)
def q1ck (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da65835648e44f4d03145d52ca2481c6044002143 6 i.val)
theorem q14b : q1hu 1 q1cc q7h q175 7 := q1i6 q1ck qyx
def qx1 := 0xe40e79
abbrev qts := q1i8 &&& qx1
abbrev q69 := q3l qx1 q1ia [0,1,6,9,10,11,3]
def q154 := (1,qx1,q69,7,qts)
def qt9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d45535924503ce34c2c82472861420c1100 6 i.val)
theorem qlv : q1hu 1 qx1 q69 qts 7 := q1i6 qt9 qse
def quw := 0xf3c03c0
abbrev qwd := q1i8 &&& quw
abbrev q40 := q3l quw q1ia [1,3,6,7,8,9,4]
def qz8 := (1,quw,q40,7,qwd)
def qxd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c5d64503db54e34931848b2861594c40c709a501008 6 i.val)
theorem qs9 : q1hu 1 quw q40 qwd 7 := q1i6 qxd qxf
def q15f := 0x15015555
abbrev qz4 := q1i8 &&& q15f
abbrev q4c := q3l q15f q1ia [0,1,2,6,8,10,4]
def q15b := (1,q15f,q4c,7,qz4)
def qxj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75b65759571469349841138f34c28b2091c6105083040 6 i.val)
theorem qro : q1hu 1 q15f q4c qz4 7 := q1i6 qxj qyt
def q144 := 0x1c71c01c
abbrev qtv := q1i8 &&& q144
abbrev q5x := q3l q144 q1ia [0,2,3,8,9,10,4]
def qwl := (1,q144,q5x,7,qtv)
def q15e (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de7596174d244d54f6c330b28920718559070404050e682 6 i.val)
theorem ql1 : q1hu 1 q144 q5x qtv 7 := q1i6 q15e q15p
def q12w := 0x1d01d740
abbrev qx0 := q1i8 &&& q12w
abbrev q5w := q3l q12w q1ia [1,2,6,8,9,10,4]
def q11s := (1,q12w,q5w,7,qx0)
def qv5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de7595d655431348f40e61135b71a2c71440c2181009288 6 i.val)
theorem qms : q1hu 1 q12w q5w qx0 7 := q1i6 qv5 qyx
def qvv := 0x25965940
abbrev q136 := q1i8 &&& qvv
abbrev q53 := q3l qvv q1ia [1,2,3,6,8,11,4]
def qzy := (1,qvv,q53,7,q136)
def q13w (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de71b65655375068f35844a3891cc2c52040c65c2501012 6 i.val)
theorem qs4 : q1hu 1 qvv q53 q136 7 := q1i6 q13w qyt
def qsz := 0x269a6026
abbrev qsv := q1i8 &&& qsz
abbrev q4d := q3l qsz q1ia [0,2,3,7,8,11,4]
def q11a := (1,qsz,q4d,6,qsv)
def qss : List (Nat × Nat × List Nat × Nat × Nat) := [q1dv]
def qrh : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[19,2,14,20,17,19,19,19,19,19,19,19,1,13,5,23,25,26,29,1,1,1,1,1],rfl⟩
def qi8 := (0xd0502e140285002140b84c1a130e8440a11068380202,10)
def qa9 := q2i q4d []
def qm9 := q4s 0x61 0x393458d006e 4 2 12 1 1 2
def qut := qjo 2 13 0x31a21b8
def q14r := qbw qsz 10 (qew q4d 0x33c30c3f003801 0x2086b20014d20048c5 10) 5 qut
def qhj := qur qsz q4d 5 1 qut
def qdf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de65c6da75835654e4524d03d45cc2ca2481c60440c2140 6 i.val)
def q2b (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de65c6da75835654e4524d03d45cc2ca2481c60440c2140 6 i.val)
def qbm : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfdd659fdd, 0), (0x20000, 2), (0x2000002, 4), (0x4000, 6), (0x2000, 10)], [(0x80000, 2), (0x20000020, 4), (0x100000, 6), (0x800000, 10)])],qdf,q2b)]
def qoq := q14a qbm
set_option maxHeartbeats 0 in
theorem qsa : qkc qsz qsv 36 qoq := q2s (by decide +kernel)
def qox := qdo qsz qsv qrh (q2p qsv qss) 2 qhj qoq qm9 qi8 q14r
def qj6 (t : Nat) : Bool := let s := qm1 q4d 5 1 t; !q3o qa9 s.2.2.1 || q15u qsz qsv qrh (q2p qsv qss) s || q1hw 2 qhj qoq qm9 0 t s
set_option maxHeartbeats 0 in
theorem q5z : qqy 0 128 qj6 = true := by decide +kernel
theorem qpa : qaf qsz qsv qrh (q2p qsv qss) qa9 (q1hw 2 qhj qoq qm9 0) q4d 5 1 = true := q5z
set_option maxHeartbeats 0 in
theorem qh4 : qqy 0 2 qox = true := by decide +kernel
theorem qh9 : qqy 0 2 qox = true := qh4
theorem ql8 : q1i0 qss := qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qz5
set_option maxHeartbeats 0 in
theorem qli : q1hu 1 qsz q4d qsv 6 := q1he qsa qxi ql8 qpa qh9
def qxg := 0x279c09c0
abbrev qvx := q1i8 &&& qxg
abbrev q5n := q3l qxg q1ia [1,3,6,7,8,11,4]
def qx7 := (1,qxg,q5n,6,qvx)
def qtm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6d72d669545421060f39218d30a2451036420531c0 6 i.val)
theorem qo8 : q1hu 1 qxg q5n qvx 6 := q1i6 qtm qli
def q14v := 0x279e7000
abbrev q10n := q1i8 &&& q14v
abbrev q4m := q3l q14v q1ia [2,3,6,7,8,11,4]
def q108 := (1,q14v,q4m,7,q10n)
def qxy (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de71b59540f74b5ca25160848718c6454c40cd68250100e 6 i.val)
theorem qm8 : q1hu 1 q14v q4m q10n 7 := q1i6 qxy qyt
def qvy := 0x2baeb000
abbrev q156 := q1i8 &&& qvy
abbrev q5o := q3l qvy q1ia [2,3,6,7,9,11,4]
def qx9 := (1,qvy,q5o,8,q156)
def qu5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de71a59440e5cb54a4d24493c834c1c61440c27416c0658 6 i.val)
theorem qo3 : q1hu 1 qvy q5o q156 8 := q1i6 qu5 qvj
def qsg := 0x2d02db40
abbrev qw1 := q1i8 &&& qsg
abbrev q5a := q3l qsg q1ia [1,2,6,8,9,11,4]
def qxw := (1,qsg,q5a,7,qw1)
def q126 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de7195d655431348f44e61035b75a2871440c21810092c8 6 i.val)
theorem qqz : q1hu 1 qsg q5a qw1 7 := q1i6 q126 qyx
def q145 := 0x2db40b40
abbrev qz1 := q1i8 &&& q145
abbrev q4o := q3l q145 q1ia [1,3,6,8,9,11,4]
def q11y := (1,q145,q4o,7,qz1)
def q12p : List (Nat × Nat × List Nat × Nat × Nat) := [q16v]
def qr3 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18,8,20,9,24,27,18,18,18,18,18,18,6,21,11,23,26,29,6,6,6,6,6,6],rfl⟩
def qh3 := (0xe86c341b0a86c3a180d0600c180d0502e140b8482a120304816090d0201608,14)
def qab := q2i q4o []
def qmf := q4s 0x4 0x37e5e5741f 6 3 7 1 2 3
def q13g := qjo 2 9 0x2f87c
def q14y := qbw q145 14 (qew q4o 0x3f000003804030c73803e0007 0x368291948104a0810821c010d 14) 6 q13g
def qji := qur q145 q4o 6 1 q13g
def qce (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de5dc51565275669b4d84503ce34c2ca2091c61440c2040 6 i.val)
def q1d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de5dc51565275669b4d84503ce34c2ca2091c61440c2040 6 i.val)
def qdr (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de2dc2066497566984db4503ce34c5ca5121d51440c2040 6 i.val)
def q28 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de5dc4956542d61894c84503ce34c74a61b1da1440c2040 6 i.val)
def qbc : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfd24bfcff, 0), (0x100, 1), (0x200000, 5), (0x840000, 6), (0x100000, 7)], [(0x200, 1), (0x4000000, 5), (0x21000000, 6), (0x8000000, 7)])],qce,q1d),([([(0xfd24bf4bf, 0), (0x200, 15), (0x800, 18), (0x100, 19), (0x40, 20)], [(0x1000000, 4), (0x4000000, 5), (0x20000000, 6), (0x8000000, 9), (0x40000, 10), (0x100000, 11), (0x800000, 12), (0x200000, 15)])],qdr,q28)]
def qmk := q14a qbc
set_option maxHeartbeats 0 in
theorem ql3 : qkc q145 qz1 36 qmk := q2s (by decide +kernel)
def qpm := qdo q145 qz1 qr3 (q2p qz1 q12p) 2 qji qmk qmf qh3 q14y
def qhi (t : Nat) : Bool := let s := qm1 q4o 6 1 t; !q3o qab s.2.2.1 || q15u q145 qz1 qr3 (q2p qz1 q12p) s || q1hw 2 qji qmk qmf 0 t s
set_option maxHeartbeats 0 in
theorem q5u : qqy 0 128 qhi = true := by decide +kernel
theorem qpp : qaf q145 qz1 qr3 (q2p qz1 q12p) qab (q1hw 2 qji qmk qmf 0) q4o 6 1 = true := q5u
set_option maxHeartbeats 0 in
theorem qhf : qqy 0 2 qpm = true := by decide +kernel
theorem qhk : qqy 0 2 qpm = true := qhf
theorem qlz : q1i0 q12p := qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qvh
set_option maxHeartbeats 0 in
theorem qmw : q1hu 1 q145 q4o qz1 7 := q1he ql3 qyp qlz qpp qhk
def q10e := 0x2ebae000
abbrev qwb := q1i8 &&& q10e
abbrev q4e := q3l q10e q1ia [2,3,7,8,9,11,4]
def qwv := (1,q10e,q4e,7,qwb)
def qyn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de71859240c64b34a2536c83c71957454440d7682381014 6 i.val)
theorem qrm : q1hu 1 q10e q4e qwb 7 := q1i6 qyn qyt
def q143 := 0x39e79000
abbrev qvi := q1i8 &&& q143
abbrev q4y := q3l q143 q1ia [2,3,6,9,10,11,4]
def q13x := (1,q143,q4y,7,qvi)
def qtz (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de69951338d2d830a25221b3c719515d4440d709c401016 6 i.val)
theorem qrs : q1hu 1 q143 q4y qvi 7 := q1i6 qtz qxf
def q146 := 0x2c02c02cb
abbrev qu0 := q1i8 &&& q146
abbrev q41 := q3l q146 q1ia [0,1,3,6,7,9,5]
def qvs := (1,q146,q41,7,qu0)
def qtr (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e281d71b6996175948515502433ce34c2ca7c84c51c1784482180 6 i.val)
theorem qnf : q1hu 1 q146 q41 qu0 7 := q1i6 qtr qse
def qxh := 0x34d340340
abbrev qtq := q1i8 &&& qxh
abbrev q5s := q3l qxh q1ia [1,3,4,6,8,9,5]
def qx3 := (1,qxh,q5s,7,qtq)
def qty (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e27dd7198576d558981369444840f38d30b78a6121c61440c2040 6 i.val)
theorem qr6 : q1hu 1 qxh q5s qtq 7 := q1i6 qty qmw
def qsf := 0x38e380380
abbrev qxl := q1i8 &&& qsf
abbrev q56 := q3l qsf q1ia [1,3,4,7,8,9,5]
def q113 := (1,qsf,q56,7,qxl)
def q13i (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e279d7185d649140f84e54d6c930b2861447c34c2647801500688 6 i.val)
theorem qp3 : q1hu 1 qsf q56 qxl 7 := q1i6 q13i qse
def q10r := 0x555015015
abbrev qyc := q1i8 &&& q10r
abbrev q5k := q3l q10r q1ia [0,2,4,6,8,10,5]
def qst := (1,q10r,q5k,7,qyc)
def q149 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e17dd6d95d65544d279130f60034b289207886405704803381682 6 i.val)
theorem qpl : q1hu 1 q10r q5k qyc 7 := q1i6 q149 qse
def q159 := 0xbc0bef
abbrev qyl := q1i8 &&& q159
abbrev q4h := q3l q159 q1ia [0,1,6,7,8,9,11,3]
def q109 := (1,q159,q4h,8,qyl)
def q148 : List (Nat × Nat × List Nat × Nat × Nat) := [q17g,q1f7]
def qr8 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,2,8,3,9,18,19,20,0,0,0,0,6,1,7,5,11,21,23,6,6,6,6,6],rfl⟩
def qjx := (0x0,0)
def qak := q2i q4h []
def qnz := q4s 0x0 0x0 2 1 1 1 1 1
def qsp : Nat → Nat × Nat := fun _ => (0,0)
def quq := qbw q159 0 (qew q4h 0x0 0x0 0) 7 qsp
def qii := qur q159 q4h 7 1 qsp
def qrw := qdo q159 qyl qr8 (q2p qyl q148) 0 qii #[] qnz qjx quq
def qh7 (t : Nat) : Bool := let s := qm1 q4h 7 1 t; !q3o qak s.2.2.1 || q15u q159 qyl qr8 (q2p qyl q148) s || q1hw 0 qii #[] qnz 0 t s
set_option maxHeartbeats 0 in
theorem q68 : qqy 0 256 qh7 = true := by decide +kernel
theorem qme : qaf q159 qyl qr8 (q2p qyl q148) qak (q1hw 0 qii #[] qnz 0) q4h 7 1 = true := q68
theorem qio : qqy 0 0 qrw = true := rfl
theorem qoc : q1i0 q148 := qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qse) q15p
set_option maxHeartbeats 0 in
theorem qkt : q1hu 1 q159 q4h qyl 8 := q1he (qhm (m:=q159) (g:=qyl) (w:=36)) q12g qoc qme qio
def qv3 := 0xbef02f
abbrev qtc := q1i8 &&& qv3
abbrev q51 := q3l qv3 q1ia [0,2,6,7,8,9,11,3]
def q129 := (1,qv3,q51,9,qtc)
def qv8 : List (Nat × Nat × List Nat × Nat × Nat) := [q19o,q1gn,q16p,q1bb,q1f8]
def qkp : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,2,14,3,15,17,18,19,20,0,0,0,12,1,13,5,21,23,12,12,12,12,12,12],rfl⟩
def qi7 := (0xb8502a140b84c2a130684c02130b8482a120604802120b8441811028442a0f0283c1a0e060382a030600c0a03028080202060000200,24)
def q6f := q2i q51 []
def qlq := q4s 0x2330000000212000008054c000004c51200101000f134885000000000011004 0x61903534044041564050d011034e653b794cd993b364c64d05734058cd53334c80d7003448075001c358f0c342a4d00a33120c9c90361c0d2b34298d00e0432c0a4602810074301c0804c10123c3bc50ee803b4006f 10 4 12 5 1 4
def qx8 := qjo 5 16 0x6830c818681066b0c8146814669003b0069103901de00866c78d684c0526662a06c764e8068705061dc003a10381026102410de0
def qtu := qbw qv3 24 (qew q51 0xffc000003800000670c0018c3c000003c003003f8000007f 0xf32440a22a185104400000000c41050090a20891a2044a1d 24) 8 qx8
def qim := qur qv3 q51 8 1 qx8
def qbz (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da65835630e44f4d04945d52ca2481c6044002143 6 i.val)
def q1c (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da65835630e44f4d04945d52ca2481c6044002143 6 i.val)
def qdh : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfff410fd4, 0), (0x20000, 2), (0x8001, 3), (0x2, 4), (0x4000, 6), (0x1000, 9), (0x2000, 10)], [(0x80000, 2), (0x40008, 3), (0x20, 4), (0x100000, 6), (0x200000, 9), (0x800000, 10)])],qbz,q1c)]
def qs2 := q14a qdh
set_option maxHeartbeats 0 in
theorem qol : qkc qv3 qtc 36 qs2 := q2s (by decide +kernel)
def qmc := qdo qv3 qtc qkp (q2p qtc qv8) 26 qim qs2 qlq qi7 qtu
def qgq (t : Nat) : Bool := let s := qm1 q51 8 1 t; !q3o q6f s.2.2.1 || q15u qv3 qtc qkp (q2p qtc qv8) s || q1hw 26 qim qs2 qlq 0 t s
set_option maxHeartbeats 0 in
theorem q5d : qqy 0 256 qgq = true := by decide +kernel
theorem qkk : qaf qv3 qtc qkp (q2p qtc qv8) q6f (q1hw 26 qim qs2 qlq 0) q51 8 1 = true := q5d
set_option maxHeartbeats 0 in
theorem qjv : qqy 0 16 qmc = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qeo : qqy 16 10 qmc = true := by decide +kernel
theorem qc0 : qqy 0 26 qmc = true := (@q2d 0 16 10 qmc qjv qeo)
theorem qgu : qqy 0 26 qmc = true := qc0
theorem qko : q1i0 qv8 := qbv (qbv (qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qvj) q14b) qyx) q102) q137
set_option maxHeartbeats 0 in
theorem qm2 : q1hu 1 qv3 q51 qtc 9 := q1he qol q10f qko qkk qgu
def q13m := 0x2f02f02f
abbrev qtp := q1i8 &&& q13m
abbrev q4i := q3l q13m q1ia [0,2,6,7,8,9,11,4]
def qyh := (1,q13m,q4i,8,qtp)
def quh (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de71759551335230f44e40b28920764661b75a044003142 6 i.val)
theorem qoh : q1hu 1 q13m q4i qtp 8 := q1i6 quh qkt
def qv7 := 0x2fbc002f
abbrev q10b := q1i8 &&& qv7
abbrev q5c := q3l qv7 q1ia [0,3,6,7,8,9,11,4]
def qw4 := (1,qv7,q5c,8,q10b)
def q14u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de7164503ce5cd5524d430b2892077466d865a1440c0042 6 i.val)
theorem qly : q1hu 1 qv7 q5c q10b 8 := q1i6 q14u qkt
def q10t := 0x2fbc0bc0
abbrev qtd := q1i8 &&& q10t
abbrev q4w := q3l q10t q1ia [1,3,6,7,8,9,11,4]
def qsl := (1,q10t,q4w,8,qtd)
def q110 : List (Nat × Nat × List Nat × Nat × Nat) := [qz8,q11y]
def qmu : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18,19,8,20,9,24,27,18,18,18,18,18,6,7,21,11,23,25,26,29,6,6,6,6],rfl⟩
def qjj := (0x0,0)
def q7i := q2i q4w []
def qld := q4s 0x0 0x0 2 1 1 1 1 1
def q12h : Nat → Nat × Nat := fun _ => (0,0)
def qul := qbw q10t 0 (qew q4w 0x0 0x0 0) 7 q12h
def qjb := qur q10t q4w 7 1 q12h
def qrj := qdo q10t qtd qmu (q2p qtd q110) 0 qjb #[] qld qjj qul
def qgg (t : Nat) : Bool := let s := qm1 q4w 7 1 t; !q3o q7i s.2.2.1 || q15u q10t qtd qmu (q2p qtd q110) s || q1hw 0 qjb #[] qld 0 t s
set_option maxHeartbeats 0 in
theorem q3w : qqy 0 256 qgg = true := by decide +kernel
theorem qqd : qaf q10t qtd qmu (q2p qtd q110) q7i (q1hw 0 qjb #[] qld 0) q4w 7 1 = true := q3w
theorem qjn : qqy 0 0 qrj = true := rfl
theorem qn9 : q1i0 q110 := qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qmw) qs9
set_option maxHeartbeats 0 in
theorem qlm : q1hu 1 q10t q4w qtd 8 := q1he (qhm (m:=q10t) (g:=qtd) (w:=36)) q10v qn9 qqd qjn
def qwx := 0x640659659
abbrev qwc := q1i8 &&& qwx
abbrev q5r := q3l qwx q1ia [0,1,2,3,6,9,10,5]
def q11p := (1,qwx,q5r,8,qwc)
def q114 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e07dd71b79a48c18085954f24361751344e88d5902842c81c5081 6 i.val)
theorem qp8 : q1hu 1 qwx q5r qwc 8 := q1i6 q114 qlm
def qxt := 0xaebaeb
abbrev qy7 := q1i8 &&& qxt
abbrev q5m := q3l qxt q1ia [0,1,2,6,7,9,11,3]
def q151 := (1,qxt,q5m,9,qy7)
def qzf : List (Nat × Nat × List Nat × Nat × Nat) := [q1e1,q1cm,q16z,q1f7,q17s,q197,q1cz,q18y,q18g,q17j,q1f8]
def qp7 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,15,17,18,19,0,0,0,0,0,6,12,1,7,13,5,11,21,23,6,6,6],rfl⟩
def qhr := (0x2e130a84c1a130384c0a130084c2e120a8481812030482e110a8441a110604416110284402110a83c1a0f0603c020f0a82416090302402090a80c1a030280c02030b8001a00060000c00028000200,35)
def qa3 := q2i q5m []
def qql := q4s 0x9230009110000009010008f18e18b30000008928810008718520007ba7837710007617420007220000006e40000006c20000006a20000000006735e95a45825715435225114e34d14940000000004634510004410004310004123a73730003610003510003413042792610002510002412132011f10001c31a21820001620000001420000001220000000000000e4059005 0x593285731c520345ec405503459c405102857c4054034500285502854010510105193452c40500105ff4c5dc4a5c94e5b64e5a334583285631c530404f0344e0284a628473284531c3c01c4a634420343b01c476343f01c45629410363e01e4401242034410103f01c3e0103c3363b0363a01e4c9354b6424962a483424632a4331c400423d02a3902835628323283031c220342e034290282102835634280342001c2d034270281f02832634260341e01c1d028306292c036240281c01e2e3342d0342c01025010213281f328256291d31d2a93522629293362831e270362601e240102131c1f01c1d010213281f3281d628229342031c1e01c1c01037935366423462a333423132a2f31c2b042230341b02a16034180361693419c4217c4015042050281162811628080280401c0b0340301c070280201c0a0360d02a0b0340a0280832807028059360432a030360202a13c4212936106360f3420e3360c3340904206036010284d0fd380f51a0ed140dd000bd 12 4 12 7 1 4
def q10q := qjo 7 19 0xf4c9d8817b12a74a74e64e9c6693b102c9944ec40ae639380a2a008540409d881424d28808500349c051383f4049ab964272c69298a9c9a1396348e654e58a620094431c720690404208213901c7c020f80a9c99b3a0367403ce80a1c87a8093536c846d8d1ab151b34236c68c8ca8db14b031c36668b00d160082c0423726a90cd9218f240364803c918a52808240343726870ca1098e1c3283e038718a0e8081c02a361da03108a81b18c402b26858108a86e80c420326c058a08b1b013420266c040a8699a0103414050281080994070280e06c064d811950203604054080a0085e80
def q14h := qbw qxt 35 (qew q5m 0xffc000000007f000000001ffe07e000000003c00007e007ff000000001e000000003ff 0xc33044441144604289044111001a045455100c41101841186046041080c020600c44c3 35) 8 q10q
def qib := qur qxt q5m 8 1 q10q
def qqr := qdo qxt qy7 qp7 (q2p qy7 qzf) 96 qib #[] qql qhr q14h
def qhb (t : Nat) : Bool := let s := qm1 q5m 8 1 t; !q3o qa3 s.2.2.1 || q15u qxt qy7 qp7 (q2p qy7 qzf) s || q1hw 96 qib #[] qql 0 t s
set_option maxHeartbeats 0 in
theorem q5l : qqy 0 256 qhb = true := by decide +kernel
theorem qml : qaf qxt qy7 qp7 (q2p qy7 qzf) qa3 (q1hw 96 qib #[] qql 0) q5m 8 1 = true := q5l
set_option maxHeartbeats 0 in
theorem qi2 : qqy 0 16 qqr = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfl : qqy 16 16 qqr = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qf0 : qqy 32 16 qqr = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qg3 : qqy 48 16 qqr = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfg : qqy 64 16 qqr = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qg9 : qqy 80 16 qqr = true := by decide +kernel
theorem qbl : qqy 0 96 qqr = true := (@q2d 0 48 48 qqr (@q2d 0 16 32 qqr qi2 (@q2d 16 16 16 qqr qfl qf0)) (@q2d 48 16 32 qqr qg3 (@q2d 64 16 16 qqr qfg qg9)))
theorem qjp : qqy 0 96 qqr = true := qbl
theorem qpd : q1i0 qzf := qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qvj) qti) qyr) qyi) qyw) qyt) q138) qse) q14k) qx2) q13z
set_option maxHeartbeats 0 in
theorem qo5 : q1hu 1 qxt q5m qy7 9 := q1he (qhm (m:=qxt) (g:=qy7) (w:=36)) q10w qpd qml qjp
def qye := 0xf3c03cf
abbrev qsq := q1i8 &&& qye
abbrev q4g := q3l qye q1ia [0,1,3,6,7,8,9,4]
def q12t := (1,qye,q4g,8,qsq)
def q123 : List (Nat × Nat × List Nat × Nat × Nat) := [q17g,qz8]
def qr9 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,18,19,2,8,20,3,9,24,27,0,0,6,1,7,21,25,26,6,6,6,6,6,6],rfl⟩
def qhn := (0x0,0)
def q9w := q2i q4g []
def qmj := q4s 0x0 0x0 2 1 1 1 1 1
def qy4 : Nat → Nat × Nat := fun _ => (0,0)
def q14l := qbw qye 0 (qew q4g 0x0 0x0 0) 7 qy4
def qgs := qur qye q4g 7 1 qy4
def qpu := qdo qye qsq qr9 (q2p qsq q123) 0 qgs #[] qmj qhn q14l
def qjy (t : Nat) : Bool := let s := qm1 q4g 7 1 t; !q3o q9w s.2.2.1 || q15u qye qsq qr9 (q2p qsq q123) s || q1hw 0 qgs #[] qmj 0 t s
set_option maxHeartbeats 0 in
theorem q5b : qqy 0 256 qjy = true := by decide +kernel
theorem qp1 : qaf qye qsq qr9 (q2p qsq q123) q9w (q1hw 0 qgs #[] qmj 0) q4g 7 1 = true := q5b
theorem qgf : qqy 0 0 qpu = true := rfl
theorem qp2 : q1i0 q123 := qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qs9) q15p
set_option maxHeartbeats 0 in
theorem qn5 : q1hu 1 qye q4g qsq 8 := q1he (qhm (m:=qye) (g:=qsq) (w:=36)) qwe qp2 qp1 qgf
def qzm := 0xf3cf00f
abbrev q10g := q1i8 &&& qzm
abbrev q5i := q3l qzm q1ia [0,2,3,6,7,8,9,4]
def qyy := (1,qzm,q5i,8,q10g)
def qtt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75c6da6585d65544d24502ca2481c63ce34c1440c2040 6 i.val)
theorem qo0 : q1hu 1 qzm q5i q10g 8 := q1i6 qtt qn5
def quu := 0x279c09e7
abbrev q12x := q1i8 &&& quu
abbrev q3z := q3l quu q1ia [0,1,3,6,7,8,11,4]
def q12y := (1,quu,q3z,7,q12x)
def qxq : List (Nat × Nat × List Nat × Nat × Nat) := [q1f9,qx7]
def ql7 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,18,19,2,8,20,24,0,0,0,0,0,6,1,7,5,11,23,25,26,29,6,6,6],rfl⟩
def qgz := (0x3a180d06032180b8600c180d0502e140384c0a130b8200e080d0080c00,13)
def qaq := q2i q3z []
def qmo := q4s 0x31029301 0x80a10085c40e650cc7081a00ee 6 3 12 2 1 3
def qtk := qjo 3 13 0xc708208342770
def q13f := qbw quu 13 (qew q3z 0xf80000019c030f8083c0018003 0xe414961104424080892024a010 13) 6 qtk
def qiq := qur quu q3z 6 1 qtk
def qdq (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de2dc6c61c85d65524d44503ce34c74a25865a1440c0042 6 i.val)
def q21 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de2dc6c61c85d65524d44503ce34c74a25865a1440c0042 6 i.val)
def qdz : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfd8ebf63a, 0), (0x40001, 2), (0x100, 16), (0x880, 18), (0x40, 20)], [(0x100004, 2), (0x1000000, 16), (0x22000000, 18), (0x4000000, 20)])],qdq,q21)]
def qlu := q14a qdz
set_option maxHeartbeats 0 in
theorem qmh : qkc quu q12x 36 qlu := q2s (by decide +kernel)
def qp9 := qdo quu q12x ql7 (q2p q12x qxq) 4 qiq qlu qmo qgz q13f
def qhs (t : Nat) : Bool := let s := qm1 q3z 6 1 t; !q3o qaq s.2.2.1 || q15u quu q12x ql7 (q2p q12x qxq) s || q1hw 4 qiq qlu qmo 0 t s
set_option maxHeartbeats 0 in
theorem q4v : qqy 0 256 qhs = true := by decide +kernel
theorem qq6 : qaf quu q12x ql7 (q2p q12x qxq) qaq (q1hw 4 qiq qlu qmo 0) q3z 6 1 = true := q4v
set_option maxHeartbeats 0 in
theorem qjq : qqy 0 4 qp9 = true := by decide +kernel
theorem qgh : qqy 0 4 qp9 = true := qjq
theorem qna : q1i0 qxq := qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qo8) qw5
set_option maxHeartbeats 0 in
theorem qs1 : q1hu 1 quu q3z q12x 7 := q1he qmh q112 qna qq6 qgh
def q150 := 0x279e7027
abbrev qzh := q1i8 &&& q150
abbrev q4z := q3l q150 q1ia [0,2,3,6,7,8,11,4]
def q14f := (1,q150,q4z,8,qzh)
def qu4 : List (Nat × Nat × List Nat × Nat × Nat) := [q16p,q108]
def qnj : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,18,19,2,14,20,17,24,0,0,0,0,12,1,13,5,23,25,26,29,12,12,12,12],rfl⟩
def qgj := (0x0,0)
def qao := q2i q4z []
def qoo := q4s 0x0 0x0 2 1 1 1 1 1
def q111 : Nat → Nat × Nat := fun _ => (0,0)
def qym := qbw q150 0 (qew q4z 0x0 0x0 0) 7 q111
def qjz := qur q150 q4z 7 1 q111
def qr1 := qdo q150 qzh qnj (q2p qzh qu4) 0 qjz #[] qoo qgj qym
def qk5 (t : Nat) : Bool := let s := qm1 q4z 7 1 t; !q3o qao s.2.2.1 || q15u q150 qzh qnj (q2p qzh qu4) s || q1hw 0 qjz #[] qoo 0 t s
set_option maxHeartbeats 0 in
theorem q4r : qqy 0 256 qk5 = true := by decide +kernel
theorem qn0 : qaf q150 qzh qnj (q2p qzh qu4) qao (q1hw 0 qjz #[] qoo 0) q4z 7 1 = true := q4r
theorem qjk : qqy 0 0 qr1 = true := rfl
theorem qpx : q1i0 qu4 := qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qm8) qyx
set_option maxHeartbeats 0 in
theorem qn2 : q1hu 1 q150 q4z qzh 8 := q1he (qhm (m:=q150) (g:=qzh) (w:=36)) q106 qpx qn0 qjk
def qsh := 0x2baebac0
abbrev q11o := q1i8 &&& qsh
abbrev q3p := q3l qsh q1ia [1,2,3,6,7,9,11,4]
def qw6 := (1,qsh,q3p,9,q11o)
def qxc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de71a59440e5ca5484d24453c434c2c32421c67416c0658 6 i.val)
theorem qrx : q1hu 1 qsh q3p q11o 9 := q1i6 qxc qo5
def qus := 0x2db6d02d
abbrev qzq := q1i8 &&& qus
abbrev q52 := q3l qus q1ia [0,2,3,6,8,9,11,4]
def qzu := (1,qus,q52,8,qzq)
def q103 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de71961a75b59330e44f40d2ca2481c64945d5101002143 6 i.val)
theorem qm5 : q1hu 1 qus q52 qzq 8 := q1i6 q103 qn5
def qxr := 0x2ebaeb80
abbrev qw2 := q1i8 &&& qxr
abbrev q6a := q3l qxr q1ia [1,2,3,7,8,9,11,4]
def qyo := (1,qxr,q6a,8,qw2)
def q14o (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de65c61a75b35648e44f4d03145d52861440c21c10082c9 6 i.val)
theorem qn1 : q1hu 1 qxr q6a qw2 8 := q1i6 q14o qn2
def q14g := 0x35d75d40
abbrev q10m := q1i8 &&& q14g
abbrev q4q := q3l q14g q1ia [1,2,3,6,8,10,11,4]
def qxm := (1,q14g,q4q,8,q10m)
def quv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75b6572d16954d420e60f35218c2471440c2701016290 6 i.val)
theorem qmn : q1hu 1 q14g q4q q10m 8 := q1i6 quv qn2
def q15i := 0x36db6036
abbrev q14i := q1i8 &&& q15i
abbrev q4x := q3l q15i q1ia [0,2,3,7,8,10,11,4]
def qwq := (1,q15i,q4x,7,q14i)
def q13y (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de75b61715169549408e3cc2ca24864719304d703016110 6 i.val)
theorem qnl : q1hu 1 q15i q4x q14i 7 := q1i6 q13y qs1
def q11k := 0x3c03c03cf
abbrev qz0 := q1i8 &&& q11k
abbrev q57 := q3l q11k q1ia [0,1,3,6,7,8,9,5]
def qvn : List (Nat × Nat × List Nat × Nat × Nat) := [q17v,q1ae,q17g,qvs]
def qpy : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,18,19,2,8,20,3,9,0,0,0,0,6,1,7,21,30,31,32,33,6,6,6,6],rfl⟩
def qic := (0x2a14030503e130a84c0e130084c3c120a8484209100200e08030204203008083c00030000200,17)
def q7l := q2i q57 []
def qqj := q4s 0x301 0x26423c7a58d4714805f 6 3 11 3 1 3
def q11g := qjo 3 14 0x3211c7a71a9c5242f8
def q14q := qbw q11k 17 (qew q57 0x44301d078000303ff80003c0001f 0x22ca48c400100584942134880120c40809 17) 7 q11g
def qj7 := qur q11k q57 7 1 q11g
def qn4 := qdo q11k qz0 qpy (q2p qz0 qvn) 5 qj7 #[] qqj qic q14q
def qk2 (t : Nat) : Bool := let s := qm1 q57 7 1 t; !q3o q7l s.2.2.1 || q15u q11k qz0 qpy (q2p qz0 qvn) s || q1hw 5 qj7 #[] qqj 0 t s
set_option maxHeartbeats 0 in
theorem q45 : qqy 0 256 qk2 = true := by decide +kernel
theorem qmx : qaf q11k qz0 qpy (q2p qz0 qvn) q7l (q1hw 5 qj7 #[] qqj 0) q57 7 1 = true := q45
set_option maxHeartbeats 0 in
theorem qkd : qqy 0 5 qn4 = true := by decide +kernel
theorem qgl : qqy 0 5 qn4 = true := qkd
theorem qrc : q1i0 qvn := qbv (qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qnf) q15p) qug) qxo
set_option maxHeartbeats 0 in
theorem qnu : q1hu 1 q11k q57 qz0 8 := q1he (qhm (m:=q11k) (g:=qz0) (w:=36)) qt4 qrc qmx qgl
def q12u := 0x3cf3c000f
abbrev qvm := q1i8 &&& q12u
abbrev q5f := q3l q12u q1ia [0,3,4,6,7,8,9,5]
def qze := (1,q12u,q5f,8,qvm)
def q147 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e285e7e075c5d64503ce5524d434c2ca2481c66d865a1440c0042 6 i.val)
theorem qp0 : q1hu 1 q12u q5f qvm 8 := q1i6 q147 qnu
def qsj := 0x3cf3c03c0
abbrev qtx := q1i8 &&& qsj
abbrev q3v := q3l qsj q1ia [1,3,4,6,7,8,9,5]
def qv2 := (1,qsj,q3v,8,qtx)
def q10o : List (Nat × Nat × List Nat × Nat × Nat) := [qx3,q113]
def qo1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18,24,19,8,20,9,27,18,18,18,18,18,6,7,25,26,21,30,31,32,33,6,6,6],rfl⟩
def qkg := (0x0,0)
def q76 := q2i q3v []
def qsb := q4s 0x0 0x0 2 1 1 1 1 1
def q14d : Nat → Nat × Nat := fun _ => (0,0)
def qzw := qbw qsj 0 (qew q3v 0x0 0x0 0) 7 q14d
def qjr := qur qsj q3v 7 1 q14d
def qmr := qdo qsj qtx qo1 (q2p qtx q10o) 0 qjr #[] qsb qkg qzw
def qh0 (t : Nat) : Bool := let s := qm1 q3v 7 1 t; !q3o q76 s.2.2.1 || q15u qsj qtx qo1 (q2p qtx q10o) s || q1hw 0 qjr #[] qsb 0 t s
set_option maxHeartbeats 0 in
theorem q62 : qqy 0 256 qh0 = true := by decide +kernel
theorem qrv : qaf qsj qtx qo1 (q2p qtx q10o) q76 (q1hw 0 qjr #[] qsb 0) q3v 7 1 = true := q62
theorem qif : qqy 0 0 qmr = true := rfl
theorem qqx : q1i0 q10o := qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qp3) qr6
set_option maxHeartbeats 0 in
theorem qrd : q1hu 1 qsj q3v qtx 8 := q1he (qhm (m:=qsj) (g:=qtx) (w:=36)) q14s qqx qrv qif
def q14c := 0x75d01d740
abbrev qua := q1i8 &&& q14c
abbrev q4j := q3l q14c q1ia [1,2,4,6,8,9,10,5]
def q15l := (1,q14c,q4j,8,qua)
def q133 : List (Nat × Nat × List Nat × Nat × Nat) := [q1g5,q1b8,q11s]
def qmi : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[24,8,14,9,15,27,16,24,24,24,24,24,6,12,26,10,28,30,32,33,34,6,6,6],rfl⟩
def qjm := (0x421b0e06c341b0f06038180d06018180306044100604014101083c180f100383c0e060384209050240c09100203c08050200c08,23)
def q9c := q2i q4j []
def qq3 := q4s 0x79007100620000004b4100392a05 0x68202d8c1526a96403b1498ca8a054201c11940d8d02050e07f603ba01bc80be003f 8 3 12 4 1 3
def qup := qjo 4 16 0x7f0040d0770630b9359640906f0629532a502a505f063413282028103f0
def q10y := qbw q14c 23 (qew q4j 0x1c0038063800038f1f0001fe000003fc000007f 0x90969891408a00420120208134b2ad8000009240009033 23) 7 qup
def qis := qur q14c q4j 7 1 qup
def qpf := qdo q14c qua qmi (q2p qua q133) 15 qis #[] qq3 qjm q10y
def qi4 (t : Nat) : Bool := let s := qm1 q4j 7 1 t; !q3o q9c s.2.2.1 || q15u q14c qua qmi (q2p qua q133) s || q1hw 15 qis #[] qq3 0 t s
set_option maxHeartbeats 0 in
theorem q43 : qqy 0 256 qi4 = true := by decide +kernel
theorem qrr : qaf q14c qua qmi (q2p qua q133) q9c (q1hw 15 qis #[] qq3 0) q4j 7 1 = true := q43
set_option maxHeartbeats 0 in
theorem qhd : qqy 0 15 qpf = true := by decide +kernel
theorem qie : qqy 0 15 qpf = true := qhd
theorem qo2 : q1i0 q133 := qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qms) q11r) qt5
set_option maxHeartbeats 0 in
theorem qqk : q1hu 1 q14c q4j qua 8 := q1he (qhm (m:=q14c) (g:=qua) (w:=36)) q132 qo2 qrr qie
def q15q := 0x78079e01e
abbrev qv4 := q1i8 &&& q15q
abbrev q4l := q3l q15q q1ia [0,2,3,7,8,9,10,5]
def q12z := (1,q15q,q4l,8,qv4)
def q15a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8de8607e275c6da6585d25544d644c2ca2481c60c20441403ce350 6 i.val)
theorem qq7 : q1hu 1 q15q q4l qv4 8 := q1i6 q15a qnu
def qwg := 0x9c09e7027
abbrev q15r := q1i8 &&& qwg
abbrev q3s := q3l qwg q1ia [0,2,3,6,7,8,11,5]
def q11w := (1,qwg,q3s,8,q15r)
def q13d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x89f81e86374d38c7116da6585954135123d72c10802852481c6103 6 i.val)
theorem qm3 : q1hu 1 qwg q3s q15r 8 := q1i6 q13d qqk
def q11j := 0xb40b6d02d
abbrev qwy := q1i8 &&& q11j
abbrev q6e := q3l q11j q1ia [0,2,3,6,8,9,11,5]
def qtj := (1,q11j,q6e,8,qwy)
def q15n (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x89f7a08e175c6da65859330e44f40d2ca2481c64945d5101002143 6 i.val)
theorem qq2 : q1hu 1 q11j q6e qwy 8 := q1i6 q15n qnu
def q104 := 0xb6d02d02d
abbrev qvk := q1i8 &&& q104
abbrev q4p := q3l q104 q1ia [0,2,4,6,8,9,11,5]
def qt1 := (1,q104,q4p,8,qvk)
def q15v (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x89f7a18e07195d65544d230f44e40d2ca2481c661b75a101003142 6 i.val)
theorem qrp : q1hu 1 q104 q4p qvk 8 := q1i6 q15v qnu
def quk := 0xb6db6d000
abbrev q134 := q1i8 &&& quk
abbrev q5j := q3l quk q1ia [2,3,4,6,8,9,11,5]
def q117 := (1,quk,q5j,8,q134)
def qtw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x89f7a08e171961a75b59330e44f40d2ca2481c64945d51440c2040 6 i.val)
theorem qo7 : q1hu 1 quk q5j q134 8 := q1i6 qtw qrd
def qys := 0x2fbef02f
abbrev qu8 := q1i8 &&& qys
abbrev q65 := q3l qys q1ia [0,2,3,6,7,8,9,11,4]
def q13r := (1,qys,q65,10,qu8)
def qzn : List (Nat × Nat × List Nat × Nat × Nat) := [qwv,qyh,qzu,qyy,qx9,qw4,q11a,q14f,q129]
def qpk : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,18,19,2,14,20,3,15,17,24,27,0,12,1,13,21,5,23,25,26,29,12,12,12],rfl⟩
def qgv := (0xe86c341b0c86c2a1b0e86034180c86018180b8502a140c84c2e130684c02130a8483a11028441a0e0603818030280c3402028080202060000200,26)
def q81 := q2i q65 []
def qqq := q4s 0x6901300415600601 0xe31ce935631d402ac01240107c41531c3036a62823409040102800df 7 3 12 3 1 3
def qtf := qjo 4 16 0xc41331d631c301040363340102810df0
def quz := qbw qys 26 (qew q65 0x3fc00000001803c0006000c067000f0000f0200c03f8000001e0000007f 0x3b8841088918a0410800440004088b1050100308434800010870800122d 26) 9 qtf
def qj0 := qur qys q65 9 1 qtf
def qd6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de65c61a75b35630e44f4d04945d52ca2481c6044002143 6 i.val)
def q20 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8e28607de65c61a75b35630e44f4d04945d52ca2481c6044002143 6 i.val)
def qbs : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfd4410fd4, 0), (0x20000, 2), (0x1008001, 3), (0x2000002, 4), (0x4000, 6), (0x1000, 9), (0x2000, 10)], [(0x80000, 2), (0x8040008, 3), (0x20000020, 4), (0x100000, 6), (0x200000, 9), (0x800000, 10)])],qd6,q20)]
def qp6 := q14a qbs
set_option maxHeartbeats 0 in
theorem qrb : qkc qys qu8 36 qp6 := q2s (by decide +kernel)
def qq4 := qdo qys qu8 qpk (q2p qu8 qzn) 8 qj0 qp6 qqq qgv quz
def qi3 (t : Nat) : Bool := let s := qm1 q65 9 1 t; !q3o q81 s.2.2.1 || q15u qys qu8 qpk (q2p qu8 qzn) s || q1hw 8 qj0 qp6 qqq 0 t s
set_option maxHeartbeats 0 in
theorem q5q : qqy 0 256 qi3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q18 : qqy 256 256 qi3 = true := by decide +kernel
theorem q29 : qqy 0 512 qi3 = true := (@q2d 0 256 256 qi3 q5q q18)
theorem qm4 : qaf qys qu8 qpk (q2p qu8 qzn) q81 (q1hw 8 qj0 qp6 qqq 0) q65 9 1 = true := q29
set_option maxHeartbeats 0 in
theorem qhp : qqy 0 8 qq4 = true := by decide +kernel
theorem qil : qqy 0 8 qq4 = true := qhp
theorem qks : q1i0 qzn := qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qm2) qn2) qli) qly) qo3) qo0) qm5) qoh) qrm
set_option maxHeartbeats 0 in
theorem qoe : q1hu 1 qys q65 qu8 10 := q1he qrb qyj qks qm4 qil
def qt0 := 0x2fbefbc0
abbrev qw9 := q1i8 &&& qt0
abbrev q58 := q3l qt0 q1ia [1,2,3,6,7,8,9,11,4]
def qvc := (1,qt0,q58,10,qw9)
def qy8 : List (Nat × Nat × List Nat × Nat × Nat) := [qzy,q108,qz8,qxw,q19x,qyo,qx9,qsl,qw6]
def qmb : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18,19,8,14,20,9,15,17,24,27,18,18,6,12,7,13,21,11,23,25,26,29,6,6],rfl⟩
def qj4 := (0xe86c341b0c86c2a1b0686c161b0386c3a180d06032180b8601818030602e140a85032130b84c1a130384c2a12060480c120e8442e110684416110a83c160f06838180e0a82416090d0201608038200c08,36)
def q7r := q2i q58 []
def qku := q4s 0x212809f9771d16d1a9000006858b604005e40058c000015247d1100000424f300000388d9000d1308b92a89322400000730006914c00124410ac05 0x5663444340526284e3404233456f4c4c340403343a0344a3345294c483403e334380344a31c4a6404e94c4c3284831c4232842c4044f4c403283e31c3a3283831c5b25858c5854634506284634c3c340360402e0342ec4032f4c3094c2c0342894c260342003420634229421e0421cf4c1033406034186290e334040341231c129351031d0c02a0c01014c410e31c0a0360631d0431c166280834002040341df2a1de241dd1a1db000df 10 3 13 6 1 3
def q12r := qjo 6 19 0x24b0db161b7a6566346d299498a1b4a64832890c8128c7241a636f4c7d88108ca1f18e3e3406c650e0c71c020361df01e98b253166202e034583bc02531301a261dd01284798d100211ef4c383b6018a4c31402c411526a40c74818e0a0101806c28d00118e8631c080800837c0
def qsr := qbw qt0 36 (qew q58 0xfff800000000003c00fe00003300006000cf0001e000001f81c0000007fc000000003fc000000003f 0xe1c1020088524835141002102204080000082a416088200180c0411026912200810488c0060824517 36) 9 q12r
def qhe := qur qt0 q58 9 1 q12r
def qot := qdo qt0 qw9 qmb (q2p qw9 qy8) 46 qhe #[] qku qj4 qsr
def qht (t : Nat) : Bool := let s := qm1 q58 9 1 t; !q3o q7r s.2.2.1 || q15u qt0 qw9 qmb (q2p qw9 qy8) s || q1hw 46 qhe #[] qku 0 t s
set_option maxHeartbeats 0 in
theorem q6b : qqy 0 256 qht = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q25 : qqy 256 256 qht = true := by decide +kernel
theorem q1w : qqy 0 512 qht = true := (@q2d 0 256 256 qht q6b q25)
theorem qof : qaf qt0 qw9 qmb (q2p qw9 qy8) q7r (q1hw 46 qhe #[] qku 0) q58 9 1 = true := q1w
set_option maxHeartbeats 0 in
theorem qgn : qqy 0 16 qot = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qef : qqy 16 16 qot = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfo : qqy 32 14 qot = true := by decide +kernel
theorem qci : qqy 0 46 qot = true := (@q2d 0 16 30 qot qgn (@q2d 16 16 14 qot qef qfo))
theorem qhx : qqy 0 46 qot = true := qci
theorem qrn : q1i0 qy8 := qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qrx) qlm) qo3) qn1) q115) qqz) qs9) qm8) qs4
set_option maxHeartbeats 0 in
theorem qoa : q1hu 1 qt0 q58 qw9 10 := q1he (qhm (m:=qt0) (g:=qw9) (w:=36)) q10p qrn qof qhx
def q131 := 0x3cf3c03cf
abbrev qz2 := q1i8 &&& q131
abbrev q49 := q3l q131 q1ia [0,1,3,4,6,7,8,9,5]
def q155 : List (Nat × Nat × List Nat × Nat × Nat) := [q12t,qv2]
def qq8 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,18,24,19,2,8,20,3,9,27,0,0,6,1,7,25,26,21,30,31,32,33,6,6],rfl⟩
def qik := (0x0,0)
def qai := q2i q49 []
def qs0 := q4s 0x0 0x0 2 1 1 1 1 1
def qzv : Nat → Nat × Nat := fun _ => (0,0)
def qzs := qbw q131 0 (qew q49 0x0 0x0 0) 8 qzv
def qi1 := qur q131 q49 8 1 qzv
def qoj := qdo q131 qz2 qq8 (q2p qz2 q155) 0 qi1 #[] qs0 qik qzs
def qh5 (t : Nat) : Bool := let s := qm1 q49 8 1 t; !q3o qai s.2.2.1 || q15u q131 qz2 qq8 (q2p qz2 q155) s || q1hw 0 qi1 #[] qs0 0 t s
set_option maxHeartbeats 0 in
theorem q4a : qqy 0 256 qh5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1v : qqy 256 256 qh5 = true := by decide +kernel
theorem q1q : qqy 0 512 qh5 = true := (@q2d 0 256 256 qh5 q4a q1v)
theorem qq9 : qaf q131 qz2 qq8 (q2p qz2 q155) qai (q1hw 0 qi1 #[] qs0 0) q49 8 1 = true := q1q
theorem qho : qqy 0 0 qoj = true := rfl
theorem qma : q1i0 q155 := qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qrd) qn5
set_option maxHeartbeats 0 in
theorem qre : q1hu 1 q131 q49 qz2 9 := q1he (qhm (m:=q131) (g:=qz2) (w:=36)) qzb qma qq9 qho
def qzg := 0x75d74075d
abbrev q11f := q1i8 &&& qzg
abbrev q3y := q3l qzg q1ia [0,1,3,4,6,8,9,10,5]
def q11q := (1,qzg,q3y,9,q11f)
def q142 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x8df86089e7596da7185d35545924503ce34c2c72482861410c2100 6 i.val)
theorem qn6 : q1hu 1 qzg q3y q11f 9 := q1i6 q142 qre
def q13j := 0x79e79e01e
abbrev qt2 := q1i8 &&& q13j
abbrev q5p := q3l q13j q1ia [0,2,3,4,7,8,9,10,5]
def qzd := (1,q13j,q5p,9,qt2)
def q11b : List (Nat × Nat × List Nat × Nat × Nat) := [q12z,qwl,q1e3]
def qrz : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[19,2,14,20,3,15,27,16,22,19,19,19,1,13,25,26,21,4,28,31,32,33,34,1],rfl⟩
def qhc := (0x0,0)
def q7x := q2i q5p []
def qlw := q4s 0x0 0x0 2 1 1 1 1 1
def q127 : Nat → Nat × Nat := fun _ => (0,0)
def q11m := qbw q13j 0 (qew q5p 0x0 0x0 0) 8 q127
def qj2 := qur q13j q5p 8 1 q127
def qqh := qdo q13j qt2 qrz (q2p qt2 q11b) 0 qj2 #[] qlw qhc q11m
def qin (t : Nat) : Bool := let s := qm1 q5p 8 1 t; !q3o q7x s.2.2.1 || q15u q13j qt2 qrz (q2p qt2 q11b) s || q1hw 0 qj2 #[] qlw 0 t s
set_option maxHeartbeats 0 in
theorem q5h : qqy 0 256 qin = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1u : qqy 256 256 qin = true := by decide +kernel
theorem q1x : qqy 0 512 qin = true := (@q2d 0 256 256 qin q5h q1u)
theorem qmv : qaf q13j qt2 qrz (q2p qt2 q11b) q7x (q1hw 0 qj2 #[] qlw 0) q5p 8 1 = true := q1x
theorem qjf : qqy 0 0 qqh = true := rfl
theorem qo4 : q1i0 q11b := qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qva) ql1) qq7
set_option maxHeartbeats 0 in
theorem qn8 : q1hu 1 q13j q5p qt2 9 := q1he (qhm (m:=q13j) (g:=qt2) (w:=36)) qww qo4 qmv qjf
def q14n := 0x9e79e7027
abbrev qxx := q1i8 &&& q14n
abbrev q5t := q3l q14n q1ia [0,2,3,4,6,7,8,11,5]
def quf := (1,q14n,q5t,9,qxx)
def q152 : List (Nat × Nat × List Nat × Nat × Nat) := [q14f,q11w]
def qr7 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,18,24,19,2,14,20,17,0,0,0,0,12,1,13,25,26,5,23,29,30,31,32,35],rfl⟩
def qh8 := (0x0,0)
def q6v := q2i q5t []
def qnh := q4s 0x0 0x0 2 1 1 1 1 1
def q116 : Nat → Nat × Nat := fun _ => (0,0)
def qw0 := qbw q14n 0 (qew q5t 0x0 0x0 0) 8 q116
def qgo := qur q14n q5t 8 1 q116
def qnv := qdo q14n qxx qr7 (q2p qxx q152) 0 qgo #[] qnh qh8 qw0
def qi5 (t : Nat) : Bool := let s := qm1 q5t 8 1 t; !q3o q6v s.2.2.1 || q15u q14n qxx qr7 (q2p qxx q152) s || q1hw 0 qgo #[] qnh 0 t s
set_option maxHeartbeats 0 in
theorem q59 : qqy 0 256 qi5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q22 : qqy 256 256 qi5 = true := by decide +kernel
theorem q1t : qqy 0 512 qi5 = true := (@q2d 0 256 256 qi5 q59 q22)
theorem qpq : qaf q14n qxx qr7 (q2p qxx q152) q6v (q1hw 0 qgo #[] qnh 0) q5t 8 1 = true := q1t
theorem qix : qqy 0 0 qnv = true := rfl
theorem ql9 : q1i0 q152 := qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qm3) qn2
set_option maxHeartbeats 0 in
theorem qop : q1hu 1 q14n q5t qxx 9 := q1he (qhm (m:=q14n) (g:=qxx) (w:=36)) q153 ql9 qpq qix
def qud := 0xbaebae02e
abbrev qw8 := q1i8 &&& qud
abbrev q5g := q3l qud q1ia [0,2,3,4,7,8,9,11,5]
def qwo := (1,qud,q5g,9,qw8)
def q13l (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x7e27a08e165c61a75b35648e44f4d03145d52ca2481c6044002143 6 i.val)
theorem qlg : q1hu 1 qud q5g qw8 9 := q1i6 q13l qop
def q10s := 0x3fffffc0
abbrev qsd := q1i8 &&& q10s
abbrev q4f := q3l q10s q1ia [1,2,3,6,7,8,9,10,11,4]
def qsu := (1,q10s,q4f,11,qsd)
def qyu : List (Nat × Nat × List Nat × Nat × Nat) := [q1g4,q1br,q1e3,q1ey,q11s,q13x,qxm,qx9,q17f,qw6,qsl,qvc]
def qpr : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[18,19,8,14,20,9,15,16,22,17,24,27,6,12,7,13,21,10,11,23,25,26,28,29],rfl⟩
def qgd := (0x3a1b0e06c341b0c86c2a1b0686c3a180e06034180c8602e18060601618038600c180b8582a160505834140c8502e140a8501a140605034130c84c2e130684c0e130304c2a12060480e12030483a110d0442e11058441a100604014100a83c3a0e0d0382e0e0a8381a0e060382a090682418090582414090e82034080c8202e08068201808050200c08,61)
def q7q := q2i q4f []
def qoz := q4s 0xd14ce3ca4c91c63c51c14c01be2b95b81000000b71b25b11b01000ae2000ac2a75a61a42a22a110009f20000009d20009c19759610009510009230000000008f383c8128017d37c17a27910007817620007517147010006f10000006d26940006816350006120006010005f15b40005a10005915635335124e34a44734524143f23e13b33923813623062e22d12b22832352122011e21b31921811621510001411310001210e40b3092000054005 0xde6406d31a318d3140068d6628621a02580a1a8c50d034c5c19a2d01313c050df2584e01425007184680db258671a6300d0164098be334661a02c0101ad8b0d4958651a62f0d015c098cc31c663263425619c650ca31c4d01424807184650be31c617a62b01017d298aa0406392c31316180650bc31c54026298101712b0a404c5818e2980a158068b064c5501a2b007154020a664c5a4ac2c8ca15c638a80405201a278cd13de98a12584e19a2681312d8b09433449026395591c5ec8e0c646e3203618d1a4c50c83585d1a62d8d01440b09803448014220cd0e80806602843315208ca8f40548031c437a61f8c710063880c40417a61f8c70f5e9888f4c423151f0ca8f00546e9363649a1bbd30d928074f4c396269c3104d526c6664c4692c22a560ec668680403201a170070b00205c0282c014182560bc6685a0282b00e1381009c050532582819a1301308cc5034340110260c8cd04008046634181a007813090c6a44629171a00701307d8803a31c0d0260e0c70300803ec4c1b18e05813058068389340a0200480d07128010040150140c8c701c0800c0341919402810075882369361a1948c0c7410080280360c4a00a804024c6814c401531406bd305926828010207a68f31085c6380604c13021080c701c0680c028101940280d0446521e31d0401a0624d028020120100c4a004004024c5012634060080300702926a1062a0700e828044358821693604008070c700c08042628121a6010160040688e37f311bf150df4946f60017f 12 4 13 7 1 4
def q15s := qjo 7 20 0xab2487b2486324892c6f3204892c6d31a4862c6a4ac6a314484ac65194653266618e651ac4892c5e62c5e7a6611945e4a65f18e5e1a6484ac5c1a0484ac52194523265818e5200e5500855020523265301a5202c4892c4d7a64f19a4d0264d01a4862c4919a4902649014481bf8092c324ac327a63c7a6433153c7a63f6204018e3f1953c7a63d0153c19a327a635626b5620b57a6364a03649b35020323263301a321bf004ac2b19a2b0142e0142b0142c00e2b1be8092c2619a2601427026261bd8031aa231a23314a2314017a6936261f62113620984a01c49b18194981941918e9818e1349a143141500814021131a6011948f1941018e8f18e03620844a00c49b0449a8531a093150500e8500e0600885008040200302c0101a010bf80
def q13n := qbw q10s 61 (qew q4f 0x3fff8000000000000000000078000000001c00003800007e00000000207c000000fc0000fc1fe000001f8000000003fe0003c0000000000ffffe000000000000000fffc000000000000001fff 0x3cf00c300c0c01c10452104058502904100400000800810400420100224000820082004040080288824b104048280012010541012028410c6110426404010400c440c0d818001c80198900303 61) 10 q15s
def qgc := qur q10s q4f 10 1 q15s
def qs7 := qdo q10s qsd qpr (q2p qsd qyu) 115 qgc #[] qoz qgd q13n
def qj1 (t : Nat) : Bool := let s := qm1 q4f 10 1 t; !q3o q7q s.2.2.1 || q15u q10s qsd qpr (q2p qsd qyu) s || q1hw 115 qgc #[] qoz 0 t s
set_option maxHeartbeats 0 in
theorem q48 : qqy 0 256 qj1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1m : qqy 256 256 qj1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1z : qqy 512 256 qj1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1g : qqy 768 256 qj1 = true := by decide +kernel
theorem q2c : qqy 0 1024 qj1 = true := (@q2d 0 512 512 qj1 (@q2d 0 256 256 qj1 q48 q1m) (@q2d 512 256 256 qj1 q1z q1g))
theorem qmt : qaf q10s qsd qpr (q2p qsd qyu) q7q (q1hw 115 qgc #[] qoz 0) q4f 10 1 = true := q2c
set_option maxHeartbeats 0 in
theorem qh2 : qqy 0 16 qs7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qe6 : qqy 16 16 qs7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qga : qqy 32 16 qs7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfs : qqy 48 16 qs7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfm : qqy 64 16 qs7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qed : qqy 80 16 qs7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfh : qqy 96 16 qs7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qba : qqy 112 3 qs7 = true := by decide +kernel
theorem qcg : qqy 0 115 qs7 = true := (@q2d 0 64 51 qs7 (@q2d 0 32 32 qs7 (@q2d 0 16 16 qs7 qh2 qe6) (@q2d 32 16 16 qs7 qga qfs)) (@q2d 64 32 19 qs7 (@q2d 64 16 16 qs7 qfm qed) (@q2d 96 16 3 qs7 qfh qba)))
theorem qju : qqy 0 115 qs7 = true := qcg
theorem qqt : q1i0 qyu := qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qoa) qlm) qrx) q11e) qo3) qmn) qrs) qms) q11t) qva) q13u) q118
set_option maxHeartbeats 0 in
theorem qri : q1hu 1 q10s q4f qsd 11 := q1he (qhm (m:=q10s) (g:=qsd) (w:=36)) qu2 qqt qmt qju
def qu1 := 0xbefbef02f
abbrev q141 := q1i8 &&& qu1
abbrev q4k := q3l qu1 q1ia [0,2,3,4,6,7,8,9,11,5]
def q12a := (1,qu1,q4k,11,q141)
def qxa : List (Nat × Nat × List Nat × Nat × Nat) := [q1f8,q117,qtj,qx9,qt1,qwo,qze,q129,quf,q17j,q1aw,q13r]
def qp5 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,18,24,19,2,14,20,3,15,27,17,0,12,1,13,25,26,21,5,23,29,30,31,32],rfl⟩
def qhq := (0x1086c3a1b0d06c321b0b86c2a1b0686c3c180e86034180c8601a180606040140e85034140b8502a140f84c3a130c84c2e130a84c1a130284c02130f0482e120a84818121184432110684418110284402111083c2a0f0683c180f10038340e0c8381a0e0603842030b80c1a030280c0203100083a020d0083202068080a02008083e000f0001a00060000a00,62)
def q6l := q2i q4k []
def qnp := q4s 0x9829620009420009310000009218d50000008b28290008027f10007e17c27b17747257116f26966816626065c45b15830005625064e24d14854714520004324213c63a23820000003530000003230000003022b52832440002311f40000001d21c10001b11920001810000001620f7069006 0xc564c45328c664cc005848358c434c43340433344665845640443584234cbf058406583f34cc99644a94c49940c7664c16584734041334be0643e040bc9583c94039040393403a64e3804e376583364c3034d2431d120123264c2f34d2d3412331d11012100122c3350f01233640326342b3412731d1e0340e0120d0102a3400c0103094c2f9402934c263281d0400b0102c64c2a34c2231c0a010090102c6341c034080102a6341b0342d9402b658293582131c1a0400701019034060101803427658263582031c17040050100401022340030102263416034150342494c239402134c2032814040020101c035190111b0401801c1c34c1b04c160101934c1804c15010160401501c1e34c1d04d1a0411701d140111064c0d04c0401c0f64c0c04c0a0400301c09034106400f634080400601c0d6400c63409340093280a6340834c0634c04640036341294c119400e6580b0580704c050280201c3594c34940316582e3592834d253291f31d13040010123d1ffb61ef801df3b1bf3617f000ff 12 4 12 7 1 4
def qx6 := qjo 7 19 0x1298fa501f1ac483407ccb10990211ac423348669908cd1f32c3f34c7e080f87fc04a03c1bf00c9ce0d01c827386586e2fe025300ca00164064c68c99600ca62f9405e6b2065014b1a2c65852c68a8d6149a6816584c6b098ca40ca62094040c6888d3101942031d0269850134a1a61b04c3608250d30c0261801d2808054070a80894040032980a50013200f6341ecb009900631a0c05804c6820ca049a60804c04698180a01320036340603808048087f80
def qun := qbw qu1 62 (qew q4k 0xfc000000fe0000000f07c000001f000003e0fe000003fc00000000007e000f0000001ffff8000000000000001ffff0000000000000003fff8000000000000001ffff 0x8104202208842061220a5248800a441840042080c040000811400000300a0012302941923146d004200091042000a70e3180100601c0030031860100800002180104c319021800000300c003061 62) 10 qx6
def qhy := qur qu1 q4k 10 1 qx6
def qdl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x7e27a08e165c61a75b35630e44f4d04945d52ca2481c6044002143 6 i.val)
def q1s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1gv 0x7e27a08e165c61a75b35630e44f4d04945d52ca2481c6044002143 6 i.val)
def qb0 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0x514410fd4, 0), (0x20000, 2), (0x41008001, 3), (0x82000002, 4), (0x4000, 6), (0x1000, 9), (0x2000, 10)], [(0x80000, 2), (0x208040008, 3), (0x820000020, 4), (0x100000, 6), (0x200000, 9), (0x800000, 10)])],qdl,q1s)]
def qs6 := q14a qb0
set_option maxHeartbeats 0 in
theorem qkw : qkc qu1 q141 36 qs6 := q2s (by decide +kernel)
def qom := qdo qu1 q141 qp5 (q2p q141 qxa) 75 qhy qs6 qnp qhq qun
def qgk (t : Nat) : Bool := let s := qm1 q4k 10 1 t; !q3o q6l s.2.2.1 || q15u qu1 q141 qp5 (q2p q141 qxa) s || q1hw 75 qhy qs6 qnp 0 t s
set_option maxHeartbeats 0 in
theorem q3m : qqy 0 256 qgk = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q17 : qqy 256 256 qgk = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1r : qqy 512 256 qgk = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1f : qqy 768 256 qgk = true := by decide +kernel
theorem q27 : qqy 0 1024 qgk = true := (@q2d 0 512 512 qgk (@q2d 0 256 256 qgk q3m q17) (@q2d 512 256 256 qgk q1r q1f))
theorem qkm : qaf qu1 q141 qp5 (q2p q141 qxa) q6l (q1hw 75 qhy qs6 qnp 0) q4k 10 1 = true := q27
set_option maxHeartbeats 0 in
theorem qgi : qqy 0 16 qom = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfv : qqy 16 16 qom = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qe8 : qqy 32 16 qom = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qf1 : qqy 48 16 qom = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qf3 : qqy 64 11 qom = true := by decide +kernel
theorem qcv : qqy 0 75 qom = true := (@q2d 0 32 43 qom (@q2d 0 16 16 qom qgi qfv) (@q2d 32 16 27 qom qe8 (@q2d 48 16 11 qom qf1 qf3)))
theorem qir : qqy 0 75 qom = true := qcv
theorem ql6 : q1i0 qxa := qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qoe) qwh) qti) qop) qm2) qp0) qlg) qrp) qo3) qq2) qo7) qvj
set_option maxHeartbeats 0 in
theorem qnr : q1hu 1 qu1 q4k q141 11 := q1he qkw que ql6 qkm qir
def qya := 0x3fffffff
abbrev qv6 := q1i8 &&& qya
abbrev q3q := q3l qya q1ia [0,1,2,3,6,7,8,9,10,11,4]
def qy5 := (1,qya,q3q,12,qv6)
def qwf : List (Nat × Nat × List Nat × Nat × Nat) := [q1a0,qwl,q154,q15b,q129,q151,qyh,qwq,q109,q13r,q17f,q1f9,q1fy,q1bh,q12y,qsu]
def qqn : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,18,19,2,8,14,20,3,9,15,16,22,6,12,1,7,13,21,4,10,5,11,23,25],rfl⟩
def qja := (0x3a1b0e06c341b0c86c2a1b0686c3a180e06034180c8602e18060600c180b8582a160505834140b8502a140605034130c84c2e130684c0e130304c02130a8481812030483a110d0442e11068441611028441a10060402a0f0d0382a0e06838180e0a8241a09058241409030242e08068201408038200c080a80c3402020081800030000800,59)
def q75 := q2i q3q []
def qnk := q4s 0xd53d23cd5cc1ca2c82000c71c43c22bf3be1000bd1bb2b56b32b12b01ac4aa2a73a169f29c39939819629158f28b48a18738618428047e27c27b17837717256996816710006430006316120006015d35855354c74b14924724614510004234113f23a53913723613420000003040002f10002e12c22b12a12820002712610002331c71840001711341211020000f10000e10b3092018001 0x61320260d3020068a66282b19a1481318126cbc6365a19b2c00d81c050ba6286092c2e18a174c500c01c5d7a62f496170c500a01c570140200716a4b0ac0280300e2b80a15de98b12585601430c9617d26cb66365919b2a80d808050a262928020210d009c0984c040514ac2798a0fc6804a04c3b19a1201013cc68743402302629a56148cb2a06354e3149c8d008809892c4238021230c70840986e04048620228c70800986c0344418e0f8101264b090c4c4318e0f0130d40683a0403401a2224d10466a7c31d1b0200d00d11128032040330140c0100f46382e040416261e0c7058098640343b18e0a8100f4668260401101a1ea50040080600280f01a1f3104f066c763280e0201780d91989a8ac414349b210d350066e7e3293a18e868100b806c6c934340081b3d307d280660101a31a0ba500c00202263413620188cc0c005036c40344a61998a0c80525e0113892c103d30dd8b06a9342e0082649612deb294f4d476211c8c70300985a0420b02015a560280985031c0b014130c74600684c64c2418e0a80d03c050483280e01a1419309c69a4a3292318e8680d0740203e9341b0080d00407d280320101a3140e00c45c052260111a31a0880405d280200100f008090ca05066022028120120898d04d26a2002a0f00e0ea5046d26a3262a180208b00ac5403a1c011216269031047926c1a0100b32614a56088638180400a01a038cd0186540802a067a6023d301de980a32a0301504496008668c7564626322a190134c505834c2a1a004816004068006fe 12 4 13 7 1 4
def q11h := qjo 7 20 0xab2016320192c5592c6049b5592c5c7a65d3145c31b5592c5a19b5592c567a6570145601b55320014ac4e32cce4ac5131ace31a4f314ce3140192c2d7acad7a6ad92c48626486212d626ba620ba4a04449b3a1a6ba6264119bba194ba620bb4a03d19b3b1943b18eba18e2d92c2e62c2e7a63649a2e4a62f3142f014af1983001430008af0082e0212d1a6014ac2b1a0014ac0a326231a6a332626194a31942418ea318e0a6268d6208d4a01f49b0d4a08e0189c49a8e31a1a3150e0208e4a0170158e00e8e1981449a8f0121231a110150f00e0f0088e0080d0200a3260b01a0a02c0192c027a6037a606195037a6040150319a0201a0137f00
def qsx := qbw qya 59 (qew q3q 0x1fff0000000000000000000fc00000000380000600000fc000000021f0400001e00003c1f6000003f8000000001fc000e00000070007fffc000000000000007ffc000000000000007fe000000000000003f 0x1e781180602000420891080ac0120020808000000110908022010029004041011002020004051001681212140000c082602108460826621082908400820221098d081000240310801ce1000000100800009 59) 11 q11h
def qhz := qur qya q3q 11 1 q11h
def qnb := qdo qya qv6 qqn (q2p qv6 qwf) 100 qhz #[] qnk qja qsx
def qi6 (t : Nat) : Bool := let s := qm1 q3q 11 1 t; !q3o q75 s.2.2.1 || q15u qya qv6 qqn (q2p qv6 qwf) s || q1hw 100 qhz #[] qnk 0 t s
set_option maxHeartbeats 0 in
theorem q4u : qqy 0 256 qi6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1y : qqy 256 256 qi6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1j : qqy 512 256 qi6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q23 : qqy 768 256 qi6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qg : qqy 1024 256 qi6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qj : qqy 1280 256 qi6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qw : qqy 1536 256 qi6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qu : qqy 1792 256 qi6 = true := by decide +kernel
theorem q1e : qqy 0 2048 qi6 = true := (@q2d 0 1024 1024 qi6 (@q2d 0 512 512 qi6 (@q2d 0 256 256 qi6 q4u q1y) (@q2d 512 256 256 qi6 q1j q23)) (@q2d 1024 512 512 qi6 (@q2d 1024 256 256 qi6 qg qj) (@q2d 1536 256 256 qi6 qw qu)))
theorem qm6 : qaf qya qv6 qqn (q2p qv6 qwf) q75 (q1hw 100 qhz #[] qnk 0) q3q 11 1 = true := q1e
set_option maxHeartbeats 0 in
theorem qk9 : qqy 0 16 qnb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qe9 : qqy 16 16 qnb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfq : qqy 32 16 qnb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfw : qqy 48 16 qnb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfb : qqy 64 16 qnb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qec : qqy 80 16 qnb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qf8 : qqy 96 4 qnb = true := by decide +kernel
theorem qaw : qqy 0 100 qnb = true := (@q2d 0 48 52 qnb (@q2d 0 16 32 qnb qk9 (@q2d 16 16 16 qnb qe9 qfq)) (@q2d 48 32 20 qnb (@q2d 48 16 16 qnb qfw qfb) (@q2d 80 16 4 qnb qec qf8)))
theorem qhw : qqy 0 100 qnb = true := qaw
theorem qlh : q1i0 qwf := qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qri) qs1) qxs) qub) qw5) q11e) qoe) qkt) qnl) qoh) qo5) qm2) qro) qlv) ql1) qxf
set_option maxHeartbeats 0 in
theorem qrq : q1hu 1 qya q3q qv6 12 := q1he (qhm (m:=qya) (g:=qv6) (w:=36)) qxn qlh qm6 qhw
def qv0 := 0xfffffffff
abbrev qvo := q1i8 &&& qv0
abbrev q4b := q3l qv0 q1ia [0,1,2,3,4,6,7,8,9,10,11,5]
def qw3 : List (Nat × Nat × List Nat × Nat × Nat) := [qst,q11p,q15l,qzd,q11q,qsu,q12a,qy5]
def qkv : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,18,24,19,2,8,14,20,3,9,15,27,6,12,1,7,13,25,26,21,4,10,28,5],rfl⟩
def qgr := (0x1086c3a1b0e06c341b0c86c2a1b0f0603a180e06034180c8601818058600e18030602e160a85814160205840140b8503e130b84c1a130f0482a12118441611028441a1006040420f100381a0e108241409100203a080c82014081080c0803100083a020d0083202020083c00058000e00030000800,52)
def q8i := q2i q4b []
def qlp := q4s 0x152a0c8801020038800d1000016400002483001 0x28d006080833461b2181919280204054b2141911298694028200e59040c8fc70762c3713166e0934c39a0101c0209805ff 9 4 12 4 1 4
def qzk := qjo 5 17 0xc700e2c071303280c3700cb228d30329883400ca014100a0e019641032081302bfe0
def qzi := qbw qv0 52 (qew q4b 0x38000000001e00600000fc00000130c0000001800cf3e0000007000000003fe00c00001ffffe0000000000001ffc0000000000003fc0000000000003f0000000000000fff 0x820014a1a8a1041090a38041082080600011421840080412080010401000882800824050442044021200820001279e00000061c004018a40000000010010640000000e40101100e0000200800421 52) 12 qzk
def qhu := qur qv0 q4b 12 1 qzk
def qm0 := qdo qv0 qvo qkv (q2p qvo qw3) 16 qhu #[] qlp qgr qzi
def qha (t : Nat) : Bool := let s := qm1 q4b 12 1 t; !q3o q8i s.2.2.1 || q15u qv0 qvo qkv (q2p qvo qw3) s || q1hw 16 qhu #[] qlp 0 t s
set_option maxHeartbeats 0 in
theorem q3r : qqy 0 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1a : qqy 256 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q24 : qqy 512 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2a : qqy 768 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qs : qqy 1024 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q11 : qqy 1280 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qp : qqy 1536 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qx : qqy 1792 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qf : qqy 2048 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q13 : qqy 2304 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qr : qqy 2560 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q16 : qqy 2816 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qz : qqy 3072 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q12 : qqy 3328 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qq : qqy 3584 256 qha = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qo : qqy 3840 256 qha = true := by decide +kernel
theorem q1b : qqy 0 4096 qha = true := (@q2d 0 2048 2048 qha (@q2d 0 1024 1024 qha (@q2d 0 512 512 qha (@q2d 0 256 256 qha q3r q1a) (@q2d 512 256 256 qha q24 q2a)) (@q2d 1024 512 512 qha (@q2d 1024 256 256 qha qs q11) (@q2d 1536 256 256 qha qp qx))) (@q2d 2048 1024 1024 qha (@q2d 2048 512 512 qha (@q2d 2048 256 256 qha qf q13) (@q2d 2560 256 256 qha qr q16)) (@q2d 3072 512 512 qha (@q2d 3072 256 256 qha qz q12) (@q2d 3584 256 256 qha qq qo))))
theorem qmd : qaf qv0 qvo qkv (q2p qvo qw3) q8i (q1hw 16 qhu #[] qlp 0) q4b 12 1 = true := q1b
set_option maxHeartbeats 0 in
theorem qhv : qqy 0 16 qm0 = true := by decide +kernel
theorem qge : qqy 0 16 qm0 = true := qhv
theorem qlr : q1i0 qw3 := qbv (qbv (qbv (qbv (qbv (qbv (qbv (qbv (show q1i0 [] from fun _ h => False.elim (List.not_mem_nil h)) qrq) qnr) qri) qn6) qn8) qqk) qp8) qpl
set_option maxHeartbeats 0 in
theorem qls : q1hu 1 qv0 q4b qvo 13 := q1he (qhm (m:=qv0) (g:=qvo) (w:=36)) qwi qlr qmd qge
def q3u : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [5, 19]⟩, ⟨.or, [18, 20]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [21]⟩, ⟨.and, [22, 23]⟩], 24⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qjc : PEqualNP.MetaComplexity.FanInTwo q3u := by
  intro g hg
  simp only [q3u, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1k : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 q3u := by
  have h : ∀ j : Fin q3u.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt q3u j.val).inputs, i < 12 + j.val := by
    decide
  intro j hj
  exact h ⟨j, hj⟩
end PEqualNP.Outside.V_meta_124602__k13_aux
open PEqualNP.Outside.V_meta_124602__k13_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124602__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 157270797 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 157270797 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  constructor
  · refine ⟨q3u, qjc, q1k, by decide, by decide, ?_⟩
    decide +kernel
  · intro C hfan _ hnot hrep
    by_contra hlt
    have hle : C.size ≤ 12 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
    let raw : List (BitVec (6 * 6)) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
    let target : BitVec (6 * 6) := 0x95fc30d
    let stock : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820, 0xfc0000000]
    have checked : q1hu 1 (qyb (6 * 6)) stock target.toNat 13 :=
      qev (by decide +kernel) (by decide +kernel) (by decide +kernel) qls
    have root := qe (raw := raw.map BitVec.toNat) (by decide +kernel) checked
    exact q6t raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
      ⟨C, hfan, hnot, hle, hrep⟩
