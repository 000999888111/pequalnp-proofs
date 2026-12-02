import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124924__k14_aux
def q1u3 (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def qqk (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := q1u3 packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)
def qs6 (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem qg7 {start count i : Nat} {check : Nat → Bool}
    (h : qs6 start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && qs6 (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem q4n {start left right : Nat} {check : Nat → Bool}
    (a : qs6 start left check = true)
    (b : qs6 (start + left) right check = true) :
    qs6 start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && qs6 (start + 1) (left + right) check) = true
    change (check start && qs6 (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
def qx3 (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def qsk (base : List Nat) (fuel remNot token : Nat) :
    (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, remNot, qx3 base token, [])
def qna (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def qn2 (mask token : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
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
      some (fuel - 1, nextRem, qna w rest, (w, x, y) :: history)
def qty (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep
def qzl (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed
def ql6 (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (qzl mask stock seen word)) words) []
def qcv (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then qzl mask stock (qzl mask stock seen a) b else seen))
    history start
def qeb (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  qcv mask stock history (ql6 mask stock words)
def q12l (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def qwg (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if q12l mask word then count + 1 else count) words
def qq0 (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w
def q92 (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  qq0 mask bank a && qq0 mask bank b && (w == a &&& b || w == a ||| b)
def qc6 (mask : Nat) (bank : List Nat) (w a : Nat) : Bool :=
  qq0 mask bank a && (w == mask ^^^ a)
def q8c (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : (List Nat × Nat) :=
  List.rec (motive := fun _ => List Nat → (List Nat × Nat)) (fun _ => ([], 0))
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !qq0 mask bank v then
        if q92 mask bank v (a &&& mask) (b &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2)
        else if qc6 mask bank v (a &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2 + 1)
        else next bank
      else next bank) recipes bank
def qg6 (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - qwg mask ws
     if remaining < lower then
       let start := ql6 mask stock ws
       if start.length + remaining < lower then
         let needed := qcv mask stock history start
         if needed.length + remaining < lower then
           let r := q8c mask needed history.reverse stock
           (r.2 + remNot ≤ boundNb) && (r.1.length + remaining < lower) &&
             ws.all (fun w => qq0 mask (r.1 ++ stock) (w &&& mask))
         else false
       else false
     else false)
def qei (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => qg6 target state bound || later) bounds
def qbd (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def qfq (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a b, qbd mask bank a ∧ qbd mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)
def qlw (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a, qbd mask bank a ∧ out = mask ^^^ a
def q16g (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  qlw mask bank out ∨ qfq mask bank out
def qkk (mask : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | _, [] => True
  | 0, w :: ws => qfq mask roots w ∧ qkk mask (w :: roots) 0 ws
  | nb + 1, w :: ws =>
      (qfq mask roots w ∧ qkk mask (w :: roots) (nb + 1) ws) ∨
      (qlw mask roots w ∧ qkk mask (w :: roots) nb ws)
def q1u6 (nb mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, qkk mask roots nb values →
    qbd mask (values ++ roots) target → minimum ≤ values.length
def q1tq (bounds : List (Nat × Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, q1u6 bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1
theorem qel (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem q4z {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, qbd mask big x)
    (av : qbd mask small w) : qbd mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
theorem q4l {mask : Nat} {roots values : List Nat} {nb1 nb2 : Nat}
    (hle : nb1 ≤ nb2) (h : qkk mask roots nb1 values) :
    qkk mask roots nb2 values := by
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
theorem q4w {nb mask : Nat} {roots : List Nat} {target m1 m2 : Nat}
    (hle : m1 ≤ m2) (h : q1u6 nb mask roots target m2) :
    q1u6 nb mask roots target m1 :=
  fun values build hit => Nat.le_trans hle (h values build hit)
theorem qh4 {bound : (Nat × Nat × List Nat × Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    (old : q1tq bounds)
    (new : q1u6 bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1) :
    q1tq (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def q12o (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j
theorem qoz {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, qbd n bank (f v))
    {values : List Nat} (h : qkk m roots nb values) :
    qkk n bank nb (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, qbd n bank (f v))
      (h : qbd m roots v) : qbd n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  have stepSup {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qbd n bank (f u)) :
      ∀ w ∈ v :: roots, qbd n (f v :: bank) (f w) := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact q4z (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (src _ hw)
  have mapMono {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qbd n bank (f u))
      (gm : qfq m roots v) : qfq n bank (f v) := by
    rcases gm with ⟨a, b, ha, hb, eq | eq⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inl (eq ▸ meet a b)⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inr (eq ▸ join a b)⟩
  have mapNot {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qbd n bank (f u))
      (gn : qlw m roots v) : qlw n bank (f v) := by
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
theorem qvu {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, qbd n bank (f v))
    (bound : q1u6 nb n bank (f goal) minimum) :
    q1u6 nb m roots goal minimum := by
  intro values build hit
  suffices qbd n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (qoz f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact q4z (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)
theorem qdf {mask nb : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, qbd mask big w) (build : qkk mask small nb values) :
    qkk mask big nb values := by
  simpa using qoz id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply build
theorem qi2 {nb mask goal minimum : Nat} {old new : List Nat}
    (lower : q1u6 nb mask old goal minimum) (supply : ∀ w ∈ new, qbd mask old w) :
    q1u6 nb mask new goal minimum := by
  apply qvu id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower
def qn7 (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask
def q1jz (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b
theorem qh1 (d : Bool) (a b : Nat) : q1jz d a b = q1jz d b a := by
  cases d <;> simp [q1jz, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Nat}
def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ qn7 mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ qn7 mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ qn7 mask a ∧ qn7 mask b ∧ a ≠ b ∧
      q1jz d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (q1jz d a b) U))
theorem LiveWord.stop {target : Nat} (hp : qn7 mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qn7 mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : qn7 mask a) (hb : qn7 mask b) (hab : a ≠ b)
    (hfresh : q1jz d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q1jz d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : qn7 mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qn7 mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : qn7 mask a) (hb : qn7 mask b) (hab : a ≠ b)
      (hfresh : q1jz d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q1jz d a b) U)),
      motive k t (insert (q1jz d a b) U) tail →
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
theorem q7p {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, qn7 mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem qhu {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : q1jz d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def q1qa (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬qn7 mask w
def qh5 (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  ∃ a ∈ ws, qn7 mask a ∧ w = mask ^^^ a
def qbz (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ qn7 mask a ∧ qn7 mask b ∧
    a ≠ b ∧ out = q1jz d a b
theorem qh7 {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q1qa mask w z ∨ qbz mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ LiveWord mask target k' t S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := q7p h z hm
      rcases hz with hr | ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (q1jz d a b)
        have ht : LiveWord mask target k t (insert (q1jz d a b) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : q1jz d a b ∉ insert a (insert b U) := by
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
theorem qj1 {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q1qa mask w z ∨ qh5 mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ t' ≤ t + 1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := q7p h z hm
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
def q1to (mask word : Nat) : Prop := word &&& mask = word
theorem q44 {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, q1to mask w) (aw : qbd mask bank word) :
    q1to mask word := by
  rcases aw with rfl | rfl | hw
  · simp [q1to]
  · simp [q1to]
  · exact all _ hw
theorem qm9 {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q1to mask w) (g : q16g mask bank out) :
    q1to mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have ma := q44 all ha
    unfold q1to at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := q44 all ha
    have mb := q44 all hb
    simp only [q1to] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := q44 all ha
    have mb := q44 all hb
    unfold q1to at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
theorem q5p {bank : List Nat}
    (all : ∀ w ∈ bank, q1to mask w) (d : Bool) {a b : Nat}
    (ha : qbd mask bank a) (hb : qbd mask bank b) :
    q1qa mask bank (q1jz d a b) ∨ qbz mask bank (q1jz d a b) := by
  have c0 : q1qa mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q1qa mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : qbd mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ qn7 mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := q44 all ha
  have mb : b &&& mask = b := q44 all hb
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
  · rw [qh1]
    cases d
    · exact Or.inl (by simpa [q1jz] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q1jz, hz] using c0)
      · exact Or.inl (by simpa [q1jz, hm] using cm)
      · exact Or.inl (by simpa [q1jz, q1qa] using (Or.inl hv : q1qa mask bank b))
  · rw [hma, qh1]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q1jz, hz] using c0)
      · exact Or.inl (by simpa [q1jz, hm] using cm)
      · exact Or.inl (by simpa [q1jz, mb, q1qa] using (Or.inl hv : q1qa mask bank b))
    · exact Or.inl (by simpa [q1jz, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [q1jz] using c0)
    · exact Or.inl (by simpa [q1jz, q1qa] using (Or.inl ha' : q1qa mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [q1jz, ma, q1qa] using (Or.inl ha' : q1qa mask bank a))
    · exact Or.inl (by simpa [q1jz, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [q1jz, q1qa] using (Or.inl ha' : q1qa mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem q1t {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q1to mask w) (gate : qfq mask bank out) :
    q1qa mask bank out ∨ qbz mask bank out := by
  rcases gate with ⟨a, b, ha, hb, h | h⟩
  · subst out; exact q5p all false ha hb
  · subst out; exact q5p all true ha hb
theorem q4j {bank : List Nat} {out : Nat}
    (gate : qlw mask bank out) :
    q1qa mask bank out ∨ qh5 mask bank out := by
  have c0 : q1qa mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q1qa mask bank mask := Or.inr fun h => h.2 rfl
  rcases gate with ⟨a, ha, rfl⟩
  by_cases zh : a = 0
  · subst zh; exact Or.inl (by simpa using cm)
  by_cases mh : a = mask
  · subst mh; exact Or.inl (by simpa using c0)
  exact Or.inr ⟨a, (ha.resolve_left zh).resolve_left mh, ⟨zh, mh⟩, rfl⟩
theorem q28 {roots values : List Nat} {nb : Nat}
    (all : ∀ w ∈ roots, q1to mask w) (builds : qkk mask roots nb values)
    (hit : qbd mask (values ++ roots) target) (p : qn7 mask target) :
    ∃ k t S, k ≤ values.length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots nb with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have ht : qbd mask (ws ++ w :: roots) target :=
      Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    have stepMono {nb' : Nat} (gm : qfq mask roots w)
        (tl : qkk mask (w :: roots) nb' ws) (hle : nb' ≤ nb) :
        ∃ k t S, k ≤ (w :: ws).length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ u ∈ S, u ∈ roots := by
      have next : ∀ v ∈ w :: roots, q1to mask v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact qm9 all (Or.inr gm)
        · exact all _ hv
      obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
      have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
      obtain ⟨k', S', hk', hl, hsub⟩ := qh7 live (q1t all gm) available
      exact ⟨k', t, S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
    cases nb with
    | zero =>
      exact stepMono builds.1 builds.2 (Nat.le_refl 0)
    | succ nb =>
      rcases builds with ⟨gm, tl⟩ | ⟨gn, tl⟩
      · exact stepMono gm tl (Nat.le_refl _)
      · have next : ∀ v ∈ w :: roots, q1to mask v := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact qm9 all (Or.inl gn)
          · exact all _ hv
        obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
        have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
        obtain ⟨k', t', S', hk', htn, hl, hsub⟩ := qj1 live (q4j gn) available
        exact ⟨k', t', S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
theorem qcz {x w : Nat} {ws : List Nat} :
    x ∈ qna w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [qna]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: qna w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem q50 {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (qna w ws).Nodup := by
  induction ws with
  | nil => simp [qna]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: qna w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [qcz, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem qbe (w : Nat) (ws : List Nat) :
    (qna w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [qcz]
theorem qef {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
theorem q4m {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    qty a b op keep % 4 = keep ∧
    qty a b op keep / 4 % 3 = op ∧
    qty a b op keep / (4 * 3 * 64) = a ∧
    qty a b op keep / (4 * 3) % 64 = b := by
  unfold qty
  omega
def q19y (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w
theorem qyl {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (q19y save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem qr0 (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ q19y save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem q1md {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (q19y (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [q19y, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [q19y, hw, qef nd, eq]
theorem qj4 {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (q19y (decide (b ∈ U)) b (q19y (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := q1md nd eq
  rw [x] at h
  exact q1md (qyl nd _ _) h
theorem q1jr {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem qq4 {mask fuel remNot a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hr : remNot ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : qn7 mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    qn2 mask (qty a a 2 keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot - 1, qna (mask ^^^ x) (q19y (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := q4m (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [qn2, ke, op, aa, bb, hx]
  simp [hf, hr, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, q19y]
theorem ql2 {mask fuel remNot a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : qn7 mask (q1jz d x y)) (fresh : q1jz d x y ∉ ws) :
    qn2 mask (qty a b (if d then 1 else 0) keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot, qna (q1jz d x y)
        (q19y (keep.testBit 1) y (q19y (keep.testBit 0) x ws)),
        (q1jz d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := q4m (a := a) hb64 oh hk
  simp only [qn2, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, q19y, q1jz, qn7]
def qnu (mask : Nat) (target : Nat)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.2.1.Nodup ∧ ∃ k, k ≤ state.1 ∧ LiveWord mask target k state.2.1 state.2.2.1.toFinset
def q17t (mask : Nat) (state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.2.1.length ∧
    ((a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    qn2 mask (qty a b op keep) state = some child
theorem qat {mask fuel u k : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k u (insert (mask ^^^ x) U)) :
    ∃ child, q17t mask (fuel, u + 1, ws, history) child ∧ qnu mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := q1jr xm
  have p := q7p tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by unfold keep; cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := q19y save x ws
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, u, qna (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, Nat.succ_ne_zero u, keepLt⟩, ?_⟩, ?_⟩
  · have eq := qq4 (fuel := fuel) (remNot := u + 1) (history := history) ha (by omega)
      (by omega) (Nat.succ_ne_zero u) keepLt hx p fn
    rw [keepBit] at eq
    simpa [child] using eq
  · refine ⟨q50 (qyl nd save x) (fun h => fn (qr0 save x ws _ h)),
      k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k u (qna (mask ^^^ x) rest).toFinset
    rw [qbe, q1md nd he]
    exact tail
theorem q9c {mask fuel remNot k : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : q1jz d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k remNot (insert (q1jz d x y) U)) :
    ∃ child, q17t mask (fuel, remNot, ws, history) child ∧ qnu mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := q1jr xm
  have hy : ws.getD b 0 = y := q1jr ym
  let v := q1jz d x y
  have p := q7p tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep; cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := q19y saveY y (q19y saveX x ws)
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, remNot, qna v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := ql2 (fuel := fuel) (remNot := remNot) (history := history) d hab hb (by omega)
      (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨q50 (qyl (qyl nd saveX x) saveY y)
      (fun h => fn (qr0 saveX x ws _ (qr0 saveY y _ _ h))), k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k remNot (qna v rest).toFinset
    rw [qbe, qj4 nd xy he]
    exact tail
theorem qid {mask : Nat} {target : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.2.1.length ≤ 64) (h : qnu mask target state) :
    (state.2.1 = 0 ∧ target ∈ state.2.2.1) ∨
      ∃ child, q17t mask state child ∧ qnu mask target child := by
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
    · exact qat nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← q1jr xm, same, q1jr ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact q9c nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : q1jz d y x ∉ insert y (insert x U) := by
        rw [qh1 d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k remNot (insert (q1jz d y x) U) := by
        rw [qh1 d y x]; exact tail
      exact q9c nd width cap eq' xy.symm (by omega) fresh' tail'
theorem q45 (base : List Nat) (token : Nat) : (qx3 base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then qx3 ws (token >>> 1)
      else w :: qx3 ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem qrx (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (qx3 base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [qx3]⟩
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
    · change (if code &&& 1 == 0 then qx3 ws (code >>> 1)
        else w :: qx3 ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem qor {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : q12o i j mask)
    (all : ∀ w ∈ S, q12o i j w) : q12o i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [q12o, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [q12o, q1jz, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem q8n {i : Nat} (mt : q1to mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def q1cm (rows : Nat) : Nat := 2 ^ rows - 1
theorem q1tk (v : BitVec rows) : (~~~v).toNat = q1cm rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem q5z (bank : List (BitVec rows)) (i : Nat) :
    qbd (q1cm rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def qpo (m g : Nat) : Nat → Nat → Finset Nat → Prop
  | 0, _, s => g ∈ s
  | n + 1, 0, s => qpo m g n 0 s ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qpo m g n 0 (insert (q1jz d a b) s))
  | n + 1, t + 1, s => qpo m g n (t + 1) s ∨
      (∃ a ∈ s, qpo m g n t (insert (m ^^^ a) s)) ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qpo m g n (t + 1) (insert (q1jz d a b) s))
theorem ql7 {m g : Nat} {n t : Nat} {s q : Finset Nat} (sub : s ⊆ q)
    (h : qpo m g n t s) : qpo m g n t q := by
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
theorem q9z {m g : Nat} {n t1 t2 : Nat} {s : Finset Nat} (hle : t1 ≤ t2)
    (h : qpo m g n t1 s) : qpo m g n t2 s := by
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
abbrev qnc (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m
def q1ov (m : Nat) (s : Finset Nat) := s.filter (qnc m)
def qfo (m : Nat) (s : Finset Nat) := s.image fun w => w &&& m
theorem q1uk {m a : Nat} {s : Finset Nat} (ha : a ∉ s) :
    (q1ov m (insert a s)).card = (q1ov m s).card + (if qnc m a then 1 else 0) := by
  by_cases f : qnc m a <;> simp [q1ov, Finset.filter_insert, f, ha]
theorem q1uo (m a : Nat) (s : Finset Nat) :
    (q1ov m (insert a s)).card ≤ (q1ov m s).card + (if qnc m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [q1uk old]
theorem q1un (m a : Nat) (s : Finset Nat) :
    qfo m (insert a s) = insert (a &&& m) (qfo m s) := Finset.image_insert ..
theorem q1t4 {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem qsr (m a b : Nat) (d : Bool) :
    q1jz d a b &&& m = q1jz d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [q1jz, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem q1ui {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    qnc m (mask ^^^ a) ↔ qnc m a := by
  unfold qnc
  rw [q1t4 sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
theorem q1tc {m a b : Nat} {d : Bool} (ha : qnc m a) (hb : qnc m b) :
    qnc m (q1jz d a b) := by
  unfold qnc at *
  rw [qsr]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [q1jz, ha, hb]
theorem qu5 {m a b : Nat} {d : Bool} (h : qnc m a ∨ qnc m b) :
    q1jz d a b &&& m = 0 ∨ q1jz d a b &&& m = m ∨
      q1jz d a b &&& m = a &&& m ∨ q1jz d a b &&& m = b &&& m := by
  rw [qsr]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := qel m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha | ha) | (hb | hb) <;> cases d <;>
    simp [q1jz, *, top1, top2, right1, right2]
def q5l (m : Nat) (s : Finset Nat) := insert 0 (insert m (qfo m s))
theorem qgr {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat)
    (submask : mask &&& m = m) (properGoal : ¬ qnc m goal) :
    ∃ n, n + (q1ov m s).card ≤ k ∧ qpo m (goal &&& m) n t (q5l m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0, ?_, ?_⟩
    · simp only [q1ov, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ q5l m {goal}
      simp [q5l, qfo]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n, cap, built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [q1uk nn] at cap
    have card := q1uo m a u
    have old : a &&& m ∈ q5l m (insert a u) := by simp [q5l, q1un]
    by_cases f : qnc m a
    · have ff := (q1ui submask a).mpr f
      simp only [f, ff, ite_true] at cap card
      refine ⟨n, by omega, q9z (Nat.le_succ t) (ql7 ?_ built)⟩
      intro w hw
      simp only [q5l, q1un, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (q1ui submask a).mp f
      simp only [f, nf, ite_false] at cap card
      refine ⟨n + 1, by omega, Or.inr (Or.inl ⟨_, old, ql7 ?_ built⟩)⟩
      intro w hw
      simp only [q5l, q1un, Finset.mem_insert] at hw ⊢
      rw [q1t4 submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := q1jz d a b
    obtain ⟨n, cap, built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (q1ov m (insert v u)).card ≤ k at cap
    rw [q1uk nn] at cap
    have ca := q1uo m a (insert b u)
    have cb := q1uo m b u
    by_cases simple : qnc m a ∨ qnc m b
    · have budget : n + (q1ov m (insert a (insert b u))).card ≤ k + 1 := by
        by_cases fa : qnc m a <;> by_cases fb : qnc m b <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | have vf : qnc m v := q1tc fa fb; simp only [vf, ite_true] at cap; omega | omega | tauto
      refine ⟨n, budget, ql7 ?_ built⟩
      intro w hw
      simp only [q5l, q1un, Finset.mem_insert] at hw ⊢
      rcases hw with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := qu5 (d := d) simple
        tauto
      · tauto
    · have fa : ¬qnc m a := fun h => simple (Or.inl h)
      have fb : ¬qnc m b := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have ha : a &&& m ∈ q5l m (insert a (insert b u)) := by simp [q5l, q1un]
      have hb : b &&& m ∈ q5l m (insert a (insert b u)) := by simp [q5l, q1un]
      have sub : q5l m (insert v u) ⊆ insert (q1jz d (a &&& m) (b &&& m))
          (q5l m (insert a (insert b u))) := by
        intro w hw
        simp only [q5l, q1un, Finset.mem_insert] at hw ⊢
        rw [qsr] at hw
        tauto
      refine ⟨n + 1, by omega, ?_⟩
      cases t with
      | zero => exact Or.inr ⟨a &&& m, ha, b &&& m, hb, d, ql7 sub built⟩
      | succ t => exact Or.inr (Or.inr ⟨a &&& m, ha, b &&& m, hb, d, ql7 sub built⟩)
theorem q4e {mask : Nat} {bank : List Nat} {v : Nat} :
    qq0 mask bank v = true ↔ qbd mask bank v := by
  simp [qq0, qbd, or_assoc]
theorem qg {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : q92 mask bank v a b = true) : qfq mask bank v := by
  simp only [q92, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, q4e] at h
  exact ⟨a, b, h.1.1, h.1.2, h.2⟩
theorem qo {mask : Nat} {bank : List Nat} {v a : Nat}
    (h : qc6 mask bank v a = true) : qlw mask bank v := by
  simp only [qc6, Bool.and_eq_true, beq_iff_eq, q4e] at h
  exact ⟨a, h.1, h.2⟩
theorem qd (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) :
    let r := q8c mask needed recipes bank
    qkk mask bank r.2 r.1 := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change
      (let v := w &&& mask
       let res :=
         if needed.contains v && !qq0 mask bank v then
           if q92 mask bank v (a &&& mask) (b &&& mask) then
             let r := q8c mask needed recipes (v :: bank)
             (v :: r.1, r.2)
           else if qc6 mask bank v (a &&& mask) then
             let r := q8c mask needed recipes (v :: bank)
             (v :: r.1, r.2 + 1)
           else q8c mask needed recipes bank
         else q8c mask needed recipes bank
       qkk mask bank res.2 res.1)
    dsimp only
    split
    · split
      · rename_i _ hm
        have htl := ih ((w &&& mask) :: bank)
        have hgm := qg hm
        dsimp only at htl ⊢
        cases hr : (q8c mask needed recipes ((w &&& mask) :: bank)).2 with
        | zero => rw [hr] at htl; exact ⟨hgm, htl⟩
        | succ n => rw [hr] at htl; exact Or.inl ⟨hgm, htl⟩
      · split
        · rename_i _ _ hn
          exact Or.inr ⟨qo hn, ih ((w &&& mask) :: bank)⟩
        · exact ih bank
    · exact ih bank
theorem qcu (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    qwg mask words = (q1ov mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : q12l mask w = true ↔ qnc mask w := by
      simp [q12l, qnc]
    change (if q12l mask w then qwg mask ws + 1 else qwg mask ws) = _
    rw [List.toFinset_cons, q1uk fresh, ih nd.2]
    by_cases h : qnc mask w
    · simp [h, bool.mpr h]
    · have no : q12l mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
theorem qcr {mask nb1 nb2 : Nat} {roots first second : List Nat}
    (left : qkk mask roots nb1 first)
    (right : qkk mask (first ++ roots) nb2 second) :
    qkk mask roots (nb1 + nb2) (first ++ second) := by
  have permWeak {nb : Nat} {bank other vals : List Nat} (perm : bank.Perm other)
      (h : qkk mask bank nb vals) : qkk mask other nb vals :=
    qdf (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h
  induction first generalizing roots nb1 with
  | nil => exact q4l (Nat.le_add_left nb2 nb1) right
  | cons w ws ih =>
    have right' : qkk mask (ws ++ w :: roots) nb2 second :=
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
theorem q4f {mask goal n t : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : qpo mask goal n t pool) (supply : ∀ w ∈ pool, qbd mask bank w) :
    ∃ values, values.length ≤ n ∧ qkk mask bank t values ∧
      qbd mask (values ++ bank) goal := by
  induction n generalizing t pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have addMono {w : Nat} (g : qfq mask bank w)
        (tail : qpo mask goal n t (insert w pool)) :
        ∃ values, values.length ≤ n + 1 ∧ qkk mask bank t values ∧
          qbd mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, qbd mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact q4z (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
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
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [q1jz]⟩ h
    | succ t =>
      rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
      · obtain ⟨values, cap, build, hit⟩ := ih h supply
        exact ⟨values, by omega, build, hit⟩
      · have growing : ∀ v ∈ insert (mask ^^^ a) pool, qbd mask ((mask ^^^ a) :: bank) v := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inr (Or.inr List.mem_cons_self)
          · exact q4z (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
        obtain ⟨values, budget, build, hit⟩ := ih h growing
        refine ⟨(mask ^^^ a) :: values, by simp only [List.length_cons]; omega,
          Or.inr ⟨⟨a, supply a ha, rfl⟩, build⟩, ?_⟩
        rcases hit with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [q1jz]⟩ h
theorem q1j {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {bound : (Nat × Nat × List Nat × Nat × Nat)}
    (known : q1u6 bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1)
    (submask : mask &&& bound.2.1 = bound.2.1)
    (viable : qnu mask target state) :
    qg6 target state bound = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k remNot ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let r := q8c cut (qeb cut stock ws history) history.reverse stock
  change (decide (remNot ≤ boundNb) && (target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - qwg cut ws < minimum then
      if (ql6 cut stock ws).length + (fuel - qwg cut ws) < minimum then
        if (qeb cut stock ws history).length + (fuel - qwg cut ws) < minimum then
          decide (r.2 + remNot ≤ boundNb) &&
            decide (r.1.length + (fuel - qwg cut ws) < minimum) &&
            ws.all (fun w => qq0 cut (r.1 ++ stock) (w &&& cut))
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
  have pn : ¬qnc cut target := by simpa [qnc, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := qgr live cut submask pn
  rw [← qcu cut nd] at hn
  change n + qwg cut ws ≤ k at hn
  have supply : ∀ w ∈ q5l cut ws.toFinset, qbd cut (r.1 ++ stock) w := by
    intro w hw
    simp only [q5l, qfo, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact q4e.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := q4f build supply
  have rBuilt : qkk cut stock r.2 r.1 := qd cut _ history.reverse stock
  have both := q4l notFit (qcr rBuilt built)
  have hit : qbd cut ((r.1 ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact q4z (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (r.1 ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem q1r {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (known : q1tq bounds) (submask : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (viable : qnu mask target state) :
    qei target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (qg6 target state bound || qei target bounds state) = false
    rw [q1j (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
def qjz (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem qr8 (f : (Fin rows → Bool)) (i : Fin rows) :
    (qjz f).getLsbD i.val = f i := by
  simp only [qjz, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem qyz (a b : (Fin rows → Bool)) :
    qjz (fun i => a i && b i) = qjz a &&& qjz b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, qr8 a ⟨i, hi⟩, qr8 b ⟨i, hi⟩, qr8 _ ⟨i, hi⟩]
theorem q1ba (a b : (Fin rows → Bool)) :
    qjz (fun i => a i || b i) = qjz a ||| qjz b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, qr8 a ⟨i, hi⟩, qr8 b ⟨i, hi⟩, qr8 _ ⟨i, hi⟩]
def qtj (f : (Fin rows → Bool)) : Nat := (qjz f).toNat
def q1sf (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  qtj fun i => word.testBit (sourceIndex i).val
theorem qwx : qtj (fun _ : Fin rows => false) = 0 := by
  have eq : qjz (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [qr8 _ ⟨i, hi⟩]
    simp
  simp [qtj, eq]
theorem qjo (sourceIndex : Fin rows → Fin rows) : q1sf sourceIndex 0 = 0 := by
  simpa [q1sf] using (qwx (rows := rows))
theorem qnf (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1sf sourceIndex (a &&& b) = q1sf sourceIndex a &&& q1sf sourceIndex b := by
  simp only [q1sf, Nat.testBit_and, qtj, qyz, BitVec.toNat_and]
theorem qv9 (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1sf sourceIndex (a ||| b) = q1sf sourceIndex a ||| q1sf sourceIndex b := by
  simp only [q1sf, Nat.testBit_or, qtj, q1ba, BitVec.toNat_or]
theorem qmt (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1sf sourceIndex (a ^^^ b) = q1sf sourceIndex a ^^^ q1sf sourceIndex b := by
  have eq : qjz (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      qjz (fun i => a.testBit (sourceIndex i).val) ^^^
      qjz (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, qr8 _ ⟨i, hi⟩, qr8 _ ⟨i, hi⟩, qr8 _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [q1sf, qtj, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem qj (sourceIndex : Fin rows → Fin rows)
    {nb oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : q1u6 nb oldMask bank src minimum)
    (masks : q1sf sourceIndex newMask = oldMask)
    (goal : q1sf sourceIndex dst = src)
    (supply : ∀ w ∈ roots, qbd oldMask bank (q1sf sourceIndex w)) :
    q1u6 nb newMask roots dst minimum := by
  apply qvu (q1sf sourceIndex) (qjo sourceIndex) masks
    (fun w => by rw [qmt, masks]) (qnf sourceIndex) (qv9 sourceIndex) supply
  rwa [goal]
theorem qm0 (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (q1sf sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  qr8 _ i
theorem q5f (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (q1sf sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (qjz _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem qq6 (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : q1to (q1cm rows) a) (bb : q1to (q1cm rows) b)
    (eq : q1sf sourceIndex a = q1sf sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [qm0, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, q1cm, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
theorem q1m8 (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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
theorem q1ue (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1tb (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1ul (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1um (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
def qjx (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem qmz {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : qjx goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := q1jz op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (qhu tail).2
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
    · exact q1m8 goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q1ue a b e i h1 h2 h3) (fun e i h1 h2 h3 => q1tb a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact q1m8 goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q1ul a b e i h1 h2 h3) (fun e i h1 h2 h3 => q1um a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)
theorem qhz {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
        · exact ⟨a, Finset.mem_insert_self .., q1ue a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q1tb a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., q1ul a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q1um a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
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
def qjk (w : (Nat × Nat × Nat)) : Nat := w.1
def qmv (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
def q6n (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p && !w.testBit n) &&
    stock.all (fun x => x == w || !x.testBit p || x.testBit n)
theorem q1g {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : qmv mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    qjk entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [qmv, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp, mn⟩, tp⟩, tn⟩, unequal⟩, rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, q12o p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [qjk, e] using hx)
    simpa [hw, q12o] using h
  have agree := qor live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [q12o, tp, falseBit] at agree
theorem q6 {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : q6n mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    qjk entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [q6n, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, _⟩, tp⟩, tn⟩, _⟩, rest⟩ := ok
  have falseBit : target.testBit n = false := by simpa using tn
  obtain ⟨u, hu, up, un⟩ := qhz live tp falseBit
  have h := List.all_eq_true.mp rest u (sub u hu)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', up, un] at h
  rcases h with (rfl | h) | h
  · exact hu
  · simp at h
  · simp at h
theorem qc {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : witnesses.all (q6n mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    (witnesses.map qjk).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact q6 (List.all_eq_true.mp ok entry mem) sub live
theorem qr {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : qn7 mask target)
    (masked : ∀ w ∈ stock, q1to mask w)
    (ok : witnesses.all (q6n mask target stock) = true)
    (bound : minimum ≤ (witnesses.map qjk).toFinset.card - 1) :
    q1u6 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q28 masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have card := Finset.card_le_card (qc ok sub live)
  have size := (qhu live).2
  omega
theorem q18 {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : qn7 mask target)
    (masked : ∀ w ∈ stock, q1to mask w)
    (ok : witnesses.all (q6n mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : qn7 cut (target &&& cut))
    (supplies : ∀ w ∈ stock, qbd cut cutStock (w &&& cut))
    (known : q1u6 0 cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (q1ov cut (witnesses.map qjk).toFinset).card) :
    q1u6 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q28 masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have subW := qc ok sub live
  have subFlat : q1ov cut (witnesses.map qjk).toFinset ⊆ q1ov cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬qnc cut target := by simpa [qnc, qn7] using cutProper
  obtain ⟨n, budget, built⟩ := qgr live cut submask pf
  have starts : ∀ w ∈ q5l cut S, qbd cut cutStock w := by
    intro w hw
    simp only [q5l, qfo, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys, len, built', out⟩ := q4f built starts
  have lower := known ys built' out
  omega
def q47 (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
def q1jw (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ q1sf select mask = mask ∧ q1sf select goal = goal
def q1s8 (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def qx8 (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem qcs : qx8 (fun _ => 0) := by
  simp [qx8]
theorem qjw {f g : Nat → Nat} (hf : qx8 f) (hg : qx8 g) :
    qx8 (fun w => f w ||| g w) := by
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
theorem q9t (mask n : Nat) : qx8 (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem q6v (mask n : Nat) : qx8 (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem qe7 (move : (List (Nat × Nat) × List (Nat × Nat))) : qx8 (q1s8 move) := by
  obtain ⟨left, right⟩ := move
  unfold q1s8
  apply qjw
  · induction left with
    | nil => exact qcs
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qjw (q9t part count) ih
  · induction right with
    | nil => exact qcs
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qjw (q6v part count) ih
def q1ng (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (q1s8 step w)) move) w
theorem qkn : qx8 id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem qdz {f g : Nat → Nat} (hf : qx8 f) (hg : qx8 g) :
    qx8 (fun w => f (g w)) := by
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
theorem qak (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : qx8 (q1ng move) := by
  induction move with
  | nil => exact qkn
  | cons op ops ih =>
    change qx8 (fun w => q1ng ops (q1s8 op w))
    exact qdz ih (qe7 op)
theorem qdc (select : Fin rows → Fin rows) : qx8 (q1sf select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (q1sf select w).testBit ii.val = true ↔ _
    rw [qm0]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (q1sf select (2 ^ (select ii).val)).testBit ii.val = true
      rw [qm0, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (q1sf select (2^j)).testBit ii.val = true at bit
      rw [qm0, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [q5f _ _ _ (Nat.le_of_not_gt inside)]
    simp [q5f _ _ _ (Nat.le_of_not_gt inside)]
theorem q1s {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : q1to (q1cm rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q1ng move (2 ^ i.val) = q1sf select (2 ^ i.val))
    {w : Nat} (masked : q1to mask w) : q1ng move w = q1sf select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [qak, qdc]
  have source {j : Nat} (bit : w.testBit j = true) :
      q1ng move (2^j) = q1sf select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, q1cm, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem qh0 {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      q1sf select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (q1sf select (2 ^ j.val)).testBit pos.val = _
    rw [qm0, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [q5f _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem q4h {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : q1to (q1cm rows) mask)
    (gm : q1to mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q1ng move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : q1ng move mask = mask) (sameGoal : q1ng move goal = goal) :
    q1jw mask goal select ∧ ∀ w, q1to mask w → q1ng move w = q1sf select w := by
  have agree {w : Nat} (hw : q1to mask w) : q1ng move w = q1sf select w :=
    q1s bm (fun i h => (basis i h).trans (qh0 left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [q1to])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem qiz {mask w : Nat} (bm : q1to (q1cm rows) mask)
    (bw : q1to mask w) : q1to (q1cm rows) w := by
  unfold q1to at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem q4d {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : q1jw mask goal select) (maskBounds : q1to (q1cm rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, q1to mask w) :
    LiveWord mask goal k t (S.image (q1sf select)) := by
  let f := q1sf select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : q1to mask a) (mb : q1to mask b) :
      f a = f b → a = b :=
    qq6 select auto.1 (qiz maskBounds ma) (qiz maskBounds mb)
  have proper {a : Nat} (ma : q1to mask a) (ha : qn7 mask a) :
      qn7 mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [q1to]) (eq.trans (qjo select).symm)),
      fun eq => ha.2 (inj ma (by simp [q1to]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : q1to mask v)
      (ms : ∀ w ∈ S, q1to mask w) : f v ∉ S.image f := by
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
    have mv : q1to mask v := by
      apply qm9 (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, q1to mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change q1sf select (mask ^^^ a) = _
      rw [qmt, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := q1jz op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : q1to mask v := by
      apply qm9 (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, q1jz]⟩
    have hnew : ∀ w ∈ insert v U, q1to mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = q1jz op (f a) (f b) := by
      cases op
      · exact qnf ..
      · exact qv9 ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht
def qgf (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => qna (q1ng m w) next) ws
theorem qno {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, q1ng m w = q1sf select w) :
    (qgf m ws).toFinset = ws.toFinset.image (q1sf select) := by
  induction ws with
  | nil => simp [qgf]
  | cons w ws ih =>
    change (qna (q1ng m w) (qgf m ws)).toFinset = _
    rw [qbe, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def q193 (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0
def qwh (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows
theorem qim (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (qwh w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (qwh w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]
def qvm (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := qwh w chart.val
def q1mx (mask goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, mask.testBit (q193 chart i.val) = true ∧ goal.testBit (q193 chart i.val) = true) ∧
  (∀ i : Fin 12, mask.testBit (q193 chart (12 + i.val)) = true ∧ goal.testBit (q193 chart (12 + i.val)) = false)
def qon (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (q1mx mask goal c) (by unfold q1mx; infer_instance)
theorem qi7 {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : qon mask goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    q1mx mask goal c := by
  subst chart
  unfold q1mx
  exact of_decide_eq_true ok
theorem qhq (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (qvm chart w).testBit i = w.testBit (q193 chart i) := by
  exact qim w chart.val i (by rw [chart.property]; exact hi)
theorem qfb {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1mx mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (q193 chart i) = true := (ok.1 ⟨i, hi⟩).1
theorem q13f {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1mx mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (q193 chart i) = true := (ok.1 ⟨i, hi⟩).2
theorem qft {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1mx mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (q193 chart (12 + i)) = true := (ok.2 ⟨i, hi⟩).1
theorem q10v {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q1mx mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (q193 chart (12 + i)) = false := (ok.2 ⟨i, hi⟩).2
theorem q4p {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : q1mx mask goal chart) (nd : ws.Nodup) (kw : qjx goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (qvm chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (q193 chart p) (q193 chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (qvm chart w))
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
      exact (rectangle _ _ _ _ (q13f ok hp) (q13f ok hp') (q10v ok hn)
        (q10v ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (q13f ok (show q / 12 < 12 by omega))
        (q10v ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (q13f ok hp) (q10v ok hn)).2
      change (label (q / 12) (q % 12)).testBit (q193 chart (q / 12)) = true ∧
        (label (q / 12) (q % 12)).testBit (q193 chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (qvm chart w) (q / 12) (q % 12) hp hn
        ((qhq chart w (by omega)).trans h.1)
        ((qhq chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw
theorem qng {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : q1mx mask goal chart) (tight : ws.length = fuel + 1)
    (viable : qnu mask goal (fuel, 0, ws, [])) : PackedRect.rectOK1 (ws.map (qvm chart)) = true := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qhu live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 0 ≤ k + 1 at card
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  exact q4p ok nd (qmz live hk)
def qmh (mask : Nat) (sign : Nat → Bool) (w : Nat) : Nat :=
  if sign w then mask ^^^ w else w
def q1l (mask goal : Nat) (ws : Finset Nat) (sign : Nat → Bool) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ ws ∧ (qmh mask sign (f e i)).testBit e = true ∧
        (qmh mask sign (f e i)).testBit i = false) ∧
    (∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
theorem q9n (mask goal : Nat) (D D' : Finset Nat) (sign sign' : Nat → Bool)
    (u v w : Nat) (c : Nat → Nat → Bool) (f : Nat → Nat → Nat)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D ∧ sign x = sign' x)
    (hf : ∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ D' ∧ (qmh mask sign' (f e i)).testBit e = true ∧
        (qmh mask sign' (f e i)).testBit i = false)
    (hr : ∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qmh mask sign' w).testBit e = true → (qmh mask sign' w).testBit i = false →
      c e i = true → (qmh mask sign u).testBit e = true ∧ (qmh mask sign u).testBit i = false)
    (hcv : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qmh mask sign' w).testBit e = true → (qmh mask sign' w).testBit i = false →
      c e i = false → (qmh mask sign v).testBit e = true ∧ (qmh mask sign v).testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    q1l mask goal D sign := by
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
      exact ⟨hmem, by simpa [qmh, hsg] using h2, by simpa [qmh, hsg] using h3⟩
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
theorem q1sj (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q1uf (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> simp_all
theorem q1tl (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q3x {mask goal : Nat} {k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (tight : S.card + t = k + 1) :
    ∃ sign : Nat → Bool, q1l mask goal S sign := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, _⟩ := live
    refine ⟨fun _ => false, fun _ _ => goal, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    intro e i _ he _ hi
    exact ⟨by simp, by simpa [qmh] using he, by simpa [qmh] using hi⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, rfl, rfl, pa, fresh, tail⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · let v := mask ^^^ a
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have tailSize := (qhu tail).2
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
          (qmh mask sign a).testBit r = (qmh mask sign' v).testBit r := by
        simp only [qmh, sign, ite_true, v]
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
            by simpa [qmh, sign, hne] using h2,
            by simpa [qmh, sign, hne] using h3⟩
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
    · let v := q1jz op a b
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have vB : v ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
      have tailSize := (qhu tail).2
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
        have hwa : qmh mask sign a = a := by simp [qmh, hsa, hs]
        have hwb : qmh mask sign b = b := by simp [qmh, hsb, hs]
        have hwv : qmh mask sign' v = q1jz op a b := by simp [qmh, s, hs, v]
        cases op
        · exact q9n mask goal _ _ sign sign' a b v (fun _ i => !(a.testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1ue a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1tb a b e i h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
        · exact q9n mask goal _ _ sign sign' a b v (fun e _ => a.testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1ul a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1um a b e i h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
      | true =>
        have hwa : qmh mask sign a = mask ^^^ a := by simp [qmh, hsa, hs]
        have hwb : qmh mask sign b = mask ^^^ b := by simp [qmh, hsb, hs]
        have hwv : qmh mask sign' v = mask ^^^ q1jz op a b := by simp [qmh, s, hs, v]
        cases op
        · exact q9n mask goal _ _ sign sign' a b v (fun e _ => (mask ^^^ a).testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1ji mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1sj mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
        · exact q9n mask goal _ _ sign sign' a b v (fun _ i => !((mask ^^^ a).testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q1uf mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q1tl mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
theorem q8 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    {ws : List Nat} {sign : Nat → Bool}
    (ok : q1mx mask goal chart) (nd : ws.Nodup) (kw : q1l mask goal ws.toFinset sign) :
    PackedRect.avOK1Cov (ws.map (fun w => PackedRect.rectW (qvm chart (qmh mask sign w)))) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (q193 chart p) (q193 chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (qvm chart (qmh mask sign w)))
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
      exact (rectangle _ _ _ _ (qfb ok hp) (q13f ok hp) (qfb ok hp') (q13f ok hp')
        (qft ok hn) (q10v ok hn) (qft ok hn') (q10v ok hn')
        (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt q (by decide)
      have member := (good _ _ (qfb ok hp) (q13f ok hp) (qft ok hn) (q10v ok hn)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (qfb ok hp) (q13f ok hp) (qft ok hn) (q10v ok hn)).2
      change (qmh mask sign (label (q / 12) (q % 12))).testBit (q193 chart (q / 12)) = true ∧
        (qmh mask sign (label (q / 12) (q % 12))).testBit (q193 chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (qvm chart (qmh mask sign w)) (q / 12) (q % 12) hp hn
        ((qhq chart _ (by omega)).trans h.1)
        ((qhq chart _ (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1Cov_sound partition
  simpa only [List.map_map, Function.comp_def, part] using hw
def qhm {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem q8x {α : Type} (word : Nat) (cont : Nat → α) :
    qhm word cont = cont word := by cases word <;> rfl
def qae (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => qhm w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem q4s (words : List Nat) (cont : List Nat → Bool) :
    qae words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change qhm w (fun v => qae ws (fun rest => cont (v :: rest))) = _
    rw [q8x, ih]
def q4k (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    qhm (fuel - qwg mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        qae (ql6 mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            qae (qcv mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                let r := q8c mask needed history.reverse stock
                qae r.1 (fun replay =>
                  decide (r.2 + remNot ≤ boundNb) && decide (replay.length + remaining < lower) &&
                    ws.all (fun w => qq0 mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)
theorem q1e (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) :
    q4k target state bound = qg6 target state bound := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, mask, stock, lower, goal⟩ := bound
  simp [q4k, qg6, q4s, q8x, Nat.blt_eq]
def q4c (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => q4k target state bound || later) bounds
theorem q10 (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    q4c target bounds state = qei target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (q4k target state bound || q4c target bounds state) =
      (qg6 target state bound || qei target bounds state)
    rw [q1e, ih]
def q5g (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (qjk entry))
def q1fo (mask : Nat) (stock : List Nat) (fuel remNot : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (qsk stock fuel remNot token) else none
      else (previous (parent - 1)).bind (qn2 mask token)) (fuel + 1)) i
def q1td (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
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
               | some m => saved.2.2.1 == qgf m state.2.2.1
def qhs (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      qhm (p &&& w) (fun up =>
        qhm (n &&& w) (fun down =>
          rest up down &&
            qhm (p ^^^ up) (fun offP =>
              qhm (if directed then n else n ^^^ down) (rest offP))))) ws
theorem qq3 {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem q15 {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : qhs directed ws positive negative = false) :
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
      qhm (positive &&& w) (fun up =>
        qhm (negative &&& w) (fun down =>
          qhs directed ws up down &&
            qhm (positive ^^^ up) (fun offP =>
              qhm (if directed then negative else negative ^^^ down)
                (qhs directed ws offP))))) = false at fail
    simp only [q8x, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p, n, hp, hn, agree⟩ := ih off
      have hp' := qq3 hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply qq3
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
theorem q2h {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : q1to mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    qhs directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : qhs directed ws goal (mask ^^^ goal) = false := by
    cases h : qhs directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, agree⟩ := q15 openPair
  have pm := q8n goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => q8n goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := qor live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode, q12o] using agree w (List.mem_toFinset.mp hw))
    simp [q12o, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w, hw, a, b⟩ := qhz live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same
def qmn (ws : List Nat) : Nat → Nat → (Nat × Nat) :=
  List.rec
    (fun p n => if Nat.beq p 0 || Nat.beq n 0 then (0, 0) else (p, n))
    (fun w _ rest p n =>
      if Nat.beq p 0 || Nat.beq n 0 then (0, 0)
      else
        qhm (p &&& w) (fun up =>
          qhm (n &&& w) (fun down =>
            let r1 := rest up down
            qhm (p ^^^ up) (fun offP =>
              let r2 := rest offP n
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))) ws
theorem q46 {ws : List Nat} {positive negative : Nat} :
    (∀ p, (qmn ws positive negative).1.testBit p = true →
      ∃ n, positive.testBit p = true ∧ negative.testBit n = true ∧
        ∀ w ∈ ws, w.testBit p = true → w.testBit n = true) ∧
    (∀ n, (qmn ws positive negative).2.testBit n = true →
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
        else qhm (positive &&& w) (fun up =>
          qhm (negative &&& w) (fun down =>
            let r1 := qmn ws up down
            qhm (positive ^^^ up) (fun offP =>
              let r2 := qmn ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).1.testBit p = true at hp
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, q8x, Nat.testBit_or, Bool.or_eq_true] at hp
        rcases hp with h1 | h2
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).1 p h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨n, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).1 p h2
          have hpo := qq3 hp'
          refine ⟨n, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hp
    · intro n hn
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0)
        else qhm (positive &&& w) (fun up =>
          qhm (negative &&& w) (fun down =>
            let r1 := qmn ws up down
            qhm (positive ^^^ up) (fun offP =>
              let r2 := qmn ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).2.testBit n = true at hn
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, q8x, Nat.testBit_or, Bool.or_eq_true] at hn
        rcases hn with h1 | h2
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).2 n h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨p, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).2 n h2
          have hpo := qq3 hp'
          refine ⟨p, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hn
theorem q3b {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
        obtain ⟨w, hw, wp, wn⟩ := qhz tail hp hn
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
          cases op <;> simp only [q1jz, Bool.false_eq_true, ite_true, ite_false,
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
              · exact ⟨a, Finset.mem_insert_self .., q1ue a b p n wp wn (by simp [ha])⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q1tb a b p n wp wn (by cases h' : a.testBit n <;> simp_all)⟩
            · by_cases ha : a.testBit p = true
              · exact ⟨a, Finset.mem_insert_self .., q1ul a b p n wp wn ha⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q1um a b p n wp wn (by cases h' : a.testBit p <;> simp_all)⟩
          · exact Or.inl ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU), wp, wn⟩
        · exact Or.inr hneg
theorem qbn {mask goal : Nat} {ws : List Nat} {k : Nat}
    (goalMask : q1to mask goal) (live : LiveWord mask goal k 1 ws.toFinset) :
    let miss := qmn ws goal (mask ^^^ goal)
    qhs true ws miss.2 miss.1 = true := by
  dsimp only
  by_contra fail
  have openPair : qhs true ws (qmn ws goal (mask ^^^ goal)).2
      (qmn ws goal (mask ^^^ goal)).1 = false := by
    cases h : qhs true ws (qmn ws goal (mask ^^^ goal)).2
        (qmn ws goal (mask ^^^ goal)).1 <;> simp_all
  obtain ⟨n1, p2, hn1, hp2, hfall⟩ := q15 openPair
  obtain ⟨p1, hp1, hmn1, hall1⟩ := (q46 (ws := ws) (positive := goal) (negative := mask ^^^ goal)).2 n1 hn1
  obtain ⟨n2, hp2g, hmn2, hall2⟩ := (q46 (ws := ws) (positive := goal) (negative := mask ^^^ goal)).1 p2 hp2
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => q8n goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have xn1 := negInfo hmn1
  have xn2 := negInfo hmn2
  obtain ⟨h, hmono, hsep⟩ := q3b live
  have hn1_h : h.testBit n1 = true := by
    rcases hsep p1 n1 (q8n goalMask hp1) hp1 xn1.1 xn1.2 with ⟨w, hw, wp, wn⟩ | ⟨_, h1⟩
    · have := hall1 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h1
  have hp2_h : h.testBit p2 = false := by
    rcases hsep p2 n2 (q8n goalMask hp2g) hp2g xn2.1 xn2.2 with ⟨w, hw, wp, wn⟩ | ⟨h0, _⟩
    · have := hall2 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h0
  have hcont := hmono n1 p2 (fun w hw => by simpa using hfall w (List.mem_toFinset.mp hw)) hn1_h
  simp [hp2_h] at hcont
def qxi (ws : List Nat) (idx p n seenP seenN : Nat) (acc : Nat × Nat) : Nat × Nat :=
  if Nat.beq p 0 || Nat.beq n 0 then acc
  else match ws with
  | [] => (acc.1 ||| seenP, acc.2 ||| seenN)
  | w :: rest =>
    qhm (p &&& w) fun p1 =>
      qhm (n &&& w) fun n1 =>
        qhm (p ^^^ p1) fun p0 =>
          qhm (n ^^^ n1) fun n0 =>
            let a1 := qxi rest (idx + 1) p1 n1 seenP seenN acc
            let a2 := qxi rest (idx + 1) p0 n0 seenP seenN a1
            if Nat.beq seenP 0 && Nat.beq seenN 0 then
              let bit := 1 <<< idx
              let a3 := qxi rest (idx + 1) p1 n0 bit 0 a2
              qxi rest (idx + 1) p0 n1 0 bit a3
            else a2
def qn (mask : Nat) (c : { rows : List Nat // rows.length = 24 })
    (fpMask fnMask : Nat) : List Nat → Nat → Nat → (List Nat → Bool) → Bool
  | [], _, _, k => k []
  | w :: rest, idx, ambig, k =>
    if fpMask.testBit idx then
      qhm (PackedRect.rectW (qvm c w)) fun rw =>
        qn mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if fnMask.testBit idx then
      qhm (PackedRect.rectW (qvm c (mask ^^^ w))) fun rw =>
        qn mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if ambig == 0 then false
    else
      qhm (PackedRect.rectW (qvm c w)) fun rwP =>
        qhm (PackedRect.rectW (qvm c (mask ^^^ w))) fun rwN =>
          qn mask c fpMask fnMask rest (idx + 1) (ambig - 1) (fun tl => k (rwP :: tl) && k (rwN :: tl))
def q7c (mask goal : Nat) (c : { rows : List Nat // rows.length = 24 }) (ws : List Nat) : Bool :=
  let u := qxi ws 0 goal (mask ^^^ goal) 0 0 (0, 0)
  if !Nat.beq (u.1 &&& u.2) 0 then true
  else qn mask c u.1 u.2 ws 0 4 (fun rws => !PackedRect.avOK1Cov rws)
theorem q7l {mask : Nat} {all : List Nat} {sign : Nat → Bool} {f : Nat → Nat → Nat}
    {ws : List Nat} {idx p n seenP seenN : Nat} {acc : Nat × Nat}
    (hDrop : all.drop idx = ws)
    (hAcc : (∀ j, acc.1.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, acc.2.testBit j = true → sign (all.getD j 0) = true))
    (hAct : ∀ p' n', p.testBit p' = true → n.testBit n' = true →
      (seenP = 0 ∧ seenN = 0 →
        f p' n' ∈ ws ∧ mask.testBit p' = true ∧ mask.testBit n' = true ∧
        (qmh mask sign (f p' n')).testBit p' = true ∧
        (qmh mask sign (f p' n')).testBit n' = false) ∧
      ((seenP ≠ 0 ∨ seenN ≠ 0) →
        (∀ u ∈ ws, u.testBit p' = u.testBit n') →
        (∀ j, seenP.testBit j = true → sign (all.getD j 0) = false) ∧
        (∀ j, seenN.testBit j = true → sign (all.getD j 0) = true))) :
    (∀ j, (qxi ws idx p n seenP seenN acc).1.testBit j = true → sign (all.getD j 0) = false) ∧
    (∀ j, (qxi ws idx p n seenP seenN acc).2.testBit j = true → sign (all.getD j 0) = true) := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! hall
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i; simp [hall i]
  have sepNe {u : Nat} {p' n' : Nat} (hmp : mask.testBit p' = true) (hmn : mask.testBit n' = true)
      (h1 : (qmh mask sign u).testBit p' = true)
      (h2 : (qmh mask sign u).testBit n' = false)
      (heq : u.testBit p' = u.testBit n') : False := by
    cases hs : sign u <;> simp only [qmh, hs, Bool.false_eq_true, ite_false, ite_true,
      Nat.testBit_xor, hmp, hmn, heq] at h1 h2
    · exact Bool.noConfusion (h1.symm.trans h2)
    · exact Bool.noConfusion (h1.symm.trans h2)
  induction ws generalizing idx p n seenP seenN acc with
  | nil =>
    unfold qxi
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
    unfold qxi
    by_cases h0 : (Nat.beq p 0 || Nat.beq n 0) = true
    · simp only [h0, ite_true]; exact hAcc
    · simp only [h0, Bool.false_eq_true, ite_false, q8x]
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
      have hA1 : (∀ j, (qxi rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (qxi rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).2.testBit j = true →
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
      have hA2 : (∀ j, (qxi rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (qxi rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (qxi rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (qxi rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).2.testBit j = true →
            sign (all.getD j 0) = true) := by
        apply ih hDrop' hA1
        intro p' n' hp' hn'
        have hp0 := qq3 hp'
        have hn0 := qq3 hn'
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
          have hn0 := qq3 hn'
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
                simp only [qmh, hs, ite_true, Nat.testBit_xor, hmp, hp'.2] at h1
                simp at h1
            exact ⟨fun j hj => by rw [bitTest j hj, hwEq]; exact hsw, fun j hj => by simp at hj⟩)
        apply ih hDrop' hA3
        intro p' n' hp' hn'
        have hp0 := qq3 hp'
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
              simp only [qmh, hs, Bool.false_eq_true, ite_false] at h1
              rw [hp0.2] at h1; simp at h1
          exact ⟨fun j hj => by simp at hj, fun j hj => by rw [bitTest j hj, hwEq]; exact hsw⟩
      · simp only [hsz, ite_false]
        exact hA2
theorem q3 {mask : Nat} {c : { rows : List Nat // rows.length = 24 }}
    {all xs : List Nat} {idx fpMask fnMask ambig : Nat} {sign : Nat → Bool} {k : List Nat → Bool}
    (hDrop : all.drop idx = xs)
    (hMask : (∀ j, fpMask.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, fnMask.testBit j = true → sign (all.getD j 0) = true))
    (hok : qn mask c fpMask fnMask xs idx ambig k = true) :
    k (xs.map (fun w => PackedRect.rectW (qvm c (qmh mask sign w)))) = true := by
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
    unfold qn at hok
    cases hfp : fpMask.testBit idx
    · cases hfn : fnMask.testBit idx
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false] at hok
        cases ambig with
        | zero => simp at hok
        | succ ambig =>
          simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false, q8x] at hok
          have r := ih hDrop' hok
          rcases Bool.and_eq_true_iff.mp r with ⟨rP, rN⟩
          cases hs : sign w
          · simpa [qmh, hs] using rP
          · simpa [qmh, hs] using rN
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false, ite_true, q8x] at hok
        have hs : sign w = true := by rw [← hwEq]; exact hMask.2 idx hfn
        simpa [qmh, hs] using ih hDrop' hok
    · simp only [hfp, ite_true, q8x] at hok
      have hs : sign w = false := by rw [← hwEq]; exact hMask.1 idx hfp
      simpa [qmh, hs] using ih hDrop' hok
theorem qd4 {mask goal fuel : Nat} {c : { rows : List Nat // rows.length = 24 }} {ws : List Nat}
    (goalMask : q1to mask goal) (ok : q1mx mask goal c) (tight : ws.length = fuel)
    (viable : qnu mask goal (fuel, 1, ws, [])) :
    q7c mask goal c ws = false := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qhu live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 1 ≤ k + 1 at card
  have hk : ws.toFinset.card + 1 = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  obtain ⟨sign, skw⟩ := q3x live hk
  have rectTrue := q8 ok nd skw
  obtain ⟨f, hf, _⟩ := skw
  apply Bool.eq_false_iff.mpr
  intro hbad
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => q8n goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have hU := q7l (all := ws) (sign := sign) (f := f) (ws := ws) (idx := 0)
    (p := goal) (n := mask ^^^ goal) (seenP := 0) (seenN := 0) (acc := (0, 0))
    (by simp) ⟨fun j h => by simp at h, fun j h => by simp at h⟩ (fun p' n' hp' hn' => by
      have pm := q8n goalMask hp'
      have nm := negInfo hn'
      have fspec := hf p' n' pm hp' nm.1 nm.2
      exact ⟨fun _ => ⟨List.mem_toFinset.mp fspec.1, pm, nm.1, fspec.2.1, fspec.2.2⟩,
        fun hne _ => False.elim (hne.elim (fun h => h rfl) (fun h => h rfl))⟩)
  unfold q7c at hbad
  dsimp only at hbad
  by_cases hcon : (Nat.beq ((qxi ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
      (qxi ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0) = false
  · have hne : ((qxi ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qxi ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) ≠ 0 := by
      intro hz; simp [hz] at hcon
    have hex : ∃ j, ((qxi ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qxi ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2).testBit j = true := by
      by_contra! hall
      apply hne; apply Nat.eq_of_testBit_eq; intro i; simp [hall i]
    obtain ⟨j, hj⟩ := hex
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact Bool.noConfusion ((hU.1 j hj.1).symm.trans (hU.2 j hj.2))
  · have hzt : Nat.beq ((qxi ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qxi ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0 = true := by
      cases h : Nat.beq _ 0 <;> simp_all
    simp only [hzt, Bool.not_true, Bool.false_eq_true, ite_false] at hbad
    have contra := q3 (all := ws) (idx := 0) (by simp) hU hbad
    simp [rectTrue] at contra
def q9w (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      qhm tag.1 (fun up => qhm tag.2 (fun down =>
        next (fun tail => k ((up, down) :: tail))))) tags) use
theorem q49 (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    q9w tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a, b⟩ := tag
    change qhm a (fun up => qhm b (fun down =>
      q9w rest (fun tail => use ((up, down) :: tail)))) = _
    simp only [q8x, ih]
def q1a (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2
def qey (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))
def qaq (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0, 0, 0))
    (fun tag _ more k =>
      qhm (q1a directed full tag) (fun column =>
        more (fun acc =>
          qhm (acc.1 ||| column) (fun once =>
            qhm (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              qhm (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once, twice, thrice)))))))
    tags) use
theorem q4r (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : qaq directed full tags use =
    use (tags.foldr (fun tag acc => qey acc (q1a directed full tag)) (0, 0, 0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change qhm (q1a directed full tag) (fun column =>
      qaq directed full tags (fun acc =>
        qhm (acc.1 ||| column) (fun once =>
          qhm (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            qhm (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once, twice, thrice)))))) = _
    simp only [q8x, ih]
    rfl
def qql (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      qhm (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset + shift))) 8) value 0
def qdp (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else q1a directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else q1a directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  qhm ((rest ||| q1a directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [q1u3 sample.1 18 (qql missing)])
def qc1 (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)
theorem qhp {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : q1to mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : qc1 mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code, _, check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := qor live ((q8n masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, q12o] using pair)
    simp [q12o, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word, mem, on, off⟩ := qhz live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode, on, off] at pair
def q1iw (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           !qhs true ws goal (mask ^^^ goal) ||
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (qvm c)))
            else false)
         else
           !qhs false ws goal (mask ^^^ goal) ||
           cut state ||
           (if remNot == 1 then
              (let miss := qmn ws goal (mask ^^^ goal)
               !qhs true ws miss.2 miss.1) ||
              (if ws.length == fuel then
                 chart.any (fun c => q7c mask goal c ws)
               else false)
            else false))))
def qar (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (qvm c)))
            else false) ||
           !qhs true ws goal (mask ^^^ goal)
         else
           cut state ||
           (if remNot == 1 then
              (if ws.length == fuel then
                 chart.any (fun c => q7c mask goal c ws)
               else false) ||
              (let miss := qmn ws goal (mask ^^^ goal)
               !qhs true ws miss.2 miss.1)
            else false) ||
           !qhs false ws goal (mask ^^^ goal))))
theorem q34 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    qar mask goal chart cut state = q1iw mask goal chart cut state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  unfold qar q1iw
  dsimp only
  congr 1; congr 1; congr 1
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true]
    cases qhs true ws goal (mask ^^^ goal) <;> cases cut (fuel, 0, ws, history) <;> simp
  | succ r =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false]
    cases r with
    | zero =>
      simp only [beq_self_eq_true, ite_true]
      cases qhs false ws goal (mask ^^^ goal) <;> cases cut (fuel, 1, ws, history) <;>
        cases (if ws.length == fuel then chart.any (fun c => q7c mask goal c ws) else false) <;>
        cases qhs true ws (qmn ws goal (mask ^^^ goal)).2 (qmn ws goal (mask ^^^ goal)).1 <;> simp
    | succ r =>
      cases qhs false ws goal (mask ^^^ goal) <;> cases cut (fuel, r + 2, ws, history) <;> simp
def qen (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1
def qq2 (n fuel remNot token : Nat) : Bool :=
  let op := token / 4 % 3
  let nextRem := if op == 2 then remNot - 1 else remNot
  qen n op (token % 4) + nextRem > (fuel - 1) + 1
def q1ql (ws : List Nat) (op keep x y : Nat) : List Nat :=
  q19y (op == 2 || keep.testBit 1) y (q19y (keep.testBit 0) x ws)
def qk6 (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x
def q6e (mask : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (a b op keep x y out : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, remNot, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    let nextRem := if op == 2 then remNot - 1 else remNot
    some (fuel - 1, nextRem, qna out (q1ql ws op keep x y), (out, x, y) :: history)
theorem q1z {mask a b op keep : Nat} {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.2.1.getD a 0
    let y := state.2.2.1.getD b 0
    q6e mask state a b op keep x y (qk6 mask op x y) =
      qn2 mask (qty a b op keep) state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨keepEq, opEq, aEq, bEq⟩ := q4m (a := a) hb hop hk
  simp only [qn2, keepEq, opEq, aEq, bEq]
  rfl
def qj7 (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, q1u3 positive width i, q1u3 negative width i) :: next (i + 1)) stock) 0
def qmj (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token
def qni (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank
def qgt (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank
def qnw (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4 * 3 * 64)) (0, 0, 0)
  let y := bank.getD (token / (4 * 3) % 64) (0, 0, 0)
  let tag := (qk6 mask op x.1 y.1, qk6 full op x.2.1 y.2.1, qk6 full op x.2.2 y.2.2)
  qgt tag (qni (op == 2 || keep.testBit 1) y.1 (qni (keep.testBit 0) x.1 bank))
def qgx (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then qmj root token
      else qnw mask (q1cm width) token (previous (parent - 1))) (fuel + 1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags
def qe9 (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& q1cm 36) ||| (tail <<< 36)) ws
def qhn (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 36)) n
def qly (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (36 * a)) ||| (if right then 0 else 1 <<< (36 * b))
def qbb (mask goal packed marks a b : Nat) (left right : Bool) (out : Nat)
    (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    qhm code (fun code =>
      qhm (code &&& 511) (fun p =>
        qhm (code >>> 9) (fun n =>
          (if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n) &&
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 36 && Nat.blt n 36 &&
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          Nat.beq (contrast &&& (marks ^^^ qly a b left right)) 0)))
theorem qjb {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 36) :
    (qe9 ws).testBit (36 * i + row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& q1cm 36) ||| (qe9 ws <<< 36)).testBit (36 * i + row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      rw [q1cm, Nat.testBit_two_pow_sub_one]
      simp [width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 36 ≤ 36 * i.succ + row := by omega
      have offset : 36 * i.succ + row - 36 = 36 * i + row := by omega
      have past : ¬ 36 * i.succ + row < 36 := by omega
      rw [q1cm, Nat.testBit_two_pow_sub_one]
      simp [crossed, offset, past, ih hi]
theorem qjl {length i : Nat} (inside : i < length) :
    (qhn length).testBit (36 * i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (qhn length <<< 36)).testBit (36 * i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 36 ≤ 36 * i.succ := by omega
      have offset : 36 * i.succ - 36 = 36 * i := by omega
      simp [crossed, offset, ih hi]
def q3o (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat))
    (tags : List (Nat × Nat)) : Bool :=
  let (fuel, remNot, ws, _) := state
  let n := ws.length
  (n ≤ 64) && (remNot != 0 || !ws.contains goal) &&
  qhm (qe9 ws) (fun packed =>
    qhm (qhn n) (fun marks =>
      q9w tags (fun tags =>
    qhm (q1cm sample.2) (fun full =>
      qaq false full tags (fun normal =>
        qaq true full tags (fun tight =>
          let visit := fun a b op retains =>
            qhm (ws.getD a 0) (fun x =>
              qhm (ws.getD b 0) (fun y =>
                qhm (qk6 mask op x y) (fun out =>
                  if out == 0 || out == mask || ws.contains out then true else
                    let xs := tags.getD a (0, 0)
                    let ys := tags.getD b (0, 0)
                    qhm (qk6 full op xs.1 ys.1) (fun up =>
                      qhm (qk6 full op xs.2 ys.2) (fun down =>
                        let nextRem := if op == 2 then remNot - 1 else remNot
                        let directed := nextRem == 0
                        qs6 0 retains (fun keep =>
                          let token := qty a b op keep
                          if qq2 n fuel remNot token then true else
                            let pairs := qdp sample full normal tight xs ys (up, down) directed op keep
                            if qbb mask goal packed marks a b (keep.testBit 0) (op == 2 || keep.testBit 1) out directed pairs then true
                            else match q6e mask state a b op keep x y out with
                            | none => true
                            | some (cfuel, crem, cws, chist) => qae cws (fun forced =>
                              let child := (cfuel, crem, forced, chist)
                              reference token child || qar mask goal chart cut child)))))))
          if remNot == 0 then
            let binRet := if n > fuel then 1 else if n == fuel then 3 else 4
            qs6 0 n (fun a =>
              qs6 (a + 1) (n - (a + 1)) (fun b =>
                qs6 0 2 (fun op => visit a b op binRet)))
          else
            let r := remNot - 1
            let unRet := if n + r > fuel then 0 else if n + r == fuel then 1 else 2
            let binRet := if n + r > fuel then 0 else if n + r == fuel then 1 else if n + r + 1 == fuel then 3 else 4
            qs6 0 n (fun a =>
              visit a a 2 unRet && qs6 (a + 1) (n - (a + 1)) (fun b =>
                qs6 0 2 (fun op => visit a b op binRet)))))))))
def qo2 (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem q9f {mask : Nat} {ws : List Nat} (ok : qo2 mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, q1to mask w := by
  simp only [qo2, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
def qfz (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat))))
    (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, remNot, ws, history) => qae ws (fun forced =>
      qo2 mask forced && q3o mask goal chart cut
        (q1td count states moves links (i + 1)) (fuel, remNot, forced, history) sample (tags i))
def qdy (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel remNot : Nat) : Bool :=
  qs6 0 (2 ^ stock.length) fun token =>
    let state := qsk stock fuel remNot token
    !q5g witnesses state.2.2.1 || q1iw mask goal chart cut state || reference token state
theorem qej {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q1to mask goal) (chartOK : ∀ c, chart = some c → q1mx mask goal c)
    (viable : qnu mask goal state) (noCut : cut state = false) :
    q1iw mask goal chart cut state = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  have ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qhu live).2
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
      simp [q1iw, fit0, hm]
    · have dir := q2h (directed := true) masked live (fun _ => rfl)
      by_cases tight : ws.length = fuel + 1
      · have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (qvm c))) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qnu mask goal (fuel, 0, ws, []) := viable
            have ok := qng (chartOK c opt) tight vt
            simp [ok]
        simp [q1iw, fit0, hz, tight, dir, noCut, noChart]
      · simp [q1iw, fit0, hz, tight, dir, noCut]
  | succ rem =>
    have hpos : fuel ≠ 0 := by
      intro hz; subst hz
      have kz : k = 0 := by omega
      subst k
      obtain ⟨h0, _, _⟩ := live
      exact Nat.succ_ne_zero rem h0
    have hne0 : (rem + 1 == 0) = false := by simp
    have hne0' : (rem + 1 != 0) = true := by simp
    have sep := q2h (directed := false) masked live (by simp)
    cases rem with
    | zero =>
      have ch1 := qbn masked live
      by_cases tight : ws.length = fuel
      · have noChart : chart.any (fun c => q7c mask goal c ws) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qnu mask goal (fuel, 1, ws, []) := viable
            have ok := qd4 masked (chartOK c opt) tight vt
            simp [ok]
        simp [q1iw, fit, hpos, tight, sep, ch1, noCut, noChart]
      · simp [q1iw, fit, hpos, tight, sep, ch1, noCut]
    | succ rem =>
      simp [q1iw, fit, hpos, sep, noCut]
theorem q3y (w : Nat) (ws : List Nat) :
    (qna w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: qna w ws).length = _
    split <;> simp [ih]
theorem qcy (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (q19y keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [q19y]
theorem qib {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qn2 mask token state = some child)
    (wide : qq2 state.2.2.1.length state.1 state.2.1 token = true) :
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
  let rest := q19y b y (q19y a x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then remNot == 0 || i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qna z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qna z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  rw [← eq]
  change (qna z rest).length + nextRem > fuel - 1 + 1
  rw [q3y]
  have h1 := qcy a x ws
  have h2 := qcy b y (q19y a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 + nextRem > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
theorem qqf {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ q19y keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [q19y, nd.mem_erase_iff, and_comm] using h
  · simpa [q19y] using h
theorem qfw {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (q19y keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd
theorem qt {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : qbb mask goal (qe9 ws) (qhn ws.length)
      a b left right out directed pairs = true) :
    qc1 mask goal directed
      (out :: q19y right (ws.getD b 0) (q19y left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code, mem, verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code, mem, ?_⟩
  simp only [q8x, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨output, hp⟩, hn⟩, neg⟩, wp⟩, wn⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp, hn⟩, neg⟩, List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := qqf (qfw nd left (ws.getD a 0)) later
  have leftMem := qqf nd rightMem.1
  obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (qly a b left right).testBit (36 * i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (36 * j)).testBit (36 * i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 36 * j ≠ 36 * i by omega]
    simp [qly, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := qhn ws.length
  let signal := qe9 ws
  have mark : marks.testBit (36 * i) = true := qjl inside
  have test {j : Nat} (within : j < 36) :
      ((signal >>> j) &&& marks).testBit (36 * i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, qjb inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (36 * i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ qly a b left right)).testBit (36 * i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px, nx, pt, nt, Nat.testBit_and, Nat.testBit_xor, mark, omitted, p, n] at h ⊢
theorem qh8 {mask goal a b op keep out : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q1to mask goal) (viable : qnu mask goal child)
    (parent : state.2.2.1.Nodup) (eval : q6e mask state a b op keep
      (state.2.2.1.getD a 0) (state.2.2.1.getD b 0) out = some child) (pairs : List Nat) :
    qbb mask goal (qe9 state.2.2.1) (qhn state.2.2.1.length)
      a b (keep.testBit 0) (op == 2 || keep.testBit 1) out
      ((if op == 2 then state.2.1 - 1 else state.2.1) == 0) pairs = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := qt parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := q1ql ws op keep x y
  let nextRem := if op == 2 then remNot - 1 else remNot
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qna out bank, (out, x, y) :: history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h, h'] at eval
  have eq : (fuel - 1, nextRem, qna out bank, (out, x, y) :: history) = child := by simpa [h, h'] using eval
  subst child
  obtain ⟨nd, k, cap, live⟩ := viable
  have same : (out :: bank).toFinset = (qna out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, qcz]
  have openBank := qhp (pairs := pairs) (directed := nextRem == 0) masked
    (show LiveWord mask goal k nextRem (out :: bank).toFinset by rwa [same])
    (fun h0 => beq_iff_eq.mp h0)
  exact Bool.noConfusion (closed.symm.trans openBank)
theorem qmu {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {ref : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : q3o mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : qn2 mask (qty a b op keep) state = some child)
    (masked : q1to mask goal) (viable : qnu mask goal child) (nd : state.2.2.1.Nodup)
    (openChild : q1iw mask goal chart cut child = false) :
    ref (qty a b op keep) child = true := by
  have narrow : qq2 state.2.2.1.length state.1 state.2.1 (qty a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := qib eval h
    obtain ⟨f, rn, w, path⟩ := child
    simp [q1iw, tooMany] at openChild
  have openChild' : qar mask goal chart cut child = false := by
    rwa [q34]
  have fuelPos : 0 < state.1 := by
    obtain ⟨f, rn, w, h⟩ := state
    change 0 < f
    by_contra hf
    have hf0 : f = 0 := by omega
    simp [qn2, hf0] at eval
  obtain ⟨fuel, remNot, ws, history⟩ := state
  dsimp only at ha legal eval nd narrow fuelPos
  have notStale : ∀ {x y out : Nat},
      q6e mask (fuel, remNot, ws, history) a b op keep x y out = some child →
      (out == 0 || out == mask || ws.contains out) = false := by
    intro x y out hd
    by_contra hst
    have hst' : (out == 0 || out == mask || ws.contains out) = true := by
      cases h : (out == 0 || out == mask || ws.contains out) <;> simp_all
    unfold q6e at hd
    simp only [q6e] at *
    simp at hd
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hst'
    rcases hst' with (h | h) | h <;> simp_all
  have tbSmall : (0 : Nat).testBit 0 = false ∧ (0 : Nat).testBit 1 = false ∧
      (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧
      (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧
      (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
  simp only [q3o, q49, q8x, q4r,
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
      have hfit : qen ws.length op keep ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q4m (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qen ws.length op keep ≤ fuel - 1 + 1 := by
          simpa [qq2, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length > fuel then 1 else if ws.length == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qen, hop2, Bool.false_or] at hfit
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
      have atA := qg7 body (i := a) (Nat.zero_le _) (by simpa using ha)
      have atB := qg7 atA (i := b) (by omega) (by omega)
      have atOp := qg7 atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qg7 atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qh8 (state := (fuel, 0, ws, history)) masked viable nd direct
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q4s, early, openChild', Bool.or_false] using atKeep
  | succ rem =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false] at body
    have atA := qg7 body (i := a) (Nat.zero_le _) (by simpa using ha)
    rcases Bool.and_eq_true_iff.mp atA with ⟨unary, binary⟩
    rcases legal with ⟨rfl, rfl, _, hk⟩ | ⟨ab, hb, hop, hk⟩
    · have fields := q1z (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := a) (op := 2) (keep := keep) (by omega) (by decide) (by omega)
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qen ws.length 2 keep + rem ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q4m (a := a) (by omega : a < 64) (by decide : 2 < 3) (by omega : keep < 4)
        have h : qen ws.length 2 keep + rem ≤ fuel - 1 + 1 := by
          simpa [qq2, ke, oe] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0 else if ws.length + (rem + 1 - 1) == fuel then 1 else 2) := by
        simp only [qen, beq_self_eq_true, Bool.true_or, ite_true, Nat.sub_zero] at hfit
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
      have atKeep := qg7 unary (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qh8 (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q4s, early, openChild', Bool.or_false] using atKeep
    · have fields := q1z (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qen ws.length op keep + (rem + 1) ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q4m (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qen ws.length op keep + (rem + 1) ≤ fuel - 1 + 1 := by
          simpa [qq2, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0
          else if ws.length + (rem + 1 - 1) == fuel then 1
          else if ws.length + (rem + 1 - 1) + 1 == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qen, hop2, Bool.false_or] at hfit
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
      have atB := qg7 binary (i := b) (by omega) (by omega)
      have atOp := qg7 atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qg7 atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qh8 (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q4s, early, openChild', Bool.or_false] using atKeep
theorem q97 {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qn2 mask token state = some child)
    (masked : ∀ w ∈ state.2.2.1, q1to mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.2.1, q1to mask w := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := q19y (op == 2 || keep.testBit 1) y (q19y (keep.testBit 0) x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qna z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qna z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega, ?_⟩
  have read (i : Nat) : qbd mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : q1to mask z := by
    apply qm9 masked
    unfold z
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inl rfl⟩
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inr rfl⟩
    · exact Or.inl ⟨x, read _, rfl⟩
  intro w hw
  rcases qcz.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply qr0 (keep.testBit 0) x ws w
    exact qr0 (op == 2 || keep.testBit 1) y _ w other
def qox (mask goal : Nat) (width : Nat)
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, q1jw mask goal select ∧
      ∀ w, q1to mask w → q1ng m w = q1sf select w
def q16m (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) :
    Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray
def qu {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& q1cm width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q1ng move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q1ng move mask = mask ∧ q1ng move goal = goal
def q4q {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& q1cm width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q1ng move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q1ng move mask = mask ∧ q1ng move goal = goal)
theorem q12 {width : Nat} {mask goal : Nat}
    {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : q4q mask goal entry = true) : qu mask goal entry := by
  rcases entry with ⟨move, select, inverse⟩
  unfold qu
  exact of_decide_eq_true ok
theorem q4o {width : Nat} {mask goal : Nat}
    {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (q4q mask goal) = true) :
    qox mask goal width (q16m cert) := by
  intro i m get
  simp only [q16m, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move, select, inverse⟩
    obtain ⟨left, right, bm, gm, basis, mm, mg⟩ :=
      q12 (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, q4h left right bm gm basis mm mg⟩
theorem qy8 {mask goal : Nat} {width count : Nat}
    {states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : q1to (q1cm width) mask)
    (valid : qox mask goal width moves)
    (masked : ∀ w ∈ state.2.2.1, q1to mask w)
    (ok : q1td count states moves links parent token state = true)
    {k : Nat} (live : LiveWord mask goal k state.2.1 state.2.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧ saved.2.1 = state.2.1 ∧
      LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  unfold q1td at ok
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
          have same : saved.2.2.1 = qgf m state.2.2.1 := beq_iff_eq.mp last
          rw [same, qno (fun w hw => agree w (masked w hw))]
          exact q4d auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
theorem qkh {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : q1to (q1cm width) mask)
    (goalMask : q1to mask goal)
    (chartOK : ∀ c, chart = some c → q1mx mask goal c)
    (cutSound : ∀ s, qnu mask goal s → cut s = false)
    (autos : qox mask goal width moves)
    (verified : qs6 0 count (qfz mask goal chart cut count
      (q1fo mask stock fuel remInit forest) moves links sample tags) = true) :
    ∀ cap i saved, i < count → q1fo mask stock fuel remInit forest i = some saved →
      saved.1 = cap → ∀ k, k ≤ cap → ¬LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k kBound live
    rcases s with ⟨remaining, remNot, words, history⟩
    let s : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, remNot, words, history)
    let states := q1fo mask stock fuel remInit forest
    change states i = some s at stateEq
    have checked := qg7 verified (Nat.zero_le i) (by simpa using iBound)
    change qfz mask goal chart cut count states moves links sample tags i = true at checked
    simp only [qfz, stateEq, q4s, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := q9f checked.1
    have ok := checked.2
    have viable : qnu mask goal s := ⟨nd, k, sFuel ▸ kBound, live⟩
    have scanned := ok
    simp only [q3o, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases qid wide viable with ⟨hr0, hit⟩ | ⟨child, possible, cv⟩
    · change remNot = 0 at hr0
      have hmem : words.contains goal = true := List.contains_iff_mem.mpr hit
      change (remNot != 0 || !words.contains goal) = true at absent
      rw [hr0, hmem] at absent
      simp at absent
    obtain ⟨a, b, op, keep, ha, legal, eval⟩ := possible
    have r := qmu ok ha legal eval goalMask cv nd (qej goalMask chartOK cv (cutSound _ cv))
    have ⟨less, cm⟩ := q97 eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, _, tail⟩ :=
      qy8 maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' fits tail
theorem ql0 {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1to (q1cm width) mask)
    (goalMask : q1to mask goal)
    (chartOK : ∀ c, chart = some c → q1mx mask goal c)
    (autos : qox mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1to mask w) (stockNd : stock.Nodup)
    (known : q1tq bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qdy mask goal chart (q4c goal bounds) witnesses
      (q1td count (q1fo mask stock fuel remInit forest) moves links 0)
      stock fuel remInit = true)
    (nodeCheck : qs6 0 count (qfz mask goal chart (q4c goal bounds)
      count (q1fo mask stock fuel remInit forest) moves links sample tags) = true)
    {k : Nat} {S : Finset Nat} (hk : k ≤ fuel) (sub : ∀ w ∈ S, w ∈ stock)
    (ess : ∀ entry ∈ witnesses, qjk entry ∈ S)
    (live : LiveWord mask goal k remInit S) : False := by
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token, tokenBound, eq⟩ := qrx stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := qsk stock fuel remInit token
  have eq' : state.2.2.1.toFinset = S := eq
  have v : qnu mask goal state := ⟨(q45 stock token).nodup stockNd, k, hk, by rwa [eq']⟩
  have cutOpen (s : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (h : qnu mask goal s) :
      q4c goal bounds s = false := by
    rw [q10]
    exact q1r known submasks h
  have openRoot := qej goalMask chartOK v (cutOpen _ v)
  have allowed : q5g witnesses state.2.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact ess entry mem
  have checked := qg7 rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!q5g witnesses state.2.2.1 || q1iw mask goal chart (q4c goal bounds) state ||
    q1td count (q1fo mask stock fuel remInit forest) moves links 0 token state) = true at checked
  simp only [allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := qkh maskBounds goalMask chartOK cutOpen autos nodeCheck
  have still : LiveWord mask goal k remInit state.2.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.2.1, q1to mask w := by
    intro w hw
    exact stockMasked _ ((q45 stock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, _, plan⟩ := qy8 maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k hk plan
theorem qfs {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1to (q1cm width) mask)
    (goalMask : q1to mask goal) (proper : qn7 mask goal)
    (chartOK : ∀ c, chart = some c → q1mx mask goal c)
    (autos : qox mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1to mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (q6n mask goal stock) = true)
    (known : q1tq bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qdy mask goal chart (q4c goal bounds) witnesses
      (q1td count (q1fo mask stock fuel 0 forest) moves links 0)
      stock fuel 0 = true)
    (nodeCheck : qs6 0 count (qfz mask goal chart (q4c goal bounds)
      count (q1fo mask stock fuel 0 forest) moves links sample tags) = true) :
    q1u6 0 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q28 stockMasked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  exact ql0 maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
    (by omega) sub (fun e he => q6 (List.all_eq_true.mp essential e he) sub live) live
theorem qn0 {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1to (q1cm width) mask)
    (goalMask : q1to mask goal) (proper : qn7 mask goal)
    (chartOK : ∀ c, chart = some c → q1mx mask goal c)
    (autos : qox mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1to mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (qmv mask goal stock) = true)
    (mono : q1u6 0 mask stock goal (fuel + 1))
    (known : q1tq bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qdy mask goal chart (q4c goal bounds) witnesses
      (q1td count (q1fo mask stock fuel 1 forest) moves links 0)
      stock fuel 1 = true)
    (nodeCheck : qs6 0 count (qfz mask goal chart (q4c goal bounds)
      count (q1fo mask stock fuel 1 forest) moves links sample tags) = true) :
    q1u6 1 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q28 stockMasked build hit proper
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · have pf : ¬qnc mask goal := by
      unfold qnc; rw [goalMask]; exact fun h => h.elim proper.1 proper.2
    have sm : mask &&& mask = mask := by simp
    obtain ⟨n, hn, built⟩ := qgr live mask sm pf
    have starts : ∀ w ∈ q5l mask S, qbd mask stock w := by
      intro w hw
      simp only [q5l, qfo, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [stockMasked _ (sub _ hx)]
        exact Or.inr (Or.inr (sub _ hx))
    obtain ⟨ys, len, built', out⟩ := q4f built starts
    rw [goalMask] at out
    have lo := mono ys built' out
    omega
  · exact ql0 maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
      (by omega) sub (fun e he => q1g (List.all_eq_true.mp essential e he) sub live) live
def q7x (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := q1u3 index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let code := q1u3 data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid + 1) hi
      else none) trials) offset (offset + size)
def q48 (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem qp {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, q1to mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
theorem q13 {ws : List Nat}
    (h : (ws.dedup.length == ws.length) = true) : ws.Nodup :=
  List.nodup_iff_length_dedup_eq.mpr (beq_iff_eq.mp h)
theorem q4v {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => qq0 oldMask old (rename w)) = true) :
    ∀ w ∈ new, qbd oldMask old (rename w) := by
  intro w hw
  exact q4e.mp (List.all_eq_true.mp h w hw)
theorem q95 {start count : Nat} {f g : Nat → Bool}
    (hfg : ∀ i, f i = true → g i = true)
    (h : qs6 start count f = true) :
    qs6 start count g = true := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    change (f start && qs6 (start + 1) count f) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
    exact Bool.and_eq_true_iff.mpr ⟨hfg start h1, ih h2⟩
def qmy (start count : Nat) (step : Nat → Nat → Option Nat) (s : Nat) : Option Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ st => some st)
    (fun _ next i st =>
      match step i st with
      | none => none
      | some st' => next (i + 1) st') count) start s
theorem q2 {start count s0 s1 : Nat}
    {step : Nat → Nat → Option Nat} {check : Nat → Bool}
    (hstep : ∀ i s s', start ≤ i → i < start + count → step i s = some s' → check i = true)
    (h : qmy start count step s0 = some s1) :
    qs6 start count check = true := by
  induction count generalizing start s0 with
  | zero => rfl
  | succ count ih =>
    change (match step start s0 with | none => none | some st' => qmy (start + 1) count step st') = some s1 at h
    cases hs : step start s0 with
    | none => simp [hs] at h
    | some st' =>
      simp [hs] at h
      exact Bool.and_eq_true_iff.mpr ⟨hstep start s0 st' (Nat.le_refl _) (by omega) hs,
        ih (fun i s s' hlo hhi => hstep i s s' (by omega) (by omega)) h⟩
theorem qi {goal : Nat} {cuts : List (Nat × Nat × List Nat × Nat × Nat)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {b : (Nat × Nat × List Nat × Nat × Nat)}
    (hmem : b ∈ cuts) (hb : q4k goal state b = true) :
    q4c goal cuts state = true := by
  induction cuts with
  | nil => cases hmem
  | cons c cs ih =>
    change (q4k goal state c || q4c goal cs state) = true
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [hb]
    · simp [ih htl]
def q3i (mask : Nat) (stock : List Nat) (ws : List Nat) : Nat → List Nat → Nat × List Nat :=
  List.rec (motive := fun _ => Nat → List Nat → Nat × List Nat) (fun fl seen => (fl, seen))
    (fun w _ next fl seen =>
      qhm (w &&& mask) (fun v =>
        if Nat.beq v 0 || Nat.beq v mask then next (fl + 1) seen
        else next fl (if stock.contains v || seen.contains v then seen else v :: seen))) ws
def qfh (mask : Nat) (stock : List Nat) (ws : List Nat) : Nat × List Nat :=
  q3i mask stock ws 0 []
theorem qh (mask : Nat) (stock ws : List Nat) (fl : Nat) (seen : List Nat) :
    q3i mask stock ws fl seen =
      (fl + qwg mask ws,
       (List.rec (motive := fun _ => List Nat → List Nat) id
         (fun word _ next s => next (qzl mask stock s word)) ws) seen) := by
  induction ws generalizing fl seen with
  | nil => simp [q3i, qwg]
  | cons w ws ih =>
    change qhm (w &&& mask) (fun v =>
      if Nat.beq v 0 || Nat.beq v mask then q3i mask stock ws (fl + 1) seen
      else q3i mask stock ws fl (if stock.contains v || seen.contains v then seen else v :: seen)) =
      (fl + (if q12l mask w then qwg mask ws + 1 else qwg mask ws),
       (List.rec (motive := fun _ => List Nat → List Nat) id
         (fun word _ next s => next (qzl mask stock s word)) ws) (qzl mask stock seen w))
    rw [q8x]
    have h0eq : Nat.beq (w &&& mask) 0 = (w &&& mask == 0) := rfl
    have hmeq : Nat.beq (w &&& mask) mask = (w &&& mask == mask) := rfl
    rw [h0eq, hmeq]
    cases h0 : (w &&& mask == 0) <;> cases hm : (w &&& mask == mask) <;>
      simp [q12l, qzl, qq0, h0, hm, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
theorem q2r (mask : Nat) (stock seen : List Nat) (w : Nat) :
    seen.length ≤ (qzl mask stock seen w).length := by
  unfold qzl
  dsimp only
  split <;> simp
theorem q7 (mask : Nat) (stock ws seen : List Nat) :
    seen.length ≤ ((List.rec (motive := fun _ => List Nat → List Nat) id
      (fun word _ next s => next (qzl mask stock s word)) ws) seen).length := by
  induction ws generalizing seen with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    exact Nat.le_trans (q2r mask stock seen w) (ih (qzl mask stock seen w))
theorem q5 (mask : Nat) (stock ws : List Nat)
    (h : ql6 mask stock ws = []) :
    ws.all (fun w => qq0 mask stock (w &&& mask)) = true := by
  have go : ∀ ws seen,
      (List.rec (motive := fun _ => List Nat → List Nat) id
        (fun word _ next s => next (qzl mask stock s word)) ws) seen = [] →
      seen = [] ∧ ws.all (fun w => qq0 mask stock (w &&& mask)) = true := by
    intro ws
    induction ws with
    | nil => intro seen hs; exact ⟨hs, rfl⟩
    | cons w ws ih =>
      intro seen hs
      have hlen := q7 mask stock ws (qzl mask stock seen w)
      rw [hs] at hlen
      have hsw0 : qzl mask stock seen w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      have hseen_len := q2r mask stock seen w
      rw [hsw0] at hseen_len
      have hseen0 : seen = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hseen_len)
      subst hseen0
      have hav : qq0 mask stock (w &&& mask) = true := by
        unfold qzl at hsw0
        dsimp only at hsw0
        cases h1 : qq0 mask stock (w &&& mask) with
        | true => rfl
        | false =>
          have h1' : (w &&& mask == 0 || w &&& mask == mask || stock.contains (w &&& mask)) = false := h1
          simp at h1' hsw0
          exact False.elim (h1'.2 (hsw0 h1'.1.1 h1'.1.2))
      have ⟨_, hrest⟩ := ih [] (by simpa [hsw0] using hs)
      exact ⟨rfl, by simp [hav, hrest]⟩
  exact (go ws [] h).2
theorem q1p (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat)) :
    qcv mask stock history [] = [] := by
  induction history with
  | nil => rfl
  | cons h tl ih =>
    rcases h with ⟨out, a, b⟩
    change qcv mask stock tl (if [].contains (out &&& mask) then _ else []) = []
    simpa using ih
theorem qm (mask : Nat) (recipes : List (Nat × Nat × Nat)) (bank : List Nat) :
    q8c mask [] recipes bank = ([], 0) := by
  induction recipes generalizing bank with
  | nil => rfl
  | cons h tl ih =>
    rcases h with ⟨w, a, b⟩
    change (if [].contains (w &&& mask) && !qq0 mask bank (w &&& mask) then _ else q8c mask [] tl bank) = ([], 0)
    simpa using ih bank
def qk (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, _) := bound
  let (fuel, remNot, ws, history) := state
  Nat.ble remNot boundNb && Nat.blt fuel (lower + ws.length) &&
    let fs := qfh mask stock ws
    qhm (fuel - fs.1) (fun remaining =>
      if Nat.blt remaining lower then
        match fs.2 with
        | [] => true
        | start =>
          qae start (fun start =>
            if Nat.blt (start.length + remaining) lower then
              qae (qcv mask stock history start) (fun needed =>
                if Nat.blt (needed.length + remaining) lower then
                  let r := q8c mask needed history.reverse stock
                  qae r.1 (fun replay =>
                    Nat.ble (r.2 + remNot) boundNb && Nat.blt (replay.length + remaining) lower &&
                      ws.all (fun w => qq0 mask (replay ++ stock) (w &&& mask)))
                else false)
            else false)
      else false)
theorem q1 (target : Nat)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat))
    (hvalid : ((target &&& bound.2.1 == bound.2.2.2.2) && (bound.2.2.2.2 != 0) && (bound.2.2.2.2 != bound.2.1)) = true)
    (h : qk state bound = true) :
    q4k target state bound = true := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, mask, stock, lower, goal⟩ := bound
  unfold qk at h
  unfold q4k
  dsimp only at hvalid h ⊢
  have hfs : qfh mask stock ws = (qwg mask ws, ql6 mask stock ws) := by
    simpa [qfh, ql6] using qh mask stock ws 0 []
  rw [hfs] at h
  simp only [q8x, q4s, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hvalid h ⊢
  rcases h with ⟨⟨hle, _⟩, hbody⟩
  rcases hvalid with ⟨⟨hg1, hg2⟩, hg3⟩
  refine ⟨⟨⟨⟨decide_eq_true hle, hg1⟩, hg2⟩, hg3⟩, ?_⟩
  split at hbody
  · rename_i hlt
    simp only [hlt, ↓reduceIte]
    cases hst : ql6 mask stock ws with
    | nil =>
      have hav := q5 mask stock ws hst
      have hrc := q1p mask stock history
      have hrr := qm mask history.reverse stock
      simp [hst, hrc, hrr, hle, hlt, hav]
    | cons x xs =>
      simp only [hst] at hbody ⊢
      split at hbody
      · rename_i h1
        simp only [h1, ↓reduceIte]
        split at hbody
        · rename_i h2
          simp only [h2, ↓reduceIte]
          simpa [Nat.ble_eq, Nat.blt_eq, Bool.and_eq_true] using hbody
        · cases hbody
      · cases hbody
  · cases hbody
def qa4 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (qvm c)))
            else false) ||
           !qhs true ws goal (mask ^^^ goal)
         else
           (if remNot == 1 then
              (if ws.length == fuel then
                 chart.any (fun c => q7c mask goal c ws)
               else false) ||
              (let miss := qmn ws goal (mask ^^^ goal)
               !qhs true ws miss.2 miss.1)
            else false) ||
           !qhs false ws goal (mask ^^^ goal))))
theorem q1i {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (h : qa4 mask goal chart state = true) :
    qar mask goal chart cut state = true := by
  obtain ⟨fuel, remNot, ws, hist⟩ := state
  unfold qa4 at h
  unfold qar
  dsimp only at h ⊢
  cases remNot <;> simp_all <;> tauto
theorem qe {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (hgoal : (state.2.1 != 0 || !state.2.2.1.contains goal) = true)
    (hcut : cut state = true) :
    qar mask goal chart cut state = true := by
  obtain ⟨fuel, remNot, ws, hist⟩ := state
  unfold qar
  dsimp only at hgoal ⊢
  cases remNot <;> simp_all
def qq (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (op keep x y out : Nat) : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, remNot, ws, history) := state
  let nextRem := if Nat.beq op 2 then remNot - 1 else remNot
  (fuel - 1, nextRem, qna out (q1ql ws op keep x y), (out, x, y) :: history)
theorem q4 {mask a b op keep x y out : Nat}
    {state ch : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (h : q6e mask state a b op keep x y out = some ch) :
    ch = qq state op keep x y out := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  unfold q6e at h
  unfold qq
  dsimp only at h ⊢
  cases h1 : (fuel == 0 || decide (b ≥ ws.length) || (if (op == 2) = true then remNot == 0 || a != b || decide (keep ≥ 2) else decide (a ≥ b))) with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : (out == 0 || out == mask || ws.contains out) with
    | true => rw [h2] at h; simp at h
    | false =>
      rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h
      rfl
def qa (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cutsArr : Array (Nat × Nat × List Nat × Nat × Nat)) (hintBits hintMask stream : Nat)
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat))
    (tags : List (Nat × Nat)) : Bool :=
  let (fuel, remNot, ws, _) := state
  let n := ws.length
  Nat.ble n 64 && (remNot != 0 || !ws.contains goal) &&
  qhm (qe9 ws) (fun packed =>
    qhm (qhn n) (fun marks =>
      q9w tags (fun tags =>
    qhm (q1cm sample.2) (fun full =>
      qaq true full tags (fun tight =>
        let runWith := fun normal =>
          qhm ((fuel - 1) + 1) (fun f1 =>
          let visit := fun a b op retains pos =>
            qhm (ws.getD a 0) (fun x =>
              qhm (ws.getD b 0) (fun y =>
                qhm (qk6 mask op x y) (fun out =>
                  if Nat.beq out 0 || Nat.beq out mask || ws.contains out then some pos else
                    let xs := tags.getD a (0, 0)
                    let ys := tags.getD b (0, 0)
                    qhm (qk6 full op xs.1 ys.1) (fun up =>
                      qhm (qk6 full op xs.2 ys.2) (fun down =>
                        qhm (if Nat.beq op 2 then remNot - 1 else remNot) (fun nextRem =>
                          let directed := Nat.beq nextRem 0
                          qmy 0 retains (fun keep pos =>
                            if Nat.blt f1 (qen n op keep + nextRem) then some pos else
                              let pairs := qdp sample full normal tight xs ys (up, down) directed op keep
                              if qbb mask goal packed marks a b (keep.testBit 0) (Nat.beq op 2 || keep.testBit 1) out directed pairs then some pos
                              else if Nat.beq fuel 0 then some pos
                              else
                                let (cfuel, crem, cws, chist) := qq state op keep x y out
                                let child := (cfuel, crem, cws, chist)
                                qhm ((stream >>> pos) &&& hintMask) (fun h =>
                                  let ok :=
                                    if Nat.beq h 0 then
                                      reference (qty a b op keep) child || qa4 mask goal chart child
                                    else (crem != 0 || !cws.contains goal) &&
                                      match cutsArr[h - 1]? with
                                      | none => false
                                      | some bd => qk child bd
                                  if ok then qhm (pos + hintBits) some else none)) pos))))))
          let res :=
            if Nat.beq remNot 0 then
              let binRet := if n > fuel then 1 else if n == fuel then 3 else 4
              qmy 0 n (fun a pos =>
                qmy (a + 1) (n - (a + 1)) (fun b pos =>
                  qmy 0 2 (fun op pos => visit a b op binRet pos) pos) pos) 0
            else
              let r := remNot - 1
              let unRet := if n + r > fuel then 0 else if n + r == fuel then 1 else 2
              let binRet := if n + r > fuel then 0 else if n + r == fuel then 1 else if n + r + 1 == fuel then 3 else 4
              qmy 0 n (fun a pos =>
                match visit a a 2 unRet pos with
                | none => none
                | some pos1 =>
                  qmy (a + 1) (n - (a + 1)) (fun b pos =>
                    qmy 0 2 (fun op pos => visit a b op binRet pos) pos) pos1) 0
          res.isSome)
        if Nat.beq remNot 0 then runWith (0, 0, 0)
        else qaq false full tags runWith)))))
theorem q0 (mask goal : Nat)
    (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cutsArr : Array (Nat × Nat × List Nat × Nat × Nat)) (hintBits hintMask stream : Nat)
    (hvalid : cutsArr.toList.all (fun b => (goal &&& b.2.1 == b.2.2.2.2) && (b.2.2.2.2 != 0) && (b.2.2.2.2 != b.2.1)) = true)
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat))
    (tags : List (Nat × Nat))
    (h : qa mask goal chart cutsArr hintBits hintMask stream reference state sample tags = true) :
    q3o mask goal chart (q4c goal cutsArr.toList) reference state sample tags = true := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  unfold qa at h
  unfold q3o
  simp only [q8x, q49, q4r, q4s] at h ⊢
  rcases Bool.and_eq_true_iff.mp h with ⟨hpre, hres⟩
  have hpre' : (decide (ws.length ≤ 64) && (remNot != 0 || !ws.contains goal)) = true := by
    simpa [Nat.ble_eq] using hpre
  refine Bool.and_eq_true_iff.mpr ⟨hpre', ?_⟩
  generalize List.foldr (fun tag acc => qey acc (q1a false (q1cm sample.2) tag)) (0, 0, 0) tags = normal at hres ⊢
  generalize List.foldr (fun tag acc => qey acc (q1a true (q1cm sample.2) tag)) (0, 0, 0) tags = tight at hres ⊢
  have hle64 : ws.length ≤ 64 := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hpre).1
  have hvisit : ∀ (normUse : (Nat × Nat × Nat)) a b op retains pos pos',
      (normUse = normal ∨ (remNot == 0) = true) → b < 64 → op < 3 → retains ≤ 4 →
      (if (Nat.beq (qk6 mask op (ws.getD a 0) (ws.getD b 0)) 0 ||
            Nat.beq (qk6 mask op (ws.getD a 0) (ws.getD b 0)) mask ||
            ws.contains (qk6 mask op (ws.getD a 0) (ws.getD b 0))) = true then some pos
       else
         qmy 0 retains (fun keep pos =>
           if Nat.blt ((fuel - 1) + 1) (qen ws.length op keep + (if Nat.beq op 2 = true then remNot - 1 else remNot)) = true then some pos
           else
             if qbb mask goal (qe9 ws) (qhn ws.length) a b
               (keep.testBit 0) (Nat.beq op 2 || keep.testBit 1)
               (qk6 mask op (ws.getD a 0) (ws.getD b 0))
               (Nat.beq (if Nat.beq op 2 = true then remNot - 1 else remNot) 0)
               (qdp sample (q1cm sample.2) normUse tight
                 (tags.getD a (0, 0)) (tags.getD b (0, 0))
                 (qk6 (q1cm sample.2) op (tags.getD a (0, 0)).1 (tags.getD b (0, 0)).1,
                  qk6 (q1cm sample.2) op (tags.getD a (0, 0)).2 (tags.getD b (0, 0)).2)
                 (Nat.beq (if Nat.beq op 2 = true then remNot - 1 else remNot) 0) op keep) = true then some pos
             else if Nat.beq fuel 0 = true then some pos
             else
               let child := qq (fuel, remNot, ws, history) op keep (ws.getD a 0) (ws.getD b 0)
                 (qk6 mask op (ws.getD a 0) (ws.getD b 0))
               if (if Nat.beq ((stream >>> pos) &&& hintMask) 0 = true then
                     reference (qty a b op keep) child || qa4 mask goal chart child
                   else (child.2.1 != 0 || !child.2.2.1.contains goal) &&
                     match cutsArr[((stream >>> pos) &&& hintMask) - 1]? with
                     | none => false
                     | some bd => qk child bd) = true
               then some (pos + hintBits) else none) pos) = some pos' →
      (if (qk6 mask op (ws.getD a 0) (ws.getD b 0) == 0 ||
            qk6 mask op (ws.getD a 0) (ws.getD b 0) == mask ||
            ws.contains (qk6 mask op (ws.getD a 0) (ws.getD b 0))) = true then true
       else
         qs6 0 retains (fun keep =>
           if qq2 ws.length fuel remNot (qty a b op keep) = true then true
           else
             if qbb mask goal (qe9 ws) (qhn ws.length) a b
               (keep.testBit 0) (op == 2 || keep.testBit 1)
               (qk6 mask op (ws.getD a 0) (ws.getD b 0))
               ((if (op == 2) = true then remNot - 1 else remNot) == 0)
               (qdp sample (q1cm sample.2) normal tight
                 (tags.getD a (0, 0)) (tags.getD b (0, 0))
                 (qk6 (q1cm sample.2) op (tags.getD a (0, 0)).1 (tags.getD b (0, 0)).1,
                  qk6 (q1cm sample.2) op (tags.getD a (0, 0)).2 (tags.getD b (0, 0)).2)
                 ((if (op == 2) = true then remNot - 1 else remNot) == 0) op keep) = true then true
             else match q6e mask (fuel, remNot, ws, history) a b op keep (ws.getD a 0) (ws.getD b 0)
               (qk6 mask op (ws.getD a 0) (ws.getD b 0)) with
             | none => true
             | some (cfuel, crem, cws, chist) =>
               reference (qty a b op keep) (cfuel, crem, cws, chist) ||
                 qar mask goal chart (q4c goal cutsArr.toList) (cfuel, crem, cws, chist))) = true := by
    intro normUse a b op retains pos pos' hnorm hb hop hret hv
    have hbeq_out : (Nat.beq (qk6 mask op (ws.getD a 0) (ws.getD b 0)) 0 ||
        Nat.beq (qk6 mask op (ws.getD a 0) (ws.getD b 0)) mask ||
        ws.contains (qk6 mask op (ws.getD a 0) (ws.getD b 0))) =
        (qk6 mask op (ws.getD a 0) (ws.getD b 0) == 0 ||
        qk6 mask op (ws.getD a 0) (ws.getD b 0) == mask ||
        ws.contains (qk6 mask op (ws.getD a 0) (ws.getD b 0))) := rfl
    rw [hbeq_out] at hv
    cases hskip : (qk6 mask op (ws.getD a 0) (ws.getD b 0) == 0 ||
        qk6 mask op (ws.getD a 0) (ws.getD b 0) == mask ||
        ws.contains (qk6 mask op (ws.getD a 0) (ws.getD b 0))) with
    | true => simp
    | false =>
      simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      refine q2 ?_ hv
      intro keep s s' _ hklt hk
      have hwide_eq : Nat.blt ((fuel - 1) + 1) (qen ws.length op keep + (if Nat.beq op 2 = true then remNot - 1 else remNot)) =
          qq2 ws.length fuel remNot (qty a b op keep) := by
        obtain ⟨kEq, opEq, _, _⟩ := q4m (a := a) (keep := keep) hb hop (by omega)
        unfold qq2
        rw [kEq, opEq]
        apply Bool.eq_iff_iff.mpr
        simp only [Nat.blt_eq, decide_eq_true_eq]
        have hbo : (if Nat.beq op 2 = true then remNot - 1 else remNot) = (if (op == 2) = true then remNot - 1 else remNot) := rfl
        rw [hbo]
      rw [hwide_eq] at hk
      cases hwide : qq2 ws.length fuel remNot (qty a b op keep) with
      | true => simp
      | false =>
        simp only [hwide, Bool.false_eq_true, ↓reduceIte] at hk ⊢
        have hsm_eq :
            qdp sample (q1cm sample.2) normUse tight
              (tags.getD a (0, 0)) (tags.getD b (0, 0))
              (qk6 (q1cm sample.2) op (tags.getD a (0, 0)).1 (tags.getD b (0, 0)).1,
               qk6 (q1cm sample.2) op (tags.getD a (0, 0)).2 (tags.getD b (0, 0)).2)
              (Nat.beq (if Nat.beq op 2 = true then remNot - 1 else remNot) 0) op keep =
            qdp sample (q1cm sample.2) normal tight
              (tags.getD a (0, 0)) (tags.getD b (0, 0))
              (qk6 (q1cm sample.2) op (tags.getD a (0, 0)).1 (tags.getD b (0, 0)).1,
               qk6 (q1cm sample.2) op (tags.getD a (0, 0)).2 (tags.getD b (0, 0)).2)
              ((if (op == 2) = true then remNot - 1 else remNot) == 0) op keep := by
          rcases hnorm with rfl | hrz
          · rfl
          · have hr0 : remNot = 0 := beq_iff_eq.mp hrz
            subst hr0
            have hd : (Nat.beq (if Nat.beq op 2 = true then 0 - 1 else 0) 0) = true := by
              cases h2 : Nat.beq op 2 <;> simp
            have hd2 : ((if (op == 2) = true then 0 - 1 else 0) == 0) = true := hd
            rw [hd, hd2]
            rfl
        have hpair_eq :
            qbb mask goal (qe9 ws) (qhn ws.length) a b
              (keep.testBit 0) (Nat.beq op 2 || keep.testBit 1)
              (qk6 mask op (ws.getD a 0) (ws.getD b 0))
              (Nat.beq (if Nat.beq op 2 = true then remNot - 1 else remNot) 0)
              (qdp sample (q1cm sample.2) normUse tight
                (tags.getD a (0, 0)) (tags.getD b (0, 0))
                (qk6 (q1cm sample.2) op (tags.getD a (0, 0)).1 (tags.getD b (0, 0)).1,
                 qk6 (q1cm sample.2) op (tags.getD a (0, 0)).2 (tags.getD b (0, 0)).2)
                (Nat.beq (if Nat.beq op 2 = true then remNot - 1 else remNot) 0) op keep) =
            qbb mask goal (qe9 ws) (qhn ws.length) a b
              (keep.testBit 0) (op == 2 || keep.testBit 1)
              (qk6 mask op (ws.getD a 0) (ws.getD b 0))
              ((if (op == 2) = true then remNot - 1 else remNot) == 0)
              (qdp sample (q1cm sample.2) normal tight
                (tags.getD a (0, 0)) (tags.getD b (0, 0))
                (qk6 (q1cm sample.2) op (tags.getD a (0, 0)).1 (tags.getD b (0, 0)).1,
                 qk6 (q1cm sample.2) op (tags.getD a (0, 0)).2 (tags.getD b (0, 0)).2)
                ((if (op == 2) = true then remNot - 1 else remNot) == 0) op keep) := by
          rw [hsm_eq]; rfl
        rw [hpair_eq] at hk
        cases hpair : qbb mask goal (qe9 ws) (qhn ws.length) a b
            (keep.testBit 0) (op == 2 || keep.testBit 1)
            (qk6 mask op (ws.getD a 0) (ws.getD b 0))
            ((if (op == 2) = true then remNot - 1 else remNot) == 0)
            (qdp sample (q1cm sample.2) normal tight
              (tags.getD a (0, 0)) (tags.getD b (0, 0))
              (qk6 (q1cm sample.2) op (tags.getD a (0, 0)).1 (tags.getD b (0, 0)).1,
               qk6 (q1cm sample.2) op (tags.getD a (0, 0)).2 (tags.getD b (0, 0)).2)
              ((if (op == 2) = true then remNot - 1 else remNot) == 0) op keep) with
        | true => simp
        | false =>
          simp only [hpair, Bool.false_eq_true, ↓reduceIte] at hk ⊢
          cases hch : q6e mask (fuel, remNot, ws, history) a b op keep (ws.getD a 0) (ws.getD b 0)
              (qk6 mask op (ws.getD a 0) (ws.getD b 0)) with
          | none => simp
          | some ch =>
            have hfz : Nat.beq fuel 0 = false := by
              cases hfl : Nat.beq fuel 0 with
              | false => rfl
              | true =>
                have hf0 : fuel = 0 := Nat.beq_eq.mp hfl
                subst hf0
                unfold q6e at hch
                simp at hch
            rw [hfz] at hk
            simp only [Bool.false_eq_true, ↓reduceIte] at hk
            have heqch := q4 hch
            rw [← heqch] at hk
            rcases ch with ⟨cfuel, crem, cws, chist⟩
            cases hzero : Nat.beq ((stream >>> s) &&& hintMask) 0 with
            | true =>
              simp only [hzero, ↓reduceIte] at hk
              cases hok : (reference (qty a b op keep) (cfuel, crem, cws, chist) ||
                qa4 mask goal chart (cfuel, crem, cws, chist)) with
              | false => rw [hok] at hk; simp at hk
              | true =>
                rcases Bool.or_eq_true_iff.mp hok with href | hnc
                · exact Bool.or_eq_true_iff.mpr (Or.inl href)
                · exact Bool.or_eq_true_iff.mpr (Or.inr (q1i hnc))
            | false =>
              simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hk
              cases hok : ((crem != 0 || !cws.contains goal) &&
                match cutsArr[((stream >>> s) &&& hintMask) - 1]? with
                | none => false
                | some bd => qk (cfuel, crem, cws, chist) bd) with
              | false => rw [hok] at hk; simp at hk
              | true =>
                rcases Bool.and_eq_true_iff.mp hok with ⟨hchildPre, hmatch⟩
                cases hget : cutsArr[((stream >>> s) &&& hintMask) - 1]? with
                | none => simp [hget] at hmatch
                | some bd =>
                  simp only [hget] at hmatch
                  have hmem : bd ∈ cutsArr.toList := by
                    rcases Array.getElem?_eq_some_iff.mp hget with ⟨hlt, rfl⟩
                    cases cutsArr with
                    | mk l => exact List.getElem_mem hlt
                  have hbv := List.all_eq_true.mp hvalid bd hmem
                  exact Bool.or_eq_true_iff.mpr (Or.inr (qe hchildPre (qi hmem (q1 goal _ bd hbv hmatch))))
  have hbeq_rem : Nat.beq remNot 0 = (remNot == 0) := rfl
  rw [hbeq_rem] at hres
  cases hrem : (remNot == 0) with
  | true =>
    simp only [hrem, ↓reduceIte] at hres ⊢
    obtain ⟨posEnd, hposEnd⟩ := Option.isSome_iff_exists.mp hres
    refine q2 (fun a s1 s2 _ ha_lt ha => ?_) hposEnd
    refine q2 (fun b s3 s4 hb_lo hb_hi hb => ?_) ha
    refine q2 (fun op s5 s6 _ hop_lt hop => ?_) hb
    exact hvisit (0, 0, 0) a b op _ s5 s6 (Or.inr hrem) (by omega) (by omega) (by split <;> [omega; split <;> omega]) hop
  | false =>
    simp only [hrem, Bool.false_eq_true, ↓reduceIte] at hres ⊢
    obtain ⟨posEnd, hposEnd⟩ := Option.isSome_iff_exists.mp hres
    refine q2 (fun a s1 s2 _ ha_lt ha => ?_) hposEnd
    cases hu : (if (Nat.beq (qk6 mask 2 (ws.getD a 0) (ws.getD a 0)) 0 ||
          Nat.beq (qk6 mask 2 (ws.getD a 0) (ws.getD a 0)) mask ||
          ws.contains (qk6 mask 2 (ws.getD a 0) (ws.getD a 0))) = true then some s1
        else
          qmy 0 (if ws.length + (remNot - 1) > fuel then 0 else if ws.length + (remNot - 1) == fuel then 1 else 2) (fun keep pos =>
            if Nat.blt ((fuel - 1) + 1) (qen ws.length 2 keep + (if Nat.beq 2 2 = true then remNot - 1 else remNot)) = true then some pos
            else
              if qbb mask goal (qe9 ws) (qhn ws.length) a a
                (keep.testBit 0) (Nat.beq 2 2 || keep.testBit 1)
                (qk6 mask 2 (ws.getD a 0) (ws.getD a 0))
                (Nat.beq (if Nat.beq 2 2 = true then remNot - 1 else remNot) 0)
                (qdp sample (q1cm sample.2) normal tight
                  (tags.getD a (0, 0)) (tags.getD a (0, 0))
                  (qk6 (q1cm sample.2) 2 (tags.getD a (0, 0)).1 (tags.getD a (0, 0)).1,
                   qk6 (q1cm sample.2) 2 (tags.getD a (0, 0)).2 (tags.getD a (0, 0)).2)
                  (Nat.beq (if Nat.beq 2 2 = true then remNot - 1 else remNot) 0) 2 keep) = true then some pos
              else if Nat.beq fuel 0 = true then some pos
              else
                let child := qq (fuel, remNot, ws, history) 2 keep (ws.getD a 0) (ws.getD a 0)
                  (qk6 mask 2 (ws.getD a 0) (ws.getD a 0))
                if (if Nat.beq ((stream >>> pos) &&& hintMask) 0 = true then
                      reference (qty a a 2 keep) child || qa4 mask goal chart child
                    else (child.2.1 != 0 || !child.2.2.1.contains goal) &&
                      match cutsArr[((stream >>> pos) &&& hintMask) - 1]? with
                      | none => false
                      | some bd => qk child bd) = true
                then some (pos + hintBits) else none) s1) with
    | none => rw [hu] at ha; cases ha
    | some pos1 =>
      rw [hu] at ha
      refine Bool.and_eq_true_iff.mpr ⟨hvisit normal a a 2 _ s1 pos1 (Or.inl rfl) (by omega) (by decide) (by split <;> [omega; split <;> omega]) hu, ?_⟩
      refine q2 (fun b s3 s4 hb_lo hb_hi hb => ?_) ha
      refine q2 (fun op s5 s6 _ hop_lt hop => ?_) hb
      exact hvisit normal a b op _ s5 s6 (Or.inl rfl) (by omega) (by omega) (by split <;> [omega; split <;> [omega; split <;> omega]]) hop
def q3f (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cutsArr : Array (Nat × Nat × List Nat × Nat × Nat)) (streams : Array Nat) (hintBits hintMask : Nat)
    (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat))))
    (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, remNot, ws, history) => qae ws (fun forced =>
      qo2 mask forced && qa mask goal chart cutsArr hintBits hintMask (streams.getD i 0)
        (q1td count states moves links (i + 1)) (fuel, remNot, forced, history) sample (tags i))
theorem q9 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cutsArr : Array (Nat × Nat × List Nat × Nat × Nat)) (streams : Array Nat) (hintBits hintMask : Nat)
    (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat))))
    (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat))
    (hvalid : cutsArr.toList.all (fun b => (goal &&& b.2.1 == b.2.2.2.2) && (b.2.2.2.2 != 0) && (b.2.2.2.2 != b.2.1)) = true := by decide +kernel)
    (i : Nat)
    (h : q3f mask goal chart cutsArr streams hintBits hintMask count states moves links sample tags i = true) :
    qfz mask goal chart (q4c goal cutsArr.toList) count states moves links sample tags i = true := by
  unfold q3f at h
  unfold qfz
  cases hs : states i with
  | none => simp [hs] at h
  | some st =>
    rcases st with ⟨fuel, remNot, ws, history⟩
    simp only [hs, q4s, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, q0 mask goal chart cutsArr hintBits hintMask (streams.getD i 0) hvalid
      (q1td count states moves links (i + 1)) (fuel, remNot, ws, history) sample (tags i) h.2⟩
def q2x (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => qk state bound || later) bounds
theorem qb {target : Nat} {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (hvalid : bounds.all (fun b => (target &&& b.2.1 == b.2.2.2.2) && (b.2.2.2.2 != 0) && (b.2.2.2.2 != b.2.1)) = true)
    (h : q2x bounds state = true) :
    q4c target bounds state = true := by
  induction bounds with
  | nil => cases h
  | cons b bs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hvalid
    change (qk state b || q2x bs state) = true at h
    change (q4k target state b || q4c target bs state) = true
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact Bool.or_eq_true_iff.mpr (Or.inl (q1 target state b hvalid.1 h1))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (ih hvalid.2 h2))
theorem q9s {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {c1 c2 : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (hc : c1 state = true → c2 state = true)
    (h : q1iw mask goal chart c1 state = true) :
    q1iw mask goal chart c2 state = true := by
  obtain ⟨fuel, remNot, ws, hist⟩ := state
  unfold q1iw at h ⊢
  dsimp only at h ⊢
  cases h1 : c1 (fuel, remNot, ws, hist) with
  | true =>
    have h2 := hc h1
    cases remNot <;> simp_all
  | false =>
    cases remNot <;> simp_all <;> tauto
theorem ql {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {c1 c2 : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {witnesses : List (Nat × Nat × Nat)}
    {reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {stock : List Nat} {fuel remNot : Nat}
    (hc : ∀ s, c1 s = true → c2 s = true)
    (h : qdy mask goal chart c1 witnesses reference stock fuel remNot = true) :
    qdy mask goal chart c2 witnesses reference stock fuel remNot = true := by
  unfold qdy at h ⊢
  refine q95 (fun t ht => ?_) h
  rcases Bool.or_eq_true_iff.mp ht with h1 | h2
  · rcases Bool.or_eq_true_iff.mp h1 with h1a | h1b
    · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl h1a)))
    · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr (q9s (hc _) h1b))))
  · exact Bool.or_eq_true_iff.mpr (Or.inr h2)
def qpd {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def q1kw {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [qpd bank g]
theorem qne {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem qrn {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem q1eb {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem qnl {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (qpd bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [qpd, PEqualNP.CircuitLowerBounds.GateOp.eval, qrn, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qne bank i.val k
  · simp only [qpd, PEqualNP.CircuitLowerBounds.GateOp.eval, q1eb, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qne bank i.val k
  · simp only [qpd, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, qne]
theorem qku {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl q1kw bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (q1kw bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [q1kw, List.map_append, List.map_cons, List.map_nil,
        qnl bank i g (hfan g List.mem_cons_self).1]
    rw [ih (q1kw bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
theorem qf {mask w : Nat} {bank : List Nat}
    (av : qbd mask bank w) : qfq mask bank w :=
  ⟨w, w, av, av, Or.inl (by simp)⟩
theorem q51 {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op = .and ∨ g.op = .or) (hlen : g.inputs.length ≤ 2) :
    qfq (q1cm rows) (bank.map BitVec.toNat) (qpd bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  have zeroAv : qbd (q1cm rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : qbd (q1cm rows) (bank.map BitVec.toNat) (q1cm rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact qf (by simpa [qpd, q1cm] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact qf (by simpa [qpd] using q5z bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, q5z bank a, q5z bank b,
            Or.inl (by simp [qpd, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact qf (by simpa [qpd] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact qf (by simpa [qpd] using q5z bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, q5z bank a, q5z bank b,
            Or.inr (by simp [qpd, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
theorem q9a {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate) (hop : g.op = .not) :
    qlw (q1cm rows) (bank.map BitVec.toNat) (qpd bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  subst hop
  have zeroAv : qbd (q1cm rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  cases ins with
  | nil => exact ⟨0, zeroAv, by simpa [qpd] using q1tk (0 : BitVec rows)⟩
  | cons a _ => exact ⟨_, q5z bank a, by simpa [qpd] using q1tk (bank.getD a 0)⟩
theorem qo7 {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate) (nb : Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2)
    (hnot : (gs.filter fun g => @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.not)
      (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb) :
    ∃ vs, vs.length = gs.length ∧ qkk (q1cm rows) (bank.map BitVec.toNat) nb vs ∧
      ∀ v ∈ gs.foldl q1kw bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  letI : DecidableEq PEqualNP.CircuitLowerBounds.GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  induction gs generalizing bank nb with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := qpd bank g
    have hg := hfan g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, g'.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g'.inputs.length ≤ 2 := fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')
    have hop := hg.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have eq : (q1kw bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [q1kw, v]
    have swapSup : ∀ u ∈ bank.map BitVec.toNat ++ [v.toNat],
        qbd (q1cm rows) (v.toNat :: bank.map BitVec.toNat) u := by
      intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    rcases hop with hAnd | hOr | hNot
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hAnd] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (q1kw bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qkk (q1cm rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        qdf swapSup build
      have gm := q51 bank g (Or.inl hAnd) hg.2
      refine ⟨v.toNat :: xs, by simp [len], ?_, ?_⟩
      · cases nb with
        | zero => exact ⟨gm, b'⟩
        | succ nb => exact Or.inl ⟨gm, b'⟩
      · intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hOr] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (q1kw bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qkk (q1cm rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        qdf swapSup build
      have gm := q51 bank g (Or.inr hOr) hg.2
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
        obtain ⟨xs, len, build, sub⟩ := ih (q1kw bank g) nb hrest hnot'
        rw [eq] at build
        have b' : qkk (q1cm rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
          qdf swapSup build
        have gn := q9a bank g hNot
        refine ⟨v.toNat :: xs, by simp [len], Or.inr ⟨gn, b'⟩, ?_⟩
        intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem ql5 {nb m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : q1u6 nb m1 b1 g1 min) : q1u6 nb m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h
theorem ql3 {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl q1kw raw).getD C.output 0 = goal := by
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
  have hbits := qku raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← qne]
theorem qan {n m nb : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : q1u6 nb (q1cm (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ nb ∧ C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hnot, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := qo7 raw C.gates nb hfan hnot
  let eb := C.gates.foldl q1kw raw
  have same : eb.getD C.output 0 = goal := ql3 raw goal A hRaw hGoal C hfan hrep
  have av : qbd (q1cm (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega
theorem qs {nb mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : q1u6 nb mask stock goal min) : q1u6 nb mask raw goal min := by
  have hs : ∀ w ∈ raw, qbd mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  exact qi2 bound hs
theorem qmp {m g w : Nat} : qox m g w #[] := fun _ _ h => by simp at h
theorem q13i {m t : Nat} (h : (!(t == 0) && !(t == m)) = true) : qn7 m t := by
  have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨fun e => by simp [e] at h1, fun e => by simp [e] at h2⟩
theorem qq5 {m : Nat} {bs : List (Nat × Nat × List Nat × Nat × Nat)}
    (h : bs.all (fun b => m &&& b.2.1 == b.2.1) = true) : ∀ b ∈ bs, m &&& b.2.1 = b.2.1 :=
  fun b hb => beq_iff_eq.mp (List.all_eq_true.mp h b hb)
theorem q1uj {r nb om nm src dst min : Nat} {bank roots : List Nat}
    (f : Fin r → Fin r) (o : q1u6 nb om bank src min)
    (h : ((q1sf f nm == om) && (q1sf f dst == src) && roots.all (fun w => qq0 om bank (q1sf f w))) = true := by decide +kernel) :
    q1u6 nb nm roots dst min := by
  have ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h0, h2⟩ := (Bool.and_eq_true _ _).mp h1
  exact qj f o (beq_iff_eq.mp h0) (beq_iff_eq.mp h2) (q4v h3)
theorem q1qk {m t min : Nat} {st : List Nat} (w : List (Nat × Nat × Nat))
    (h : ((!(t == 0) && !(t == m)) && st.all (fun x => x &&& m == x) && w.all (q6n m t st)) = true := by decide +kernel)
    (hb : min ≤ (w.map qjk).toFinset.card - 1 := by decide +kernel) :
    q1u6 0 m st t min := by
  have ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h0, h2⟩ := (Bool.and_eq_true _ _).mp h1
  exact qr (witnesses := w) (q13i h0) (qp h2) h3 hb
theorem q1qm {m t min cut cg prior : Nat} {st cs : List Nat} (w : List (Nat × Nat × Nat))
    (kn : q1u6 0 cut cs cg prior)
    (h : ((!(t == 0) && !(t == m)) && st.all (fun x => x &&& m == x) && w.all (q6n m t st) && (m &&& cut == cut) && (!((t &&& cut) == 0) && !((t &&& cut) == cut)) && st.all (fun x => qq0 cut cs (x &&& cut)) && (t &&& cut == cg)) = true := by decide +kernel)
    (hb : min ≤ prior + (q1ov cut (w.map qjk).toFinset).card := by decide +kernel) :
    q1u6 0 m st t min := by
  have ⟨h0, hcg⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h1, h6⟩ := (Bool.and_eq_true _ _).mp h0
  have ⟨h2, h5⟩ := (Bool.and_eq_true _ _).mp h1
  have ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h2
  have ⟨h7, h8⟩ := (Bool.and_eq_true _ _).mp h3
  have ⟨h9, h10⟩ := (Bool.and_eq_true _ _).mp h7
  have e : cg = t &&& cut := (beq_iff_eq.mp hcg).symm
  exact q18 (witnesses := w) (cut := cut) (q13i h9) (qp h10) h8 (beq_iff_eq.mp h4) (q13i h5) (q4v (old := cs) h6) (e ▸ kn) hb
theorem q1tj {m g width fuel count : Nat} {st : List Nat}
    {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : Nat → Nat × Nat} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : Nat → Nat → Option (Nat × Nat)} {sample : Nat × Nat}
    {tags : Nat → List (Nat × Nat)}
    {bs : List (Nat × Nat × List Nat × Nat × Nat)} {w : List (Nat × Nat × Nat)}
    (autos : qox m g width moves) (kn : q1tq bs)
    (rc : qdy m g chart (q4c g bs) w (q1td count (q1fo m st fuel 0 forest) moves links 0) st fuel 0 = true)
    (nc : qs6 0 count (qfz m g chart (q4c g bs) count (q1fo m st fuel 0 forest) moves links sample tags) = true)
    (h : ((m &&& q1cm width == m) && (g &&& m == g) && (!(g == 0) && !(g == m)) && qon m g chart && st.all (fun x => x &&& m == x) && (st.dedup.length == st.length) && w.all (q6n m g st) && bs.all (fun b => m &&& b.2.1 == b.2.1)) = true := by decide +kernel) :
    q1u6 0 m st g (fuel + 1) := by
  have ⟨h1, h8⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h2, h7⟩ := (Bool.and_eq_true _ _).mp h1
  have ⟨h3, h6⟩ := (Bool.and_eq_true _ _).mp h2
  have ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h3
  have ⟨h9, h10⟩ := (Bool.and_eq_true _ _).mp h4
  have ⟨h11, h12⟩ := (Bool.and_eq_true _ _).mp h9
  have ⟨h13, h14⟩ := (Bool.and_eq_true _ _).mp h11
  exact qfs (beq_iff_eq.mp h13) (beq_iff_eq.mp h14) (q13i h12) (qi7 h10) autos (qp h5) (q13 h6) h7 kn (qq5 h8) rc nc
theorem q1tx {m g width fuel count prior : Nat} {st : List Nat}
    {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : Nat → Nat × Nat} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : Nat → Nat → Option (Nat × Nat)} {sample : Nat × Nat}
    {tags : Nat → List (Nat × Nat)}
    {bs : List (Nat × Nat × List Nat × Nat × Nat)} {w : List (Nat × Nat × Nat)}
    (autos : qox m g width moves) (mo : q1u6 0 m st g prior) (kn : q1tq bs)
    (rc : qdy m g chart (q4c g bs) w (q1td count (q1fo m st fuel 1 forest) moves links 0) st fuel 1 = true)
    (nc : qs6 0 count (qfz m g chart (q4c g bs) count (q1fo m st fuel 1 forest) moves links sample tags) = true)
    (h : ((m &&& q1cm width == m) && (g &&& m == g) && (!(g == 0) && !(g == m)) && qon m g chart && st.all (fun x => x &&& m == x) && (st.dedup.length == st.length) && w.all (qmv m g st) && bs.all (fun b => m &&& b.2.1 == b.2.1) && decide (fuel + 1 ≤ prior)) = true := by decide +kernel) :
    q1u6 1 m st g (fuel + 1) := by
  have ⟨h0, h15⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h1, h8⟩ := (Bool.and_eq_true _ _).mp h0
  have ⟨h2, h7⟩ := (Bool.and_eq_true _ _).mp h1
  have ⟨h3, h6⟩ := (Bool.and_eq_true _ _).mp h2
  have ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h3
  have ⟨h9, h10⟩ := (Bool.and_eq_true _ _).mp h4
  have ⟨h11, h12⟩ := (Bool.and_eq_true _ _).mp h9
  have ⟨h13, h14⟩ := (Bool.and_eq_true _ _).mp h11
  exact qn0 (beq_iff_eq.mp h13) (beq_iff_eq.mp h14) (q13i h12) (qi7 h10) autos (qp h5) (q13 h6) h7 (q4w (of_decide_eq_true h15) mo) kn (qq5 h8) rc nc
def q1ug := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
def q1uh := 0x387cb3e09
def q1u1 := 0xc71
abbrev q1u9 := q1uh &&& q1u1
abbrev qeu := q48 q1u1 q1ug [0,6,10,11,1]
def qlq := q47 qeu [262148,6,1053700,529414,792070]
theorem q1ou : q1u6 0 q1u1 qeu q1u9 4 := q1qk qlq
def q1u0 := 0xe79
abbrev q1ub := q1uh &&& q1u0
abbrev qgy := q48 q1u0 q1ug [0,6,9,10,11,1]
def qj6 := q47 qgy [262148,6,525828,1315844,791558,1054214]
theorem q1lh : q1u6 0 q1u0 qgy q1ub 5 := q1qk qj6
def q1ua := 0x28a28a
abbrev q1ta := q1uh &&& q1ua
abbrev qic := q48 q1ua q1ug [0,1,2,7,9,3]
def ql1 := q47 qic [1050113,1551,266767,530945,793103,1320449]
theorem q1r8 : q1u6 0 q1ua qic q1ta 5 := q1qk ql1
def q1u4 := 0xb2cb
abbrev q1tm := q1uh &&& q1u4
abbrev qfa := q48 q1u4 q1ug [0,1,6,7,9,2]
def q1tu : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1pa : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,12,13,0,0,0,0,0,0,0,6,1,7,15,6,6,6,6,6,6,6,6],rfl⟩
def q1a1 := (0x1e0d008341e0c030301e09030241e030080c0e00030000200,11)
def qla := q47 qfa [524289,6,1050113,266767,1316870,793103]
def q1ms := q7x 0xec03100a4601 0x4328a31c2028493429345c403328931c1028003f 7 3 12 3 1 3
def q1tw := qqk 3 15 0x3100c9a4328326880a081f8
def q1u5 := qgx q1u4 11 (qj7 qfa 0x3c0078c0061c3001f 0x2a855041a28853209 11) 6 q1tw
def q16h := q1fo q1u4 qfa 6 0 q1tw
def qpr (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d24503ce2432ca3481c1144302180 6 i.val)
def q6k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d24503ce2432ca3481c1144302180 6 i.val)
def qn1 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffffcdb5, 0), (0x200, 4), (0x2, 5), (0x8, 9)], [(0x2000, 4), (0x40, 5), (0x1000, 9)])],qpr,q6k)]
def q1lx := q16m qn1
set_option maxHeartbeats 0 in
theorem q1j4 : qox q1u4 q1tm 36 q1lx := q4o (by decide +kernel)
def q1nl := qfz q1u4 q1tm q1pa (q4c q1tm q1tu) 6 q16h q1lx q1ms q1a1 q1u5
def q1i7 (t : Nat) : Bool := let s := qsk qfa 6 0 t; !q5g qla s.2.2.1 || q1iw q1u4 q1tm q1pa (q4c q1tm q1tu) s || q1td 6 q16h q1lx q1ms 0 t s
set_option maxHeartbeats 0 in
theorem qeq : qs6 0 64 q1i7 = true := by decide +kernel
theorem q1jn : qdy q1u4 q1tm q1pa (q4c q1tm q1tu) qla (q1td 6 q16h q1lx q1ms 0) qfa 6 0 = true := qeq
set_option maxHeartbeats 0 in
theorem q134 : qs6 0 6 q1nl = true := by decide +kernel
theorem q177 : qs6 0 6 q1nl = true := q134
theorem q1kc : q1tq q1tu := show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q1jy : q1u6 0 q1u4 qfa q1tm 7 := q1tj q1j4 q1kc q1jn q177
def q1t9 := 0xd34d
abbrev q1t7 := q1uh &&& q1t9
abbrev qfe := q48 q1t9 q1ug [0,1,6,8,9,2]
def q1tv : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1jb : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,12,0,0,0,0,0,0,0,0,6,2,8,14,15,6,6,6,6,6,6,6],rfl⟩
def q1ip := (0x0,0)
def qiu := q47 qfe [524290,6,1050114,266767,1316870]
def q1sp := q7x 0x0 0x0 2 1 1 1 1 1
def q1tr : Nat → Nat × Nat := fun _ => (0,0)
def q1th := qgx q1t9 0 (qj7 qfe 0x0 0x0 0) 4 q1tr
def q16z := q1fo q1t9 qfe 4 0 q1tr
def q1m6 := qfz q1t9 q1t7 q1jb (q4c q1t7 q1tv) 0 q16z #[] q1sp q1ip q1th
def q11a (t : Nat) : Bool := let s := qsk qfe 4 0 t; !q5g qiu s.2.2.1 || q1iw q1t9 q1t7 q1jb (q4c q1t7 q1tv) s || q1td 0 q16z #[] q1sp 0 t s
set_option maxHeartbeats 0 in
theorem qet : qs6 0 64 q11a = true := by decide +kernel
theorem q1ma : qdy q1t9 q1t7 q1jb (q4c q1t7 q1tv) qiu (q1td 0 q16z #[] q1sp 0) qfe 4 0 = true := qet
theorem q19b : qs6 0 0 q1m6 = true := rfl
theorem q1no : q1tq q1tv := show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q1o0 : q1u6 0 q1t9 qfe q1t7 5 := q1tj (qmp (m:=q1t9) (g:=q1t7) (w:=36)) q1no q1ma q19b
def q1t5 := 0x19659
abbrev q1u8 := q1uh &&& q1t5
abbrev qg9 := q48 q1t5 q1ug [0,1,6,9,10,2]
def q1tg : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1nj : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,10,12,16,0,0,0,0,0,0,6,4,15,6,6,6,6,6,6,6,6,6],rfl⟩
def q1gw := (0x78400810078300c0c03028080a078240c090780c0803030000800,12)
def qjg := q47 qg9 [524292,6,787972,266767,1053702,1316870]
def q1o5 := q7x 0xcc8e1 0x332866342010d940931c1034003f 5 2 12 2 2 2
def q1tf := qqk 3 13 0xca182083421f8
def q1ud := qgx q1t5 12 (qj7 qg9 0xf00cc003c3030f000f 0xa28445a28192192445 12) 6 q1tf
def q13l := q1fo q1t5 qg9 6 0 q1tf
def qoc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244a18e3492d03081cf144002043 6 i.val)
def q7h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244a18e3492d03081cf144002043 6 i.val)
def qnv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244c3ce3502c00c81c414624204a 6 i.val)
def q6a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244c3ce3502c00c81c414624204a 6 i.val)
def qn8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244918e34a2c30081c414f302050 6 i.val)
def q8p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244010e3432cc4081cf146282049 6 i.val)
def qqs : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffe69b6, 0), (0x201, 3), (0x400, 6), (0x40, 9)], [(0x1008, 3), (0x10000, 6), (0x8000, 9)])],qoc,q7h),([([(0xffffee9a6, 0), (0x10, 2), (0x1000, 4), (0x8, 6), (0x1, 10)], [(0x40, 2), (0x10000, 4), (0x200, 6), (0x400, 10)])],qnv,q6a),([([(0xffffe69a6, 0), (0x410, 2), (0x208, 7), (0x41, 9)], [(0x1000, 9), (0x8000, 11), (0x10000, 16)])],qn8,q8p)]
def q1rp := q16m qqs
set_option maxHeartbeats 0 in
theorem q1mi : qox q1t5 q1u8 36 q1rp := q4o (by decide +kernel)
def q1sw := qfz q1t5 q1u8 q1nj (q4c q1u8 q1tg) 4 q13l q1rp q1o5 q1gw q1ud
def q12m (t : Nat) : Bool := let s := qsk qg9 6 0 t; !q5g qjg s.2.2.1 || q1iw q1t5 q1u8 q1nj (q4c q1u8 q1tg) s || q1td 4 q13l q1rp q1o5 0 t s
set_option maxHeartbeats 0 in
theorem qf9 : qs6 0 64 q12m = true := by decide +kernel
theorem q1qj : qdy q1t5 q1u8 q1nj (q4c q1u8 q1tg) qjg (q1td 4 q13l q1rp q1o5 0) qg9 6 0 = true := qf9
set_option maxHeartbeats 0 in
theorem q18i : qs6 0 4 q1sw = true := by decide +kernel
theorem q199 : qs6 0 4 q1sw = true := q18i
theorem q1rs : q1tq q1tg := show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q1n7 : q1u6 0 q1t5 qg9 q1u8 7 := q1tj q1mi q1rs q1qj q199
def q1u7 := 0x2aaaa
abbrev q1ty := q1uh &&& q1u7
abbrev qfm := q48 q1u7 q1ug [0,1,7,9,11,2]
def q1uc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d240e3cc3512880c60451022401cb 6 i.val)
theorem q1py : q1u6 0 q1u7 qfm q1ty 7 := q1uj q1uc q1jy
def q1tz := 0x31c71
abbrev q1ti := q1uh &&& q1tz
abbrev qin := q48 q1tz q1ug [0,1,6,10,11,2]
def qk4 := q47 qin [524292,6,267268,791558,1054214,1316870]
theorem q1ru : q1u6 0 q1tz qin q1ti 5 := q1qk qk4
def q1ts := 0x2c02cb
abbrev q1tt := q1uh &&& q1ts
abbrev qg5 := q48 q1ts q1ug [0,1,6,7,9,3]
def q1te : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1oo : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,19,0,0,0,0,0,0,0,0,6,1,7,18,21,6,6,6,6,6,6,6],rfl⟩
def q11d := (0x0,0)
def qk5 := q47 qg5 [524289,6,1050113,266773,1320449,796178]
def q1q7 := q7x 0x0 0x0 2 1 1 1 1 1
def q1tp : Nat → Nat × Nat := fun _ => (0,0)
def q1u2 := qgx q1ts 0 (qj7 qg5 0x0 0x0 0) 5 q1tp
def q16e := q1fo q1ts qg5 5 0 q1tp
def q1rz := qfz q1ts q1tt q1oo (q4c q1tt q1te) 0 q16e #[] q1q7 q11d q1u2
def q10o (t : Nat) : Bool := let s := qsk qg5 5 0 t; !q5g qk5 s.2.2.1 || q1iw q1ts q1tt q1oo (q4c q1tt q1te) s || q1td 0 q16e #[] q1q7 0 t s
set_option maxHeartbeats 0 in
theorem qge : qs6 0 64 q10o = true := by decide +kernel
theorem q1qg : qdy q1ts q1tt q1oo (q4c q1tt q1te) qk5 (q1td 0 q16e #[] q1q7 0) qg5 5 0 = true := qge
theorem q1bw : qs6 0 0 q1rz = true := rfl
theorem q1s0 : q1tq q1te := show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q1kj : q1u6 0 q1ts qg5 q1tt 6 := q1tj (qmp (m:=q1ts) (g:=q1tt) (w:=36)) q1s0 q1qg q1bw
def q1t8 := 0x2cb00b
abbrev q1t6 := q1uh &&& q1t8
abbrev qfy := q48 q1t8 q1ug [0,2,6,7,9,3]
def q1tn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d651140e2ca0494cd2070c654f14400248c 6 i.val)
theorem q1m2 : q1u6 0 q1t8 qfy q1t6 7 := q1uj q1tn q1jy
def q1k6 := 0x4c04d3
abbrev q1j7 := q1uh &&& q1k6
abbrev qdw := q48 q1k6 q1ug [0,1,6,7,10,3]
def q1n8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d54940064503ce34c2c94c804714358210a 6 i.val)
theorem q12f : q1u6 0 q1k6 qdw q1j7 6 := q1uj q1n8 q1kj
def q1k4 := 0x68069a
abbrev q1qq := q1uh &&& q1k4
abbrev qdk := q48 q1k4 q1ug [0,1,7,9,10,3]
def q1rd := (0,q1k4,qdk,7,q1qq)
def q1ls (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d449140f38d54c4d62c80c60441422401ca 6 i.val)
theorem q1hr : q1u6 0 q1k4 qdk q1qq 7 := q1uj q1ls q1jy
def q1mf := 0xb2c000b
abbrev q1lq := q1uh &&& q1mf
abbrev qab := q48 q1mf q1ug [0,3,6,7,9,4]
def q1o9 := (0,q1mf,qab,7,q1lq)
def q1sa (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6975944503ce34c2ca0494d92070c655b144002498 6 i.val)
theorem q1i6 : q1u6 0 q1mf qab q1lq 7 := q1uj q1sa q1jy
def q1ot := 0xd00034d
abbrev q1ri := q1uh &&& q1ot
abbrev qcp := q48 q1ot q1ug [0,1,6,8,9,4]
def q1rt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c65759551349140f38d6cc6982ca2472061440c1080 6 i.val)
theorem q13d : q1u6 0 q1ot qcp q1ri 7 := q1uj q1rt q1jy
def q1p1 := 0xe00e380
abbrev q1m5 := q1uh &&& q1p1
abbrev qd5 := q48 q1p1 q1ug [1,2,7,8,9,4]
def q1qx (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6175955136d224f45030b28614468320e0816401cd 6 i.val)
theorem q19j : q1u6 0 q1p1 qd5 q1m5 6 := q1uj q1qx q1kj
def q1k5 := 0x134c0013
abbrev q1rj := q1uh &&& q1k5
abbrev qcc := q48 q1k5 q1ug [0,3,6,7,10,4]
def q1ox (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75b6975544503ce34c2ca489593207006101143602719 6 i.val)
theorem q18d : q1u6 0 q1k5 qcc q1rj 7 := q1uj q1ox q1jy
def q1p8 := 0x134c04c0
abbrev q1jf := q1uh &&& q1p8
abbrev qdh := q48 q1p8 q1ug [1,3,6,7,10,4]
def q1ok := (0,q1p8,qdh,7,q1jf)
def q1os (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75b6975544503ce34c2c9708619144283187081580493 6 i.val)
theorem q18c : q1u6 0 q1p8 qdh q1jf 7 := q1uj q1os q1jy
def q1mr := 0x19000659
abbrev q1kg := q1uh &&& q1mr
abbrev qcn := q48 q1mr q1ug [0,1,6,9,10,4]
def q1kp := (0,q1mr,qcn,7,q1kg)
def q1ly (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75a65759551349140f38d18c2892c860771b142001103 6 i.val)
theorem q18l : q1u6 0 q1mr qcn q1kg 7 := q1uj q1ly q1jy
def q1lt := 0x1c01c700
abbrev q1so := q1uh &&& q1lt
abbrev qa3 := q48 q1lt q1ug [1,2,8,9,10,4]
def q1jo (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75961759551371269b44d30b1c614440338f081280209 6 i.val)
theorem q1in : q1u6 0 q1lt qa3 q1so 6 := q1uj q1jo q1kj
def q1j2 := 0x34d00000d
abbrev q1nc := q1uh &&& q1j2
abbrev qdb := q48 q1j2 q1ug [0,4,6,8,9,5]
def q1ml (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e27dd7195d65544d24503ce34c2e078a26121a60719b142004043 6 i.val)
theorem q14j : q1u6 0 q1j2 qdb q1nc 7 := q1uj q1ml q1n7
def q1se := 0xf3cf
abbrev q1s6 := q1uh &&& q1se
abbrev qai := q48 q1se q1ug [0,1,6,7,8,9,2]
def qia := q47 qai [524289,6,1312257,266767,1579014,793102]
theorem q131 : q1u6 0 q1se qai q1s6 7 := q1qm qia q1jy
def q1rg := 0x1d75d
abbrev q1jt := q1uh &&& q1rg
abbrev qa8 := q48 q1rg q1ug [0,1,6,8,9,10,2]
def qgc := q47 qa8 [524290,6,1050114,266767,1315846,1579014]
theorem q15z : q1u6 0 q1rg qa8 q1jt 7 := q1qm qgc q1n7
def q1ka := 0x2cb2cb
abbrev q1mg := q1uh &&& q1ka
abbrev qaa := q48 q1ka q1ug [0,1,2,6,7,9,3]
def qij := q47 qaa [786433,6,1312257,266767,530438,1055247,1582593]
theorem q198 : q1u6 0 q1ka qaa q1mg 8 := q1qm qij q1jy
def q1og := 0x4d34d3
abbrev q1j5 := q1uh &&& q1og
abbrev qde := q48 q1og q1ug [0,1,2,6,7,10,3]
def qhc := q47 qde [786433,6,267268,1315846,530438,1582593,1058322]
theorem q18g : q1u6 0 q1og qde q1j5 7 := q1qm qhc q12f
def q1om := 0x69a69a
abbrev q1r1 := q1uh &&& q1om
abbrev qe4 := q48 q1om q1ug [0,1,2,7,9,10,3]
def qhb := q47 qe4 [1050113,1551,266767,1315847,530945,793103,1582593]
theorem q1h9 : q1u6 0 q1om qe4 q1r1 8 := q1qm qhb q1hr
def q1nm := 0xe00e38e
abbrev q1oj := q1uh &&& q1nm
abbrev qba := q48 q1nm q1ug [0,1,2,7,8,9,4]
def qgz := q47 qba [1312257,1551,266767,530945,793102,1585665,1061915]
theorem q1aa : q1u6 0 q1nm qba q1oj 7 := q1qm qgz q19j
def q1ry := 0x134d3013
abbrev q1t2 := q1uh &&& q1ry
abbrev qci := q48 q1ry q1ug [0,2,3,6,7,10,4]
def qhw := q47 qci [786433,18,268306,534017,1058322,1322002,1585170]
theorem q1hv : q1u6 0 q1ry qci q1t2 8 := q1qm qhw q18d
def q1o2 := 0x1c01c71c
abbrev q1jd := q1uh &&& q1o2
abbrev qcl := q48 q1o2 q1ug [0,1,2,8,9,10,4]
def qgm := q47 qcl [1050114,1551,266767,1315848,532484,1586178,799771]
theorem q11l : q1u6 0 q1o2 qcl q1jd 7 := q1qm qgm q1in
def q1oq := 0x5d7017000
abbrev q1sv := q1uh &&& q1oq
abbrev q9r := q48 q1oq q1ug [2,4,6,7,8,10,5]
def q1n4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e175b5d655e51360c4a044f68e2df28964d2071851030a2040710 6 i.val)
theorem q124 : q1u6 0 q1oq q9r q1sv 8 := q1uj q1n4 q1hv
def q1r7 := 0xcf3000cc0
abbrev q1jj := q1uh &&& q1r7
abbrev qaf := q48 q1r7 q1ug [1,4,6,7,10,11,5]
def q1st (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8606da5d65541df65349140f38d30919e6081442e37430812a2700 6 i.val)
theorem q1d1 : q1u6 0 q1r7 qaf q1jj 7 := q1uj q1st q1aa
def q1ol := 0x6db6db
abbrev q1rl := q1uh &&& q1ol
abbrev qd3 := q48 q1ol q1ug [0,1,2,6,7,9,10,3]
def qgp := q47 qd3 [786433,6,1312257,266767,1577990,530438,1055247,1844737]
theorem q19v : q1u6 0 q1ol qd3 q1rl 9 := q1qm qgp q1jy
def q1j0 := 0x79e79e
abbrev q1lf := q1uh &&& q1j0
abbrev qds := q48 q1j0 q1ug [0,1,2,7,8,9,10,3]
def qek := q47 qds [1312257,1551,266767,1577991,530945,793102,1844737]
theorem q1c5 : q1u6 0 q1j0 qds q1lf 8 := q1qm qek q1hr
def q1rk := 0xf3c03cf
abbrev q1of := q1uh &&& q1rk
abbrev qbl := q48 q1rk q1ug [0,1,3,6,7,8,9,4]
def qgb := q47 qbl [786433,6,1574401,266773,534017,1058322,1847302,1324059]
theorem q1ew : q1u6 0 q1rk qbl q1of 9 := q1qm qgb q1i6
def q1pn := 0x1b6c06db
abbrev q1sn := q1uh &&& q1pn
abbrev qb1 := q48 q1pn q1ug [0,1,3,6,7,9,10,4]
def q1pe : List (Nat × Nat × List Nat × Nat × Nat) := [q1o9,q1rd,q1ok,q1kp]
def q14n : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,19,3,9,10,22,24,25,0,0,0,0,6,18,1,7,21,4,27,28,6,6,6,6],rfl⟩
def qrr := (0x38190d8640e190206402190e06036180a86024180e05836160a85824160205824130384c380a03828080a0a82424090302436030a80c08030080c0e00030000200,29)
def qil := q47 qb1 [786433,6,1312257,266773,1577990,534017,1058322,1847302]
def q1h4 := q7x 0x931801 0xf3130633410c71b258ebd62a640898a12334c8ca0a04c080d000ff 8 4 13 2 3 4
def q1t0 := qqk 3 13 0xcd163883427f8
def q1kd := qgx q1pn 29 (qj7 qb1 0xff80000003e700000007f1f0060000780003803f80000003f00000007f 0xc6608204a2250410cc04c0500280d008a0c100cd0c80800510c3008419 29) 9 q1t0
def qzk := q1fo q1pn qb1 9 0 q1t0
def qke (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de74719a2895d34945954503ce34c2d960871b141002103 6 i.val)
def q43 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de74719a2895d34945954503ce34c2d960871b141002103 6 i.val)
def qkd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75255a4d65d86d465c4503ce34c2c00c80441462421ca 6 i.val)
def q4b (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75255a4d65d86d465c4503ce34c2c00c80441462421ca 6 i.val)
def qjq (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75549a5935c91942874503ce34c2c300810115b602719 6 i.val)
def q40 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de74111a0035d971461b4503ce34c2d3588495147282189 6 i.val)
def qlf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75b71a6195c31140014503ce34c2c9288187155582493 6 i.val)
def q4i (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75b71a6195c31140014503ce34c2c9288187155582493 6 i.val)
def qjm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7461da24a5c00540c44503ce34c2d86486dc1524c2556 6 i.val)
def q4a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7461da24a5c00540c44503ce34c2d86486dc1524c2556 6 i.val)
def qky (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7556da2435d67142844503ce34c2d36481c1152602180 6 i.val)
def q4u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7556da2435d67142844503ce34c2d36481c1152602180 6 i.val)
def qjv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75219a6005d31d46414503ce34c2d62887041552426c3 6 i.val)
def q41 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de74705a4d95ca11459c4503ce34c2c90c855b146002498 6 i.val)
def qkx : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfe493f924, 0), (0xc0003, 3), (0x600, 15), (0xc0, 21)], [(0x600018, 3), (0x3000000, 15), (0x18000000, 21)])],qke,q43),([([(0xfe493f924, 0), (0x400010, 2), (0x28000a, 6), (0x40001, 10)], [(0x1000040, 2), (0xa000280, 6), (0x10000400, 10)])],qkd,q4b),([([(0xfe493f924, 0), (0x400010, 3), (0x80002, 5), (0x200008, 7), (0x40401, 9), (0x80, 11), (0x200, 13), (0x40, 15)], [(0x1000000, 21), (0x8000000, 23), (0x2000000, 25), (0x10000000, 27)])],qjq,q40),([([(0xfe493f924, 0), (0x9000240, 1), (0x12, 17), (0x9, 19)], [(0x12000480, 1), (0x240000, 17), (0x480000, 19)])],qlf,q4i),([([(0xfe493f924, 0), (0x410, 14), (0x208, 16), (0x82, 20), (0x41, 22)], [(0x1040000, 14), (0x2080000, 16), (0x8200000, 20), (0x10400000, 22)])],qjm,q4a),([([(0xfecd3f9a5, 0), (0x2, 5), (0x200000, 7), (0x400, 9), (0x10, 14), (0x200, 16), (0x8, 21)], [(0x40, 5), (0x10000000, 7), (0x80000, 9), (0x40000, 14), (0x2000000, 16), (0x1000000, 21)])],qky,q4u),([([(0xfe493f924, 0), (0x1000000, 1), (0x10, 2), (0x80000, 3), (0x40000, 10), (0x80, 14), (0x2, 17), (0x40, 21), (0x1, 24)], [(0x400, 1), (0x8, 3), (0x2000200, 6), (0x400000, 12), (0x200000, 17), (0x10000000, 21), (0x8000000, 26)])],qjv,q41)]
def q1hu := q16m qkx
set_option maxHeartbeats 0 in
theorem q1hx : qox q1pn q1sn 36 q1hu := q4o (by decide +kernel)
def q17j := qfz q1pn q1sn q14n (q4c q1sn q1pe) 4 qzk q1hu q1h4 qrr q1kd
def q101 (t : Nat) : Bool := let s := qsk qb1 9 0 t; !q5g qil s.2.2.1 || q1iw q1pn q1sn q14n (q2x q1pe) s || q1td 4 qzk q1hu q1h4 0 t s
set_option maxHeartbeats 0 in
theorem qa6 : qs6 0 256 q101 = true := by decide +kernel
theorem q13t : qdy q1pn q1sn q14n (q4c q1sn q1pe) qil (q1td 4 qzk q1hu q1h4 0) qb1 9 0 = true := ql (fun _ => qb (by decide +kernel)) qa6
set_option maxHeartbeats 0 in
theorem qt2 : qs6 0 4 q17j = true := by decide +kernel
theorem qrp : qs6 0 4 q17j = true := qt2
theorem q18b : q1tq q1pe := qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) q18l) q18c) q1hr) q1i6
set_option maxHeartbeats 0 in
theorem q125 : q1u6 0 q1pn qb1 q1sn 10 := q1tj q1hx q18b q13t qrp
def q1ps := 0x1b6db01b
abbrev q1je := q1uh &&& q1ps
abbrev q9y := q48 q1ps q1ug [0,2,3,6,7,9,10,4]
def qea := q47 q9y [786433,18,1312257,268306,1055247,1581071,534017,1847314]
theorem q1a6 : q1u6 0 q1ps q9y q1je 9 := q1qm qea q1m2
def q1l8 := 0x1d74075d
abbrev q1mp := q1uh &&& q1l8
abbrev qc5 := q48 q1l8 q1ug [0,1,3,6,8,9,10,4]
def qgs := q47 qc5 [786434,6,1312258,266773,1577990,535556,1847302,1061915]
theorem q11f : q1u6 0 q1l8 qc5 q1mp 9 := q1qm qgs q13d
def q1su := 0x33cf3cc0
abbrev q1nf := q1uh &&& q1su
abbrev qce := q48 q1su q1ug [1,2,3,6,7,10,11,4]
def qf5 := q47 qce [1315846,5148,1578502,268294,534023,1058322,1847302,798748]
theorem q17u : q1u6 0 q1su qce q1nf 9 := q1qm qf5 q18c
def q1qh := 0x5d75d7000
abbrev q1re := q1uh &&& q1qh
abbrev qbk := q48 q1qh q1ug [2,3,4,6,7,8,10,5]
def qex := q47 qbk [792590,6162,1055246,1581070,273436,536594,1324060,1851406]
theorem q1ef : q1u6 0 q1qh qbk q1re 9 := q1qm qex q124
def q1o3 := 0x75d74001d
abbrev q1pi := q1uh &&& q1o3
abbrev qbu := q48 q1o3 q1ug [0,3,4,6,8,9,10,5]
def qfn := q47 qbu [786434,18,1312258,273412,1584146,536594,1061915,1851394]
theorem q1ao : q1u6 0 q1o3 qbu q1pi 9 := q1qm qfn q14j
def q1kz := 0xcf3000cf3
abbrev q1jv := q1uh &&& q1kz
abbrev qaz := q48 q1kz q1ug [0,1,4,6,7,10,11,5]
def qfj := q47 qaz [786433,6,267268,1315846,1578502,536582,1061404,1850881]
theorem q170 : q1u6 0 q1kz qaz q1jv 8 := q1qm qfj q1d1
def q1ra := 0x6db6db01b
abbrev q1p7 := q1uh &&& q1ra
abbrev qck := q48 q1ra q1ug [0,2,3,4,6,7,9,10,5]
def qgv := q47 qck [1048577,18,1574401,268306,1317391,1843215,534017,798738,2113025]
theorem q11w : q1u6 0 q1ra qck q1p7 10 := q1qm qgv q1m2
def q1q5 := 0xf7df4003d
abbrev q1kl := q1uh &&& q1q5
abbrev qas := q48 q1q5 q1ug [0,3,4,6,8,9,10,11,5]
def qee := q47 qas [786434,18,1312258,273412,1584146,1846802,536594,1061915,2113538]
theorem q1hk : q1u6 0 q1q5 qas q1kl 10 := q1qm qee q14j
def q1p6 := 0x3befbefb
abbrev q1pb := q1uh &&& q1p6
abbrev qc7 := q48 q1p6 q1ug [0,1,2,3,6,7,9,10,11,4]
def qgi := q47 qc7 [1048577,6,1574401,266767,1840134,2102790,530438,1317391,796161,2371590]
theorem q17r : q1u6 0 q1p6 qc7 q1pb 12 := q1qm qgi q125
def q1m0 := 0x3df7df7d
abbrev q1j6 := q1uh &&& q1m0
abbrev qbf := q48 q1m0 q1ug [0,1,2,3,6,8,9,10,11,4]
def qgg := q47 qbf [1048578,6,1574402,266767,1840134,2102790,530438,797700,2371590,1324059]
theorem q12v : q1u6 0 q1m0 qbf q1j6 11 := q1qm qgg q1n7
def q1lu := 0xdf7df7dc0
abbrev q1oc := q1uh &&& q1lu
abbrev qdn := q48 q1lu q1ug [1,2,3,4,6,7,8,10,11,5]
def qfp := q47 qdn [1840134,5148,2102790,268294,1054734,1317390,534023,798726,1586204,2375175]
theorem q1il : q1u6 0 q1lu qdn q1oc 11 := q1qm qfp q18c
def q1ob := 0xefbec0efb
abbrev q1r4 := q1uh &&& q1ob
abbrev qdx := q48 q1ob q1ug [0,1,3,4,6,7,9,10,11,5]
def qg1 := q47 qdx [1048577,6,1574401,266773,1840134,2102790,534017,1320466,798726,2375169]
theorem q1ct : q1u6 0 q1ob qdx q1r4 12 := q1qm qg1 q125
def q1mz := 0xf7df40f7d
abbrev q1rb := q1uh &&& q1mz
abbrev qe2 := q48 q1mz q1ug [0,1,3,4,6,8,9,10,11,5]
def qho := q47 qe2 [1048578,6,1574402,266773,1840134,2102790,535556,798726,1324059,2375682]
theorem q1fu : q1u6 0 q1mz qe2 q1rb 11 := q1qm qho q13d
def q1nv := 0xfbe03efbe
abbrev q1l0 := q1uh &&& q1nv
abbrev qcw := q48 q1nv q1ug [0,1,2,4,7,8,9,10,11,5]
def qhj := q47 qcw [1574401,1551,266767,1840135,2102791,530945,1055246,799233,1324059,2375169]
theorem q14i : q1u6 0 q1nv qcw q1l0 11 := q1qm qhj q1py
def q1m9 := 0x7df7df7df
abbrev q1kq := q1uh &&& q1m9
abbrev q9x := q48 q1m9 q1ug [0,1,2,3,4,6,7,8,9,10,5]
def qgq := q47 q9x [1310721,6,2098689,266767,2364422,530438,1579534,796161,1060870,1848347,2637313]
theorem q1bh : q1u6 0 q1m9 q9x q1kq 13 := q1qm qgq q125
def q1pu := 0xfffffffff
abbrev q1nd := q1uh &&& q1pu
abbrev qc3 := q48 q1pu q1ug [0,1,2,3,4,6,7,8,9,10,11,5]
def qeo := q47 qc3 [1310721,6,2098689,266767,2364422,2627078,530438,1579534,796161,1060870,1848347,2899457]
theorem q17g : q1u6 0 q1pu qc3 q1nd 14 := q1qm qeo q125
def q1rm := 0xc71
abbrev q1pp := q1uh &&& q1rm
abbrev qd8 := q48 q1rm q1ug [0,6,10,11,1]
def q1op := (1,q1rm,qd8,4,q1pp)
def q1rh : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1dd : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,10,11,0,0,0,0,0,0,0,0,0,4,5,6,4,4,4,4,4,4,4,4,4],rfl⟩
def qxx := (0x302c0a0b030000a00,4)
def qhx := q47 qd8 []
def q14y := q7x 0x2 0x1903 4 2 5 1 1 2
def q1nz := qqk 2 7 0x240c
def q1lk := qgx q1rm 4 (qj7 qd8 0xcc033 0xa50a5 4) 3 q1nz
def qrs := q1fo q1rm qd8 3 1 q1nz
def q14l := qfz q1rm q1pp q1dd (q4c q1pp q1rh) 2 qrs #[] q14y qxx q1lk
def qtz (t : Nat) : Bool := let s := qsk qd8 3 1 t; !q5g qhx s.2.2.1 || q1iw q1rm q1pp q1dd (q4c q1pp q1rh) s || q1td 2 qrs #[] q14y 0 t s
set_option maxHeartbeats 0 in
theorem qd1 : qs6 0 32 qtz = true := by decide +kernel
theorem q12d : qdy q1rm q1pp q1dd (q4c q1pp q1rh) qhx (q1td 2 qrs #[] q14y 0) qd8 3 1 = true := qd1
set_option maxHeartbeats 0 in
theorem qyk : qs6 0 2 q14l = true := by decide +kernel
theorem qzc : qs6 0 2 q14l = true := qyk
theorem q15b : q1tq q1rh := show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q1b7 : q1u6 1 q1rm qd8 q1pp 4 := q1tx (qmp (m:=q1rm) (g:=q1pp) (w:=36)) q1ou q15b q12d qzc
def q1mt := 0xa28a
abbrev q1l3 := q1uh &&& q1mt
abbrev qap := q48 q1mt q1ug [0,1,7,9,2]
def q1na := (1,q1mt,qap,4,q1l3)
def q1sx (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d245038c2ca24320614f1c110200d 6 i.val)
theorem q15d : q1u6 1 q1mt qap q1l3 4 := q1uj q1sx q1b7
def q1mh := 0x38038
abbrev q1qs := q1uh &&& q1mh
abbrev qc2 := q48 q1mh q1ug [0,9,10,11,2]
def q1s1 := (1,q1mh,qc2,4,q1qs)
def q1lv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d238d30b28945020718f144081003 6 i.val)
theorem q12s : q1u6 1 q1mh qc2 q1qs 4 := q1uj q1lv q1b7
def q1n5 := 0x28a00a
abbrev q1t1 := q1uh &&& q1n5
abbrev qdr := q48 q1n5 q1ug [0,2,7,9,3]
def q1q9 := (1,q1n5,qdr,4,q1t1)
def q1me (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d651245038c2ca2484cd1c614154f102003 6 i.val)
theorem q16n : q1u6 1 q1n5 qdr q1t1 4 := q1uj q1me q1b7
def q1nq := 0x2c000b
abbrev q1n6 := q1uh &&& q1nq
abbrev qaj := q48 q1nq q1ug [0,6,7,9,3]
def q1mq := (1,q1nq,qaj,4,q1n6)
def q1qc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d651140f38d30b2890c0207181552144093 6 i.val)
theorem q1ds : q1u6 1 q1nq qaj q1n6 4 := q1uj q1qc q1b7
def q1ln := 0xc40031
abbrev q1sd := q1uh &&& q1ln
abbrev qc9 := q48 q1ln q1ug [0,6,10,11,3]
def q1kb := (1,q1ln,qc9,4,q1sd)
def q1j9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585544d140f38d30b2895d62071921440c2040 6 i.val)
theorem q1ex : q1u6 1 q1ln qc9 q1sd 4 := q1uj q1j9 q1b7
def q1kx := 0xe00038
abbrev q1t3 := q1uh &&& q1kx
abbrev qb6 := q48 q1kx q1ug [0,9,10,11,3]
def q1qp := (1,q1kx,qb6,4,q1t3)
def q1pg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da65851349140f38d30b2895d6207195144081003 6 i.val)
theorem q1ib : q1u6 1 q1kx qb6 q1t3 4 := q1uj q1pg q1b7
def q1sz := 0xa00028a
abbrev q1sy := q1uh &&& q1sz
abbrev qau := q48 q1sz q1ug [0,1,7,9,4]
def q1oi := (1,q1sz,qau,4,q1sy)
def q1l9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6985d65544d24503ce34c2ca24320615b1c1102019 6 i.val)
theorem q1bu : q1u6 1 q1sz qau q1sy 4 := q1uj q1l9 q1b7
def q1ju := 0xc00030c
abbrev q1q4 := q1uh &&& q1ju
abbrev qdm := q48 q1ju q1ug [0,1,8,9,4]
def q1ku := (1,q1ju,qdm,4,q1q4)
def q1k9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6585d65544d24503ce34c2ca2431c615b20210101a 6 i.val)
theorem q10z : q1u6 1 q1ju qdm q1q4 4 := q1uj q1k9 q1b7
def q1l7 := 0xd000340
abbrev q1j8 := q1uh &&& q1l7
abbrev qbp := q48 q1l7 q1ug [1,6,8,9,4]
def q1nn := (1,q1l7,qbp,4,q1j8)
def q1k7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c65759551349140f38d30b2876981440db206081009 6 i.val)
theorem q19r : q1u6 1 q1l7 qbp q1j8 4 := q1uj q1k7 q1b7
def q1m3 := 0xe000380
abbrev q1r9 := q1uh &&& q1m3
abbrev qcx := q48 q1m3 q1ug [1,7,8,9,4]
def q1l6 := (1,q1m3,qcx,4,q1r9)
def q1qu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c61759551349140f38d30b2866991440db207081009 6 i.val)
theorem q1al : q1u6 1 q1m3 qcx q1r9 4 := q1uj q1qu q1b7
def q1rq := 0x31c40000
abbrev q1pc := q1uh &&& q1rq
abbrev qdj := q48 q1rq q1ug [3,6,10,11,4]
def q1r5 := (1,q1rq,qdj,4,q1pc)
def q1si (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6da6555134503ce34c2ca2481c65d61440d275c081018 6 i.val)
theorem q1ap : q1u6 1 q1rq qdj q1pc 4 := q1uj q1si q1b7
def q1mw := 0x34034000
abbrev q1qd := q1uh &&& q1mw
abbrev qac := q48 q1mw q1ug [2,8,10,11,4]
def q1oa := (1,q1mw,qac,4,q1qd)
def q1q0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6d961759551348f34c2ca2481c64501440ce75c08101a 6 i.val)
theorem q119 : q1u6 1 q1mw qac q1qd 4 := q1uj q1q0 q1b7
def q1iz := 0xc80000c80
abbrev q1qw := q1uh &&& q1iz
abbrev qbx := q48 q1iz q1ug [1,7,10,11,5]
def q1lb := (1,q1iz,qbx,4,q1qw)
def q1pm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x86079d71b69961759551349140f38d3092062ca1440c78e208101f 6 i.val)
theorem q1hf : q1u6 1 q1iz qbx q1qw 4 := q1uj q1pm q1b7
def q1kr := 0xe00038000
abbrev q1m7 := q1uh &&& q1kr
abbrev qb9 := q48 q1kr q1ug [2,9,10,11,5]
def q1pt := (1,q1kr,qb9,4,q1m7)
def q1p2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x81f79d71b69961759551348e34c2ca2481c64501440cf8e2081021 6 i.val)
theorem q1h6 : q1u6 1 q1kr qb9 q1m7 4 := q1uj q1p2 q1b7
def q1r2 := 0xe00e00000
abbrev q1kk := q1uh &&& q1r2
abbrev qe6 := q48 q1r2 q1ug [3,9,10,11,5]
def q1s5 := (1,q1r2,qe6,4,q1kk)
def q1n0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x81f79d71b6996144d24503ce34c2ca2481c65d61440d58e2081021 6 i.val)
theorem q144 : q1u6 1 q1r2 qe6 q1kk 4 := q1uj q1n0 q1b7
def q1rr := 0xe79
abbrev q1r6 := q1uh &&& q1rr
abbrev qcj := q48 q1rr q1ug [0,6,9,10,11,1]
def q1pl := (1,q1rr,qcj,5,q1r6)
def q1qb : List (Nat × Nat × List Nat × Nat × Nat) := [q1op]
def q1c6 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,10,11,0,0,0,0,0,0,0,4,5,6,4,4,4,4,4,4,4,4,4],rfl⟩
def qu6 := (0x0,0)
def qfu := q47 qcj []
def q1g6 := q7x 0x0 0x0 2 1 1 1 1 1
def q1np : Nat → Nat × Nat := fun _ => (0,0)
def q1sb := qgx q1rr 0 (qj7 qcj 0x0 0x0 0) 4 q1np
def quz := q1fo q1rr qcj 4 1 q1np
def q157 := qfz q1rr q1r6 q1c6 (q4c q1r6 q1qb) 0 quz #[] q1g6 qu6 q1sb
def quj (t : Nat) : Bool := let s := qsk qcj 4 1 t; !q5g qfu s.2.2.1 || q1iw q1rr q1r6 q1c6 (q2x q1qb) s || q1td 0 quz #[] q1g6 0 t s
set_option maxHeartbeats 0 in
theorem qbh : qs6 0 64 quj = true := by decide +kernel
theorem q19u : qdy q1rr q1r6 q1c6 (q4c q1r6 q1qb) qfu (q1td 0 quz #[] q1g6 0) qcj 4 1 = true := ql (fun _ => qb (by decide +kernel)) qbh
theorem qvo : qs6 0 0 q157 = true := rfl
theorem q1e6 : q1tq q1qb := qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) q1b7
set_option maxHeartbeats 0 in
theorem q18f : q1u6 1 q1rr qcj q1r6 5 := q1tx (qmp (m:=q1rr) (g:=q1r6) (w:=36)) q1lh q1e6 q19u qvo
def q1oh := 0x28a28a
abbrev q1q8 := q1uh &&& q1oh
abbrev qbq := q48 q1oh q1ug [0,1,2,7,9,3]
def q1oz := (1,q1oh,qbq,5,q1q8)
def q1rv : List (Nat × Nat × List Nat × Nat × Nat) := [q1na,q1q9]
def q1ep : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[13,3,9,19,13,13,13,13,13,13,13,13,1,7,15,21,1,1,1,1,1,1,1,1],rfl⟩
def qws := (0x0,0)
def qhf := q47 qbq []
def q1bz := q7x 0x0 0x0 2 1 1 1 1 1
def q1ny : Nat → Nat × Nat := fun _ => (0,0)
def q1iy := qgx q1oh 0 (qj7 qbq 0x0 0x0 0) 4 q1ny
def qwv := q1fo q1oh qbq 4 1 q1ny
def q19a := qfz q1oh q1q8 q1ep (q4c q1q8 q1rv) 0 qwv #[] q1bz qws q1iy
def qwt (t : Nat) : Bool := let s := qsk qbq 4 1 t; !q5g qhf s.2.2.1 || q1iw q1oh q1q8 q1ep (q2x q1rv) s || q1td 0 qwv #[] q1bz 0 t s
set_option maxHeartbeats 0 in
theorem qag : qs6 0 64 qwt = true := by decide +kernel
theorem q1ay : qdy q1oh q1q8 q1ep (q4c q1q8 q1rv) qhf (q1td 0 qwv #[] q1bz 0) qbq 4 1 = true := ql (fun _ => qb (by decide +kernel)) qag
theorem qyt : qs6 0 0 q19a = true := rfl
theorem q19z : q1tq q1rv := qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) q16n) q15d
set_option maxHeartbeats 0 in
theorem q1by : q1u6 1 q1oh qbq q1q8 5 := q1tx (qmp (m:=q1oh) (g:=q1q8) (w:=36)) q1r8 q19z q1ay qyt
def q1jc := 0x618618
abbrev q1kn := q1uh &&& q1jc
abbrev qdd := q48 q1jc q1ug [0,1,2,9,10,3]
def q1k0 := (1,q1jc,qdd,5,q1kn)
def q1qr (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d44d244e34c2c81c659028508454f241003 6 i.val)
theorem q1dh : q1u6 1 q1jc qdd q1kn 5 := q1uj q1qr q18f
def q1pk := 0x6c001b
abbrev q1sk := q1uh &&& q1pk
abbrev qc4 := q48 q1pk q1ug [0,6,7,9,10,3]
def q1or := (1,q1pk,qc4,5,q1sk)
def q1p4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d45510d03ce48d00c2ca5891081c64c5042 6 i.val)
theorem q18n : q1u6 1 q1pk qc4 q1sk 5 := q1uj q1p4 q1by
def q1q6 := 0xa28028a
abbrev q1s2 := q1uh &&& q1q6
abbrev qal := q48 q1q6 q1ug [0,1,3,7,9,4]
def q1px := (1,q1q6,qal,5,q1s2)
def q1lp (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6985d65126d16503ce54d4cc2ca2481c61440c2040 6 i.val)
theorem q16u : q1u6 1 q1q6 qal q1s2 5 := q1uj q1lp q1by
def q1nt := 0xf00000f
abbrev q1ko := q1uh &&& q1nt
abbrev qbw := q48 q1nt q1ug [0,6,7,8,9,4]
def q1ns := (1,q1nt,qbw,5,q1ko)
def q1nw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c5d65544d24503ce34c2ca24869960719b081005103 6 i.val)
theorem q1gn : q1u6 1 q1nt qbw q1ko 5 := q1uj q1nw q18f
def q1qt := 0x33000cc0
abbrev q1qe := q1uh &&& q1qt
abbrev qe0 := q48 q1qt q1ug [1,6,7,10,11,4]
def q1nk := (1,q1qt,qe0,5,q1qe)
def q1ky (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6da5d65544d27512d03ce70d28c2486451c40c2601180 6 i.val)
theorem q17v : q1u6 1 q1qt qe0 q1qe 5 := q1uj q1ky q1by
def q1la := 0xc30c0003
abbrev q1ll := q1uh &&& q1la
abbrev qav := q48 q1la q1ug [0,3,4,6,7,5]
def q1qi := (1,q1la,qav,5,q1ll)
def q1s4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e286075c6da5d65544503ce34c2ca2481c67d3645101792603080 6 i.val)
theorem q120 : q1u6 1 q1la qav q1ll 5 := q1uj q1s4 q18f
def q1my := 0x249000249
abbrev q1mu := q1uh &&& q1my
abbrev qa0 := q48 q1my q1ug [0,1,4,6,9,5]
def q1ki := (1,q1my,qa0,5,q1mu)
def q1m1 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e281f75c6995d65544d24503ce34c2ca2078490c511b786002058 6 i.val)
theorem q18o : q1u6 1 q1my qa0 q1mu 5 := q1uj q1m1 q18f
def q1o1 := 0x514514000
abbrev q1jl := q1uh &&& q1o1
abbrev qb7 := q48 q1o1 q1ug [2,3,4,8,10,5]
def q1ks := (1,q1o1,qb7,5,q1jl)
def q1rc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e17de75b6585d54d244f88d80c2ca7096881c65855040c2401380 6 i.val)
theorem q187 : q1u6 1 q1o1 qb7 q1jl 5 := q1uj q1rc q1by
def q1pz := 0xf00000f00
abbrev q1n9 := q1uh &&& q1pz
abbrev qbc := q48 q1pz q1ug [1,8,9,10,11,5]
def q1km := (1,q1pz,qbc,5,q1n9)
def q1ne (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x7de75c6da6585d65544d24503ce34c1c61442ca2430888e2841020 6 i.val)
theorem q14v : q1u6 1 q1pz qbc q1n9 5 := q1uj q1ne q18f
def q1nx := 0xb2cb
abbrev q1o6 := q1uh &&& q1nx
abbrev qb3 := q48 q1nx q1ug [0,1,6,7,9,2]
def q1qf := (1,q1nx,qb3,6,q1o6)
def q1le : List (Nat × Nat × List Nat × Nat × Nat) := [q1na]
def q150 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,12,13,0,0,0,0,0,0,0,6,1,7,15,6,6,6,6,6,6,6,6],rfl⟩
def qso := (0x78340e0d008341e0c030301e09038240c090780c0203030000200,12)
def qeh := q47 qb3 []
def q185 := q7x 0xb100a1000000009109 0x40206ca020e1c3aa87250d881acc2e905a306c40b800f 8 4 10 4 1 4
def q1sq := qqk 4 14 0x1080e832860d8035006c017007040f0
def q1n3 := qgx q1nx 12 (qj7 qb3 0xf8007ce0018307000f 0x9489486250924b2205 12) 5 q1sq
def qye := q1fo q1nx qb3 5 1 q1sq
def qlm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d24503ce2432ca3481c1144302180 6 i.val)
def q4y (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d24503ce2432ca3481c1144302180 6 i.val)
def qli : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffffcdb5, 0), (0x200, 4), (0x2, 5), (0x8, 9)], [(0x2000, 4), (0x40, 5), (0x1000, 9)])],qlm,q4y)]
def q17l := q16m qli
set_option maxHeartbeats 0 in
theorem q1dq : qox q1nx q1o6 36 q17l := q4o (by decide +kernel)
def q17b := qfz q1nx q1o6 q150 (q4c q1o6 q1le) 9 qye q17l q185 qso q1n3
def qtq (t : Nat) : Bool := let s := qsk qb3 5 1 t; !q5g qeh s.2.2.1 || q1iw q1nx q1o6 q150 (q2x q1le) s || q1td 9 qye q17l q185 0 t s
set_option maxHeartbeats 0 in
theorem qd9 : qs6 0 64 qtq = true := by decide +kernel
theorem q1d7 : qdy q1nx q1o6 q150 (q4c q1o6 q1le) qeh (q1td 9 qye q17l q185 0) qb3 5 1 = true := ql (fun _ => qb (by decide +kernel)) qd9
set_option maxHeartbeats 0 in
theorem qxo : qs6 0 9 q17b = true := by decide +kernel
theorem qrk : qs6 0 9 q17b = true := qxo
theorem q12n : q1tq q1le := qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) q15d
set_option maxHeartbeats 0 in
theorem q1eh : q1u6 1 q1nx qb3 q1o6 6 := q1tx q1dq q1jy q12n q1d7 qrk
def q1qv := 0xd34d
abbrev q1mk := q1uh &&& q1qv
abbrev qa7 := q48 q1qv q1ug [0,1,6,8,9,2]
def q1l1 := (1,q1qv,qa7,5,q1mk)
def q1nh : List (Nat × Nat × List Nat × Nat × Nat) := []
def q1co : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,12,0,0,0,0,0,0,0,0,6,2,8,14,15,6,6,6,6,6,6,6],rfl⟩
def qsf := (0x78301c0c0303010090780c0c00,6)
def qg4 := q47 qa7 []
def q17n := q7x 0x1 0x36 2 1 6 1 1 1
def q1lg := qqk 1 7 0x6c
def q1ss := qgx q1qv 6 (qj7 qa7 0xe06039103 0xca2509340 6) 4 q1lg
def qyp := q1fo q1qv qa7 4 1 q1lg
def q11m := qfz q1qv q1mk q1co (q4c q1mk q1nh) 1 qyp #[] q17n qsf q1ss
def qtn (t : Nat) : Bool := let s := qsk qa7 4 1 t; !q5g qg4 s.2.2.1 || q1iw q1qv q1mk q1co (q4c q1mk q1nh) s || q1td 1 qyp #[] q17n 0 t s
set_option maxHeartbeats 0 in
theorem qad : qs6 0 64 qtn = true := by decide +kernel
theorem q16p : qdy q1qv q1mk q1co (q4c q1mk q1nh) qg4 (q1td 1 qyp #[] q17n 0) qa7 4 1 = true := qad
set_option maxHeartbeats 0 in
theorem qwj : qs6 0 1 q11m = true := by decide +kernel
theorem qxt : qs6 0 1 q11m = true := qwj
theorem q14w : q1tq q1nh := show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q1ee : q1u6 1 q1qv qa7 q1mk 5 := q1tx (qmp (m:=q1qv) (g:=q1mk) (w:=36)) q1o0 q14w q16p qxt
def q1lm := 0x19659
abbrev q1mn := q1uh &&& q1lm
abbrev qcd := q48 q1lm q1ug [0,1,6,9,10,2]
def q1lc := (1,q1lm,qcd,6,q1mn)
def q1jg : List (Nat × Nat × List Nat × Nat × Nat) := []
def q16w : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,10,12,16,0,0,0,0,0,0,6,4,15,6,6,6,6,6,6,6,6,6],rfl⟩
def qt1 := (0x1e10020401e0c030300c0a020281e09030241e030200c0800,11)
def qh9 := q47 qcd []
def q17z := q7x 0xb1920009 0x1838aca040e603a287340d981ac42e205a806c20b800f 8 4 10 2 3 4
def q1ke := qqk 3 8 0xe3e2b878
def q1pq := qgx q1lm 11 (qj7 qcd 0x3c066003c6043c007 0x28a223a2832064223 11) 5 q1ke
def qtv := q1fo q1lm qcd 5 1 q1ke
def qkt (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244a18e3492d03081cf144002043 6 i.val)
def q42 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244a18e3492d03081cf144002043 6 i.val)
def qle (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244c3ce3502c00c81c414624204a 6 i.val)
def q53 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244c3ce3502c00c81c414624204a 6 i.val)
def qld (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244918e34a2c30081c414f302050 6 i.val)
def q52 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244010e3432cc4081cf146282049 6 i.val)
def ql9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d245010e34a2cc0081c614f0c2049 6 i.val)
def q4t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d245010e34a2cc0081c614f0c2049 6 i.val)
def qje (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d24433ce3492c03081c614440204a 6 i.val)
def q4g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d24433ce3492c03081c614440204a 6 i.val)
def qja (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244018e34c2c32481cf144282050 6 i.val)
def q3z (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244018e34c2c32481cf144282050 6 i.val)
def qis : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffe69b6, 0), (0x201, 3), (0x400, 6), (0x40, 9)], [(0x1008, 3), (0x10000, 6), (0x8000, 9)])],qkt,q42),([([(0xffffee9a6, 0), (0x10, 2), (0x1000, 4), (0x8, 6), (0x1, 10)], [(0x40, 2), (0x10000, 4), (0x200, 6), (0x400, 10)])],qle,q53),([([(0xffffe69a6, 0), (0x410, 2), (0x208, 7), (0x41, 9)], [(0x1000, 9), (0x8000, 11), (0x10000, 16)])],qld,q52),([([(0xfffff69ee, 0), (0x400, 2), (0x1, 9), (0x10, 11)], [(0x1000, 2), (0x200, 9), (0x8000, 11)])],ql9,q4t),([([(0xffffee9f6, 0), (0x200, 3), (0x1, 10), (0x8, 13)], [(0x1000, 3), (0x400, 10), (0x10000, 13)])],qje,q4g),([([(0xffffe7bb6, 0), (0x8, 7), (0x40, 9), (0x1, 16)], [(0x400, 7), (0x8000, 9), (0x10000, 16)])],qja,q3z)]
def q11k := q16m qis
set_option maxHeartbeats 0 in
theorem q1ij : qox q1lm q1mn 36 q11k := q4o (by decide +kernel)
def q1gb := qfz q1lm q1mn q16w (q4c q1mn q1jg) 4 qtv q11k q17z qt1 q1pq
def qww (t : Nat) : Bool := let s := qsk qcd 5 1 t; !q5g qh9 s.2.2.1 || q1iw q1lm q1mn q16w (q4c q1mn q1jg) s || q1td 4 qtv q11k q17z 0 t s
set_option maxHeartbeats 0 in
theorem qbg : qs6 0 64 qww = true := by decide +kernel
theorem q1ae : qdy q1lm q1mn q16w (q4c q1mn q1jg) qh9 (q1td 4 qtv q11k q17z 0) qcd 5 1 = true := qbg
set_option maxHeartbeats 0 in
theorem qr6 : qs6 0 4 q1gb = true := by decide +kernel
theorem qzg : qs6 0 4 q1gb = true := qr6
theorem q16b : q1tq q1jg := show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxHeartbeats 0 in
theorem q10h : q1u6 1 q1lm qcd q1mn 6 := q1tx q1ij q1n7 q16b q1ae qzg
def q1oe := 0x1a69a
abbrev q1qy := q1uh &&& q1oe
abbrev qa2 := q48 q1oe q1ug [0,1,7,9,10,2]
def q1p9 := (1,q1oe,qa2,6,q1qy)
def q1k3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244e3cc3502c80c60441422401ca 6 i.val)
theorem q1bi : q1u6 1 q1oe qa2 q1qy 6 := q1uj q1k3 q1eh
def q1js := 0x31c71
abbrev q1k2 := q1uh &&& q1js
abbrev qdo := q48 q1js q1ug [0,1,6,10,11,2]
def q1pw := (1,q1js,qdo,5,q1k2)
def q1l4 : List (Nat × Nat × List Nat × Nat × Nat) := [q1op]
def q1a9 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,10,11,12,16,17,0,0,0,0,0,0,6,4,5,6,6,6,6,6,6,6,6,6],rfl⟩
def qs7 := (0x28440c0c0282c0c0a030000800,6)
def qhd := q47 qdo []
def q18k := q7x 0x19 0x71a007 3 1 10 1 1 1
def q1rx := qqk 2 12 0xc6901c
def q1pr := qgx q1js 6 (qj7 qdo 0xc28113303 0x280565a9 6) 4 q1rx
def qzw := q1fo q1js qdo 4 1 q1rx
def q12y := qfz q1js q1k2 q1a9 (q4c q1k2 q1l4) 2 qzw #[] q18k qs7 q1pr
def qs2 (t : Nat) : Bool := let s := qsk qdo 4 1 t; !q5g qhd s.2.2.1 || q1iw q1js q1k2 q1a9 (q2x q1l4) s || q1td 2 qzw #[] q18k 0 t s
set_option maxHeartbeats 0 in
theorem qb4 : qs6 0 64 qs2 = true := by decide +kernel
theorem q15w : qdy q1js q1k2 q1a9 (q4c q1k2 q1l4) qhd (q1td 2 qzw #[] q18k 0) qdo 4 1 = true := ql (fun _ => qb (by decide +kernel)) qb4
set_option maxHeartbeats 0 in
theorem qrg : qs6 0 2 q12y = true := by decide +kernel
theorem qvh : qs6 0 2 q12y = true := qrg
theorem q139 : q1tq q1l4 := qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) q1b7
set_option maxHeartbeats 0 in
theorem q159 : q1u6 1 q1js qdo q1k2 5 := q1tx (qmp (m:=q1js) (g:=q1k2) (w:=36)) q1ru q139 q15w qvh
def q1sc := 0x2c02cb
abbrev q1on := q1uh &&& q1sc
abbrev qbs := q48 q1sc q1ug [0,1,6,7,9,3]
def q1rw := (1,q1sc,qbs,6,q1on)
def q1nr : List (Nat × Nat × List Nat × Nat × Nat) := [q1mq]
def q12x : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,19,0,0,0,0,0,0,0,0,6,1,7,18,21,6,6,6,6,6,6,6],rfl⟩
def qrz := (0xa84c24130384c02130a8240e09030242a030080c2400030000200,12)
def qf6 := q47 qbs []
def q1ev := q7x 0xb10000a10000910009 0x40385ca058e503a387300da61a982e205a306c20b800f 8 4 10 4 1 4
def q1qz := qqk 4 14 0x1c80e402e0ca142d006c31c205c00f0
def q1oy := qgx q1sc 12 (qj7 qbs 0xf000f8f000070e001f 0xc94890349426262109 12) 5 q1qz
def qrd := q1fo q1sc qbs 5 1 q1qz
def qj3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d60544c74503ce34c2ca0084861440c2549 6 i.val)
def q4x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d60544c74503ce34c2ca0084861440c2549 6 i.val)
def qkb : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffdbfd7c, 0), (0x1, 9), (0x80, 11), (0x2, 20)], [(0x200, 9), (0x40000, 11), (0x200000, 20)])],qj3,q4x)]
def q1fw := q16m qkb
set_option maxHeartbeats 0 in
theorem q132 : qox q1sc q1on 36 q1fw := q4o (by decide +kernel)
def q17q := qfz q1sc q1on q12x (q4c q1on q1nr) 9 qrd q1fw q1ev qrz q1oy
def qth (t : Nat) : Bool := let s := qsk qbs 5 1 t; !q5g qf6 s.2.2.1 || q1iw q1sc q1on q12x (q2x q1nr) s || q1td 9 qrd q1fw q1ev 0 t s
set_option maxHeartbeats 0 in
theorem qc8 : qs6 0 64 qth = true := by decide +kernel
theorem q1gp : qdy q1sc q1on q12x (q4c q1on q1nr) qf6 (q1td 9 qrd q1fw q1ev 0) qbs 5 1 = true := ql (fun _ => qb (by decide +kernel)) qc8
set_option maxHeartbeats 0 in
theorem qut : qs6 0 9 q17q = true := by decide +kernel
theorem qwi : qs6 0 9 q17q = true := qut
theorem q18h : q1tq q1nr := qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) q1ds
set_option maxHeartbeats 0 in
theorem q1bn : q1u6 1 q1sc qbs q1on 6 := q1tx q132 q1kj q18h q1gp qwi
def q1j1 := 0x2cb00b
abbrev q1lo := q1uh &&& q1j1
abbrev qdq := q48 q1j1 q1ug [0,2,6,7,9,3]
def q1sm := (1,q1j1,qdq,6,q1lo)
def q1r0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d651140e2ca0494cd2070c654f14400248c 6 i.val)
theorem q127 : q1u6 1 q1j1 qdq q1lo 6 := q1uj q1r0 q1eh
def q1j3 := 0x2cb2c0
abbrev q1jq := q1uh &&& q1j3
abbrev qd0 := q48 q1j3 q1ug [1,2,6,7,9,3]
def q1li := (1,q1j3,qd0,6,q1jq)
def q1m4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d63d425545038b2881443031920813401d3 6 i.val)
theorem q17w : q1u6 1 q1j3 qd0 q1jq 6 := q1uj q1m4 q1bn
def q1jh := 0x4c04d3
abbrev q1nb := q1uh &&& q1jh
abbrev qct := q48 q1jh q1ug [0,1,6,7,10,3]
def q1mj := (1,q1jh,qct,6,q1nb)
def q1o8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d54940064503ce34c2c94c804714358210a 6 i.val)
theorem q1fd : q1u6 1 q1jh qct q1nb 6 := q1uj q1o8 q1bn
def q1k8 := 0x4d3013
abbrev q1l2 := q1uh &&& q1k8
abbrev qby := q48 q1k8 q1ug [0,2,6,7,10,3]
def q1ni := (1,q1k8,qby,5,q1l2)
def q1n2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d55113ce40d2ca24c593207192101143080 6 i.val)
theorem q1ab : q1u6 1 q1k8 qby q1l2 5 := q1uj q1n2 q159
def q1kh := 0x659019
abbrev q1qn := q1uh &&& q1kh
abbrev qcm := q48 q1kh q1ug [0,2,6,9,10,3]
def q1lz := (1,q1kh,qcm,6,q1qn)
def q1q1 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d44d138d2ca1095902070c654f14200148c 6 i.val)
theorem q16o : q1u6 1 q1kh qcm q1qn 6 := q1uj q1q1 q1eh
def q1jm := 0x68069a
abbrev q1ow := q1uh &&& q1jm
abbrev qch := q48 q1jm q1ug [0,1,7,9,10,3]
def q1lw := (1,q1jm,qch,6,q1ow)
def q1rf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d449140f38d54c4d62c80c60441422401ca 6 i.val)
theorem q1a5 : q1u6 1 q1jm qch q1ow 6 := q1uj q1rf q1eh
def q1qo := 0x69a680
abbrev q1s7 := q1uh &&& q1qo
abbrev q9u := q48 q1qo q1ug [1,2,7,9,10,3]
def q1o4 := (1,q1qo,q9u,5,q1s7)
def q1kv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d449138c5902c818a4cd1440c754f081009 6 i.val)
theorem q155 : q1u6 1 q1qo q9u q1s7 5 := q1uj q1kv q159
def q1mo := 0xe00e38
abbrev q1jx := q1uh &&& q1mo
abbrev qbm := q48 q1mo q1ug [0,1,9,10,11,3]
def q1s3 := (1,q1mo,qbm,5,q1jx)
def q1q3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da65851349140f2ca38d3095d6207195144081003 6 i.val)
theorem q11o : q1u6 1 q1mo qbm q1jx 5 := q1uj q1q3 q159
def q1sl := 0xd00034d
abbrev q1kt := q1uh &&& q1sl
abbrev qbt := q48 q1sl q1ug [0,1,6,8,9,4]
def q1kf := (1,q1sl,qbt,6,q1kt)
def q1od (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c65759551349140f38d6cc6982ca2472061440c1080 6 i.val)
theorem q1br : q1u6 1 q1sl qbt q1kt 6 := q1uj q1od q1eh
def q1pd := 0xe00e00e
abbrev q1lr := q1uh &&& q1pd
abbrev qb2 := q48 q1pd q1ug [0,2,7,8,9,4]
def q1pj := (1,q1pd,qb2,6,q1lr)
def q1jk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6175955136d20cf45030b28920768608e14464004d 6 i.val)
theorem q171 : q1u6 1 q1pd qb2 q1lr 6 := q1uj q1jk q1bn
def q1mc := 0xe00e380
abbrev q1sh := q1uh &&& q1mc
abbrev qc0 := q48 q1mc q1ug [1,2,7,8,9,4]
def q1mm := (1,q1mc,qc0,6,q1sh)
def q1lj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6175955136d224f45030b28614468320e0816401cd 6 i.val)
theorem q14h : q1u6 1 q1mc qc0 q1sh 6 := q1uj q1lj q1bn
def q1l5 := 0xe38000e
abbrev q1ph := q1uh &&& q1l5
abbrev qdu := q48 q1l5 q1ug [0,3,7,8,9,4]
def q1sg := (1,q1l5,qdu,6,q1ph)
def q1r3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6175924506cf0d538d30b289207686094144640053 6 i.val)
theorem q1fm : q1u6 1 q1l5 qdu q1ph 6 := q1uj q1r3 q1bn
def q1sr := 0xe380380
abbrev q1mv := q1uh &&& q1sr
abbrev qbi := q48 q1sr q1ug [1,3,7,8,9,4]
def q1n1 := (1,q1sr,qbi,6,q1mv)
def q1jp (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6175924506cf25538d30b2861446832140816401d3 6 i.val)
theorem q17e : q1u6 1 q1sr qbi q1mv 6 := q1uj q1jp q1bn
def q1pf := 0x134c0013
abbrev q1ld := q1uh &&& q1pf
abbrev qa1 := q48 q1pf q1ug [0,3,6,7,10,4]
def q1q2 := (1,q1pf,qa1,6,q1ld)
def q1k1 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75b6975544503ce34c2ca489593207006101143602719 6 i.val)
theorem q1bj : q1u6 1 q1pf qa1 q1ld 6 := q1uj q1k1 q1eh
def q1rn := 0x15540015
abbrev q1pv := q1uh &&& q1rn
abbrev qa5 := q48 q1rn q1ug [0,3,6,8,10,4]
def q1p0 := (1,q1rn,qa5,6,q1pv)
def q1p5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75b65755345048f59438d30b28920700610214360171a 6 i.val)
theorem q13v : q1u6 1 q1rn qa5 q1pv 6 := q1uj q1p5 q1bn
def q1ja := 0x1a01a01a
abbrev q1mb := q1uh &&& q1ja
abbrev qd2 := q48 q1ja q1ug [0,2,7,9,10,4]
def q1o7 := (1,q1ja,qd2,6,q1mb)
def q1nu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75a6175955133d20db44e30b28920740611c142340059 6 i.val)
theorem q1fy : q1u6 1 q1ja qd2 q1mb 6 := q1uj q1nu q1bn
def q1s9 := 0x1c00071c
abbrev q1po := q1uh &&& q1s9
abbrev qax := q48 q1s9 q1ug [0,1,8,9,10,4]
def q1p3 := (1,q1s9,qax,6,q1po)
def q1ro (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7596175955136d269c4503ce34c2c70c608414124020a 6 i.val)
theorem q14c : q1u6 1 q1s9 qax q1po 6 := q1uj q1ro q1bn
def q1i4 := 0x1c01c700
abbrev q13c := q1uh &&& q1i4
abbrev q58 := q48 q1i4 q1ug [1,2,8,9,10,4]
def q1g5 := (1,q1i4,q58,6,q13c)
def q15l (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75961759551371269b44d30b1c614440338f081280209 6 i.val)
theorem qzh : q1u6 1 q1i4 q58 q13c 6 := q1uj q15l q1bn
def q1en := 0x1c700700
abbrev q15q := q1uh &&& q1en
abbrev q7i := q48 q1en q1ug [1,3,8,9,10,4]
def q13y := (1,q1en,q7i,6,q15q)
def q1fn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7596174d245070f69b38d30b1c6144583515081280209 6 i.val)
theorem quw : q1u6 1 q1en q7i q15q 6 := q1uj q1fn q1bn
def q1ii := 0x31031c40
abbrev q1g0 := q1uh &&& q1ii
abbrev q69 := q48 q1ii q1ug [1,2,6,10,11,4]
def q19t := (1,q1ii,q69,5,q1g0)
def q18x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6da65759551348f38d4502481cc2ca1440c675c081018 6 i.val)
theorem qx1 : q1u6 1 q1ii q69 q1g0 5 := q1uj q18x q159
def q1gs := 0x31c71000
abbrev q114 := q1uh &&& q1gs
abbrev q5u := q48 q1gs q1ug [2,3,6,10,11,4]
def q1er := (1,q1gs,q5u,5,q114)
def q1hs (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6da6555133ce34b28945020718c5d61440d275c081018 6 i.val)
theorem qyx : q1u6 1 q1gs q5u q114 5 := q1uj q1hs q159
def q19n := 0x32032c80
abbrev q1fp := q1uh &&& q19n
abbrev q84 := q48 q19n q1ug [1,2,7,10,11,4]
def q1aq := (1,q19n,q84,5,q1fp)
def q19k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6da61759551348f38c45024818d2ca1440c775c081019 6 i.val)
theorem q105 : q1u6 1 q19n q84 q1fp 5 := q1uj q19k q159
def q1i0 := 0x32c80c80
abbrev q1at := q1uh &&& q1i0
abbrev q89 := q48 q1i0 q1ug [1,3,7,10,11,4]
def q129 := (1,q1i0,q89,5,q1at)
def q1ed (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6da6155124503ce34c5d62481932ca1440c775c081019 6 i.val)
theorem qzb : q1u6 1 q1i0 q89 q1at 5 := q1uj q1ed q159
def q153 := 0x34d00000d
abbrev q1cu := q1uh &&& q153
abbrev q8d := q48 q153 q1ug [0,4,6,8,9,5]
def q1gt := (1,q153,q8d,6,q1cu)
def q16l (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e27dd7195d65544d24503ce34c2e078a26121a60719b142004043 6 i.val)
theorem qy1 : q1u6 1 q153 q8d q1cu 6 := q1uj q16l q10h
def q1de := 0xc80032c80
abbrev q1c3 := q1uh &&& q1de
abbrev q6w := q48 q1de q1ug [1,2,7,10,11,5]
def q189 := (1,q1de,q6w,5,q1c3)
def q19m (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x86079d71b69961759551348f38c45024818d2ca1440c78e208101f 6 i.val)
theorem qtg : q1u6 1 q1de q6w q1c3 5 := q1uj q19m q159
def q1dw := 0xc80c80c80
abbrev q19c := q1uh &&& q1dw
abbrev q7b := q48 q1dw q1ug [1,3,7,10,11,5]
def q16q := (1,q1dw,q7b,5,q19c)
def q196 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x86079d71b6996155124503ce34c5d62481932ca1440c78e208101f 6 i.val)
theorem qx9 : q1u6 1 q1dw q7b q19c 5 := q1uj q196 q159
def q1el := 0xf3cf
abbrev q1ce := q1uh &&& q1el
abbrev q5x := q48 q1el q1ug [0,1,6,7,8,9,2]
def q1hp : List (Nat × Nat × List Nat × Nat × Nat) := [q1l1,q1qf]
def qug : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,12,13,0,0,0,0,0,0,0,6,1,7,2,8,14,15,6,6,6,6,6],rfl⟩
def qp3 := (0x78341c0d03834020d078301c0c030301e09040241e030100c0c00010000200,14)
def qah := q47 q5x []
def qr5 := q7x 0x2a021004 0x5936401c201c606f306e106d002f 6 3 12 3 1 3
def q1ch := qqk 3 15 0xde24da00e406e003881b40178
def q1ak := qgx q1el 14 (qj7 q5x 0x3f8001e0000f000387018001f 0x3350894112a3004084229040b 14) 6 q1ch
def qnn := q1fo q1el q5x 6 1 q1ch
def qyo := qfz q1el q1ce qug (q4c q1ce q1hp) 7 qnn #[] qr5 qp3 q1ak
def qqd (t : Nat) : Bool := let s := qsk q5x 6 1 t; !q5g qah s.2.2.1 || q1iw q1el q1ce qug (q2x q1hp) s || q1td 7 qnn #[] qr5 0 t s
set_option maxHeartbeats 0 in
theorem q5m : qs6 0 128 qqd = true := by decide +kernel
theorem qum : qdy q1el q1ce qug (q4c q1ce q1hp) qah (q1td 7 qnn #[] qr5 0) q5x 6 1 = true := ql (fun _ => qb (by decide +kernel)) q5m
set_option maxHeartbeats 0 in
theorem qnd : qs6 0 7 qyo = true := by decide +kernel
theorem qqx : qs6 0 7 qyo = true := qnd
theorem qzf : q1tq q1hp := qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) q1eh) q1ee
set_option maxHeartbeats 0 in
theorem q109 : q1u6 1 q1el q5x q1ce 7 := q1tx (qmp (m:=q1el) (g:=q1ce) (w:=36)) q131 qzf qum qqx
def q1d5 := 0x1d75d
abbrev q15o := q1uh &&& q1d5
abbrev q61 := q48 q1d5 q1ug [0,1,6,8,9,10,2]
def q1dx : List (Nat × Nat × List Nat × Nat × Nat) := [q1lc]
def qub : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,10,12,16,0,0,0,0,0,0,6,2,8,4,14,15,6,6,6,6,6,6],rfl⟩
def qoj := (0x78401c10020401e0c070300c0c040280c0a020281e09040241e030100c0400,14)
def qe8 := q47 q61 []
def qtt := q7x 0x4 0x3de765d437 6 3 7 1 2 3
def q14f := qqk 2 9 0x3b8dc
def q1bm := qgx q1d5 14 (qj7 q61 0x3f00e38001e000070103e0007 0x361420824144a2c1400720823 14) 6 q14f
def qnz := q1fo q1d5 q61 6 1 q14f
def qi4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244a1883492d030e1cf144002043 6 i.val)
def q2w (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244a1883492d030e1cf144002043 6 i.val)
def qg8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d24401023432cc40e1cf146288049 6 i.val)
def q2l (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244918834a2c30021c414f30e050 6 i.val)
def qgj : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffe28b6, 0), (0x201, 3), (0x500, 6), (0x40, 9)], [(0x1008, 3), (0x14000, 6), (0x8000, 9)])],qi4,q2w),([([(0xffffe28a2, 0), (0x8, 9), (0x10, 11), (0x4, 12), (0x1, 16)], [(0x1040, 2), (0x4100, 6), (0x10400, 7), (0x8200, 9)])],qg8,q2l)]
def qu9 := q16m qgj
set_option maxHeartbeats 0 in
theorem qyy : qox q1d5 q15o 36 qu9 := q4o (by decide +kernel)
def qrf := qfz q1d5 q15o qub (q4c q15o q1dx) 2 qnz qu9 qtt qoj q1bm
def qpc (t : Nat) : Bool := let s := qsk q61 6 1 t; !q5g qe8 s.2.2.1 || q1iw q1d5 q15o qub (q2x q1dx) s || q1td 2 qnz qu9 qtt 0 t s
set_option maxHeartbeats 0 in
theorem q6g : qs6 0 128 qpc = true := by decide +kernel
theorem qxj : qdy q1d5 q15o qub (q4c q15o q1dx) qe8 (q1td 2 qnz qu9 qtt 0) q61 6 1 = true := ql (fun _ => qb (by decide +kernel)) q6g
set_option maxHeartbeats 0 in
theorem qop : qs6 0 2 qrf = true := by decide +kernel
theorem qpp : qs6 0 2 qrf = true := qop
theorem qtc : q1tq q1dx := qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) q10h
set_option maxHeartbeats 0 in
theorem qwp : q1u6 1 q1d5 q61 q15o 7 := q1tx qyy q15z qtc qxj qpp
def q118 := 0x1e79e
abbrev q184 := q1uh &&& q118
abbrev q5h := q48 q118 q1ug [0,1,7,8,9,10,2]
def q1cl := (1,q118,q5h,7,q184)
def q1f2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d244c3ce3502c60c20441402481ca 6 i.val)
theorem qw7 : q1u6 1 q118 q5h q184 7 := q1uj q1f2 q109
def q1fc := 0x2cb2cb
abbrev q12r := q1uh &&& q1fc
abbrev q8e := q48 q1fc q1ug [0,1,2,6,7,9,3]
def q10q := (1,q1fc,q8e,8,q12r)
def qjt : Array (Nat × Nat × List Nat × Nat × Nat) := #[q1sm,q1li,q1rw,q1oz,q1qf]
abbrev q1bg : List (Nat × Nat × List Nat × Nat × Nat) := qjt.toList
def qit : Array Nat := #[0x30db64904b29249344a,0x1006db49a,0x36da,0x60024248a,0x328a,0x6dc21968a,0x6182ca68a,0xc36db24820965249344a,0x586db69249a,0x12,0x40db6da49a,0x60120848a,0xc361864924b29249344a,0x11924949244a,0x80125248a,0x12004948a,0x202ca68a,0x8e025968a,0x240000c30c36db24904165249268a,0x12104301b6d249a,0x118092,0x2300364825248a,0x8db00904248a,0x28b6c80034924aa9241044a,0xa2db20469249,0x9,0x5964825249,0x2ca4d50a,0x168a4d48a,0x80129040a,0xb6d80075b6c3349049259,0xb690056d8,0x535b,0xb5ba48219,0x5a0402b0c3a41059a8208268a,0x160ac30e9059,0xc020b29068a,0x2d02d1400692492aa49244a,0x12924949244a,0x80124a48a,0x2814502b0c30e9041059a8208268a,0x16895b0c5208259,0xb45209,0x140b2b0dd41209a,0xda41a,0x28168164b65000a49249a9248208a,0x145a049604a9249,0x128049,0x96c00929040a,0x2516004929048a,0x1451430c3041042082]
def qsm : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,12,13,3,9,19,0,0,0,0,0,0,6,1,7,15,18,21,6,6,6,6,6,6],rfl⟩
def qpe := (0x2a130904c0e130084c1e0d03834020d090301e0c038300c0c0a8241e09038240c09008242a030900c1e030080c2400030000200,23)
def qca := q47 q8e []
def qwr := q7x 0x8810008618030007e10007c17440000007020000006c26a10006816426210000000000006015655410000005214c30000000000000004254010000003e1383361341000321000301284014 0x2f01c5ec68c710184a02e01c59268a8c735e206962856650a40d13c9aa6934492808c0a1000e2031c42c547c0a8c80e196293b26a718a8db149a01e3003850c70a19a166402ac684cca08c9b109351ec6c398a86b140931c126542d8d851950832808c5008ca02314026340d26c164d41b1b0132a640ffb41fa903ead07b500ef941da603aa5073c40df5c1ba0036de06b440be7817a382e9705b2407e300dc38178001f 12 5 12 6 1 5
def q1e3 := qqk 6 18 0x1fc0c40ba502e634bc072e07b024d2c328a4c72a034a41dc09359a4d260730250230288c17c062a7cc72002a7c1780935618a9862960079862964071805b0190136344ccd143284c0fc0936364d4d636358a8d628340dc063620ca8832a24ca0802f024d81935058a04636058d0232a0407c0
def q11e := qgx q1fc 23 (qj7 q8e 0x1e00000007fc7f000001e00e1fc000007c000007f 0x1822192226281b228941224c11104091981090089 23) 7 q1e3
def qpy := q1fo q1fc q8e 7 1 q1e3
def qi3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d61d424645004e0c02ca4c85521443423cc 6 i.val)
def q22 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d61d424645004e0c02ca4c85521443423cc 6 i.val)
def qhy : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffd34d34, 0), (0x208, 10), (0x41, 12), (0x82, 14)], [(0x82000, 10), (0x41000, 12), (0x208000, 14)])],qi3,q22)]
def qwm := q16m qhy
set_option maxHeartbeats 0 in
theorem qs3 : qox q1fc q12r 36 qwm := q4o (by decide +kernel)
def qv5 := q3f q1fc q12r qsm qjt qit 3 7 51 qpy qwm qwr qpe q11e
def qr3 (t : Nat) : Bool := let s := qsk q8e 7 1 t; !q5g qca s.2.2.1 || q1iw q1fc q12r qsm (q2x q1bg) s || q1td 51 qpy qwm qwr 0 t s
set_option maxHeartbeats 0 in
theorem q66 : qs6 0 128 qr3 = true := by decide +kernel
theorem qzp : qdy q1fc q12r qsm (q4c q12r q1bg) qca (q1td 51 qpy qwm qwr 0) q8e 7 1 = true := ql (fun _ => qb (by decide +kernel)) q66
set_option maxHeartbeats 0 in
theorem qq9 : qs6 0 16 qv5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qlk : qs6 16 16 qv5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qkm : qs6 32 16 qv5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qkc : qs6 48 3 qv5 = true := by decide +kernel
theorem qhg : qs6 0 51 qv5 = true := (@q4n 0 32 19 qv5 (@q4n 0 16 16 qv5 qq9 qlk) (@q4n 32 16 3 qv5 qkm qkc))
theorem qoa : qs6 0 51 qv5 = true := qhg
theorem qv4 : q1tq q1bg := qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) q1eh) q1by) q1bn) q17w) q127
set_option maxHeartbeats 0 in
theorem qs4 : q1u6 1 q1fc q8e q12r 8 := q1tx qs3 q198 qv4 qzp (q95 (q9 q1fc q12r qsm qjt qit 3 7 51 qpy qwm qwr qpe q11e (by decide +kernel)) qoa)
def q11r := 0x4d34d3
abbrev q1fh := q1uh &&& q11r
abbrev q86 := q48 q11r q1ug [0,1,2,6,7,10,3]
def q19d := (1,q11r,q86,7,q1fh)
def q11j : List (Nat × Nat × List Nat × Nat × Nat) := [q1mj]
def qxf : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,12,13,10,16,19,22,0,0,0,0,0,6,1,7,4,18,6,6,6,6,6,6,6],rfl⟩
def qp6 := (0x24160205824130384c081003834020d090300c0c038280c0a020282400020000200,15)
def qe1 := q47 q86 []
def qsl := q7x 0x395401084 0x431c593436311934707b6073206b005b 7 3 12 3 1 3
def q1g4 := qqk 4 16 0x7b00730934331c4631306b0934105b0
def q1ec := qgx q11r 15 (qj7 q86 0x1e00321c1b00018e1f0001c0007 0x142112050b21a1a80000538250b 15) 6 q1g4
def qpb := q1fo q11r q86 6 1 q1g4
def qy3 := qfz q11r q1fh qxf (q4c q1fh q11j) 8 qpb #[] qsl qp6 q1ec
def qmd (t : Nat) : Bool := let s := qsk q86 6 1 t; !q5g qe1 s.2.2.1 || q1iw q11r q1fh qxf (q2x q11j) s || q1td 8 qpb #[] qsl 0 t s
set_option maxHeartbeats 0 in
theorem q6x : qs6 0 128 qmd = true := by decide +kernel
theorem q10a : qdy q11r q1fh qxf (q4c q1fh q11j) qe1 (q1td 8 qpb #[] qsl 0) q86 6 1 = true := ql (fun _ => qb (by decide +kernel)) q6x
set_option maxHeartbeats 0 in
theorem qp7 : qs6 0 8 qy3 = true := by decide +kernel
theorem qm8 : qs6 0 8 qy3 = true := qp7
theorem qx4 : q1tq q11j := qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) q1fd
set_option maxHeartbeats 0 in
theorem qri : q1u6 1 q11r q86 q1fh 7 := q1tx (qmp (m:=q11r) (g:=q1fh) (w:=36)) q18g qx4 q10a qm8
def q1ic := 0x69a69a
abbrev q18s := q1uh &&& q1ic
abbrev q6o := q48 q1ic q1ug [0,1,2,7,9,10,3]
def q13x := (1,q1ic,q6o,7,q18s)
def q14a : List (Nat × Nat × List Nat × Nat × Nat) := [q1q9,q1o4,q1k0,q1p9,q1lw]
def qvz : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[13,3,9,10,16,19,22,13,13,13,13,13,1,7,15,4,21,1,1,1,1,1,1,1],rfl⟩
def qo6 := (0xa85808160a84c0e13008340e0a020281e09038241e030200c0203,12)
def qdv := q47 q6o []
def qzd := q7x 0xa40021004 0x5cd0b2840ecc3310ac01b 6 3 10 3 1 3
def q10e := qqk 3 13 0x334a1d80cc65082b00d8
def q17i := qgx q1ic 12 (qj7 q6o 0xf00c6001f380080078007 0xa00422a141c90141484a3 12) 6 q10e
def qpi := q1fo q1ic q6o 6 1 q10e
def qw9 := qfz q1ic q18s qvz (q4c q18s q14a) 6 qpi #[] qzd qo6 q17i
def qob (t : Nat) : Bool := let s := qsk q6o 6 1 t; !q5g qdv s.2.2.1 || q1iw q1ic q18s qvz (q2x q14a) s || q1td 6 qpi #[] qzd 0 t s
set_option maxHeartbeats 0 in
theorem q5a : qs6 0 128 qob = true := by decide +kernel
theorem qvp : qdy q1ic q18s qvz (q4c q18s q14a) qdv (q1td 6 qpi #[] qzd 0) q6o 6 1 = true := ql (fun _ => qb (by decide +kernel)) q5a
set_option maxHeartbeats 0 in
theorem qqp : qs6 0 6 qw9 = true := by decide +kernel
theorem qma : qs6 0 6 qw9 = true := qqp
theorem qyw : q1tq q14a := qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) q1a5) q1bi) q1dh) q155) q16n
set_option maxHeartbeats 0 in
theorem q104 : q1u6 1 q1ic q6o q18s 7 := q1tx (qmp (m:=q1ic) (g:=q18s) (w:=36)) q1h9 qyw qvp qma
def q1du := 0x6c06db
abbrev q1hi := q1uh &&& q1du
abbrev q7f := q48 q1du q1ug [0,1,6,7,9,10,3]
def q15s := (1,q1du,q7f,8,q1hi)
def q1ig (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d449100640f54e0c934c4cb04720558210a 6 i.val)
theorem qrm : q1u6 1 q1du q7f q1hi 8 := q1uj q1ig qs4
def q11v := 0x6db01b
abbrev q1fx := q1uh &&& q11v
abbrev q6u := q48 q11v q1ug [0,2,6,7,9,10,3]
def q1bc := (1,q11v,q6u,7,q1fx)
def q1gc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d011459138d04b4ca24c00848718f0c5542 6 i.val)
theorem qz7 : q1u6 1 q11v q6u q1fx 7 := q1uj q1gc q104
def q1ck := 0x6db6c0
abbrev q1ci := q1uh &&& q1ck
abbrev q7k := q48 q1ck q1ug [1,2,6,7,9,10,3]
def q1gr := (1,q1ck,q7k,7,q1ci)
def q1ir (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585cd5114c73902c858a14c10348608f040549 6 i.val)
theorem qwe : q1u6 1 q1ck q7k q1ci 7 := q1uj q1ir qri
def q158 := 0x74075d
abbrev q1aw := q1uh &&& q158
abbrev q9k := q48 q158 q1ug [0,1,6,8,9,10,3]
def q18t := (1,q158,q9k,7,q1aw)
def q186 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d34503ce34c1020032c7594495141288189 6 i.val)
theorem qsj : q1u6 1 q158 q9k q1aw 7 := q1uj q186 q109
def q1b1 := 0x78079e
abbrev q169 := q1uh &&& q1b1
abbrev q88 := q48 q1b1 q1ug [0,1,7,8,9,10,3]
def q11b := (1,q1b1,q88,7,q169)
def q1b5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d24503ce34c5544d62c60c20441402481ca 6 i.val)
theorem qsh : q1u6 1 q1b1 q88 q169 7 := q1uj q1b5 q109
def q11i := 0xe40e79
abbrev q10l := q1uh &&& q11i
abbrev q67 := q48 q11i q1ug [0,1,6,9,10,11,3]
def q10s := (1,q11i,q67,7,q10l)
def q1f9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da65850b1535d140a10f58e3490cc5481c6002481 6 i.val)
theorem qx7 : q1u6 1 q11i q67 q10l 7 := q1uj q1f9 q104
def q1g8 := 0xe79039
abbrev q1gm := q1uh &&& q1g8
abbrev q82 := q48 q1g8 q1ug [0,2,6,9,10,11,3]
def q16c := (1,q1g8,q82,7,q1gm)
def q147 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585111535ce35010b58a24c00848718f0c2541 6 i.val)
theorem qus : q1u6 1 q1g8 q82 q1gm 7 := q1uj q147 q104
def q197 := 0xb2c02cb
abbrev q1ik := q1uh &&& q197
abbrev q79 := q48 q197 q1ug [0,1,3,6,7,9,4]
def q15k := (1,q197,q79,8,q1ik)
def q16x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c69759445054f4d238d6cc6582ca2481c61440c2040 6 i.val)
theorem qtm : q1u6 1 q197 q79 q1ik 8 := q1uj q16x qs4
def q1hc := 0xd34034d
abbrev q1i5 := q1uh &&& q1hc
abbrev q80 := q48 q1hc q1ug [0,1,3,6,8,9,4]
def q1gj := (1,q1hc,q80,7,q1i5)
def q16j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6575934503ce34c2ca6d52431c5694202101612180 6 i.val)
theorem qxd : q1u6 1 q1hc q80 q1i5 7 := q1uj q16j q109
def q175 := 0xe00e38e
abbrev q1dv := q1uh &&& q175
abbrev q87 := q48 q175 q1ug [0,1,2,7,8,9,4]
def qj0 : Array (Nat × Nat × List Nat × Nat × Nat) := #[q1na,q1ku,q1oi,q1pj,q1mm]
abbrev q1gy : List (Nat × Nat × List Nat × Nat × Nat) := qj0.toList
def qiq : Array Nat := #[0x124928944a052,0x9252,0x28124a092492,0x11409,0x11,0x42282,0x12492892da249,0x925124928a48a052,0x125224a]
def qw6 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[13,3,9,25,26,13,13,13,13,13,13,13,1,7,2,8,14,15,27,1,1,1,1,1],rfl⟩
def qpz := (0xd8681c1a040683619038641e0d070340e0d0d8241e090100c0203,12)
def qay := q47 q87 []
def qxv := q7x 0x4901040395401084 0x100e101c20385ca8615041c38f861d0436005c 7 3 10 4 1 3
def q1c4 := qqk 4 14 0x1c81f00740ca8c1c40a8c6c007045c0
def q1io := qgx q175 12 (qj7 q87 0xf8000fe001f007000c003 0x90894c622091464290003 12) 6 q1c4
def qmi := q1fo q175 q87 6 1 q1c4
def qvi := q3f q175 q1dv qw6 qj0 qiq 3 7 9 qmi #[] qxv qpz q1io
def qo9 (t : Nat) : Bool := let s := qsk q87 6 1 t; !q5g qay s.2.2.1 || q1iw q175 q1dv qw6 (q2x q1gy) s || q1td 9 qmi #[] qxv 0 t s
set_option maxHeartbeats 0 in
theorem q5y : qs6 0 128 qo9 = true := by decide +kernel
theorem qz6 : qdy q175 q1dv qw6 (q4c q1dv q1gy) qay (q1td 9 qmi #[] qxv 0) q87 6 1 = true := ql (fun _ => qb (by decide +kernel)) q5y
set_option maxHeartbeats 0 in
theorem qqo : qs6 0 9 qvi = true := by decide +kernel
theorem qog : qs6 0 9 qvi = true := qqo
theorem qsv : q1tq q1gy := qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) q14h) q171) q1bu) q10z) q15d
set_option maxHeartbeats 0 in
theorem qro : q1u6 1 q175 q87 q1dv 7 := q1tx (qmp (m:=q175) (g:=q1dv) (w:=36)) q1aa qsv qz6 (q95 (q9 q175 q1dv qw6 qj0 qiq 3 7 9 qmi #[] qxv qpz q1io (by decide +kernel)) qog)
def q11z := 0xe38038e
abbrev q15v := q1uh &&& q11z
abbrev q54 := q48 q11z q1ug [0,1,3,7,8,9,4]
def q168 := (1,q11z,q54,7,q15v)
def q143 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d649140f38d5544cc2ca2481c61440c2040 6 i.val)
theorem qys : q1u6 1 q11z q54 q15v 7 := q1uj q143 qro
def q1e1 := 0x134c04d3
abbrev q19e := q1uh &&& q1e1
abbrev q91 := q48 q1e1 q1ug [0,1,3,6,7,10,4]
def q16a := (1,q1e1,q91,8,q19e)
def q1ff (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75b69755445018f28738d48c5932c9008101143602719 6 i.val)
theorem quy : q1u6 1 q1e1 q91 q19e 8 := q1uj q1ff qs4
def q15e := 0x134d3013
abbrev q1bl := q1uh &&& q15e
abbrev q5n := q48 q15e q1ug [0,2,3,6,7,10,4]
def q188 := (1,q15e,q5n,7,q1bl)
def q1gl : List (Nat × Nat × List Nat × Nat × Nat) := [q1ni,q1q2]
def qw4 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,12,13,19,16,22,24,25,0,0,0,0,18,1,4,28,18,18,18,18,18,18,18,18],rfl⟩
def qml := (0xe06402190e06024180905808160904c381002040020d090302400020000200,14)
def qcq := q47 q5n []
def qwd := q7x 0x8179710069006152003400002204 0x6e344328331c4e243b1a432933285e3556342b28231a13280b1a707d6075186d005d 8 3 11 4 1 3
def q121 := qqk 4 15 0x1f431a68750c6a98d13124b296634eca1994231a40da0ca058d085d0
def q18r := qgx q15e 14 (qj7 q5n 0x3c000d83090303c38001e0007 0x2840a5890111a3068c0001133 14) 6 q121
def qow := q1fo q15e q5n 6 1 q121
def qx0 := qfz q15e q1bl qw4 (q4c q1bl q1gl) 15 qow #[] qwd qml q18r
def qqh (t : Nat) : Bool := let s := qsk q5n 6 1 t; !q5g qcq s.2.2.1 || q1iw q15e q1bl qw4 (q2x q1gl) s || q1td 15 qow #[] qwd 0 t s
set_option maxHeartbeats 0 in
theorem q8g : qs6 0 128 qqh = true := by decide +kernel
theorem qw2 : qdy q15e q1bl qw4 (q4c q1bl q1gl) qcq (q1td 15 qow #[] qwd 0) q5n 6 1 = true := ql (fun _ => qb (by decide +kernel)) q8g
set_option maxHeartbeats 0 in
theorem qqg : qs6 0 15 qx0 = true := by decide +kernel
theorem qoi : qs6 0 15 qx0 = true := qqg
theorem qvq : q1tq q1gl := qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) q1bj) q1ab
set_option maxHeartbeats 0 in
theorem qvt : q1u6 1 q15e q5n q1bl 7 := q1tx (qmp (m:=q15e) (g:=q1bl) (w:=36)) q1hv qvq qw2 qoi
def q1ea := 0x134d34c0
abbrev q179 := q1uh &&& q1ea
abbrev q98 := q48 q1ea q1ug [1,2,3,6,7,10,4]
def q1bd := (1,q1ea,q98,7,q179)
def q16s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7526da4d65d855465c44c3ce3502c92051030860401ca 6 i.val)
theorem qz1 : q1u6 1 q1ea q98 q179 7 := q1uj q16s qvt
def q1b2 := 0x175d7000
abbrev q15m := q1uh &&& q1b2
abbrev q9g := q48 q1b2 q1ug [2,3,6,7,8,10,4]
def q1it := (1,q1b2,q9g,7,q15m)
def q142 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7526d731855644f41c2d328935920718510309404039a 6 i.val)
theorem qvj : q1u6 1 q1b2 q9g q15m 7 := q1uj q142 qvt
def q1ia := 0x19640659
abbrev q1b0 := q1uh &&& q1ia
abbrev q6p := q48 q1ia q1ug [0,1,3,6,9,10,4]
def q138 := (1,q1ia,q6p,8,q1b0)
def q13n (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75a65751345048f59538d18c2892c860771b142001103 6 i.val)
theorem qu8 : q1u6 1 q1ia q6p q1b0 8 := q1uj q13n qs4
def q1if := 0x1a01a69a
abbrev q13h := q1uh &&& q1if
abbrev q5e := q48 q1if q1ug [0,1,2,7,9,10,4]
def q14d := (1,q1if,q5e,8,q13h)
def q145 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75a6175955136d265c44e3cc3502c80c60441422401ca 6 i.val)
theorem qu0 : q1u6 1 q1if q5e q13h 8 := q1uj q145 qs4
def q15j := 0x1a68069a
abbrev q10f := q1uh &&& q15j
abbrev q93 := q48 q15j q1ug [0,1,3,7,9,10,4]
def q1ie := (1,q15j,q93,8,q10f)
def q1hw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75a6175124506cf65c38d54c4d62c80c60441422401ca 6 i.val)
theorem qxr : q1u6 1 q15j q93 q10f 8 := q1uj q1hw qs4
def q14k := 0x1b0006db
abbrev q17f := q1uh &&& q14k
abbrev q81 := q48 q14k q1ug [0,1,6,7,9,10,4]
def q1da := (1,q14k,q81,8,q17f)
def q11p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75a5d65544d271128440f6ce24334c64b1c1205602180 6 i.val)
theorem q10c : q1u6 1 q14k q81 q17f 8 := q1uj q11p qs4
def q17o := 0x1b01b01b
abbrev q12i := q1uh &&& q17o
abbrev q6c := q48 q17o q1ug [0,2,6,7,9,10,4]
def q163 := (1,q17o,q6c,7,q12i)
def q1gf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75a5d65544cd49164138c2ca60025020770418f1426c3 6 i.val)
theorem qtx : q1u6 1 q17o q6c q12i 7 := q1uj q1gf qri
def q1d4 := 0x1b6c001b
abbrev q12j := q1uh &&& q1d4
abbrev q5t := q48 q1d4 q1ug [0,3,6,7,9,10,4]
def q1au := (1,q1d4,q5t,8,q12j)
def q1ey (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75a5d44503ce54d0db30b48a01824858711c1854c2059 6 i.val)
theorem qz2 : q1u6 1 q1d4 q5t q12j 8 := q1uj q1ey qs4
def q1ah := 0x1b6c06c0
abbrev q15r := q1uh &&& q1ah
abbrev q7a := q48 q1ah q1ug [1,3,6,7,9,10,4]
def q10g := (1,q1ah,q7a,8,q15r)
def q13b (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75a5d44503ce6cd25530b7082961446031920816401d3 6 i.val)
theorem q100 : q1u6 1 q1ah q7a q15r 8 := q1uj q13b qs4
def q1dr := 0x1c01c71c
abbrev q1cy := q1uh &&& q1dr
abbrev q75 := q48 q1dr q1ug [0,1,2,8,9,10,4]
def q16y : List (Nat × Nat × List Nat × Nat × Nat) := [q1p3,q1g5]
def qul : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[3,9,10,16,26,3,3,3,3,3,3,3,2,8,14,15,4,27,28,2,2,2,2,2],rfl⟩
def qp8 := (0x0,0)
def qam := q47 q75 []
def qy6 := q7x 0x0 0x0 2 1 1 1 1 1
def q1f4 : Nat → Nat × Nat := fun _ => (0,0)
def q12e := qgx q1dr 0 (qj7 q75 0x0 0x0 0) 6 q1f4
def qm2 := q1fo q1dr q75 6 1 q1f4
def qss := qfz q1dr q1cy qul (q4c q1cy q16y) 0 qm2 #[] qy6 qp8 q12e
def qq7 (t : Nat) : Bool := let s := qsk q75 6 1 t; !q5g qam s.2.2.1 || q1iw q1dr q1cy qul (q2x q16y) s || q1td 0 qm2 #[] qy6 0 t s
set_option maxHeartbeats 0 in
theorem q70 : qs6 0 128 qq7 = true := by decide +kernel
theorem qvl : qdy q1dr q1cy qul (q4c q1cy q16y) qam (q1td 0 qm2 #[] qy6 0) q75 6 1 = true := ql (fun _ => qb (by decide +kernel)) q70
theorem qn6 : qs6 0 0 qss = true := rfl
theorem qw5 : q1tq q16y := qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qzh) q14c
set_option maxHeartbeats 0 in
theorem qyr : q1u6 1 q1dr q75 q1cy 7 := q1tx (qmp (m:=q1dr) (g:=q1cy) (w:=36)) q11l qw5 qvl qn6
def q13z := 0x1d00075d
abbrev q1cg := q1uh &&& q13z
abbrev q59 := q48 q13z q1ug [0,1,6,8,9,10,4]
def q1hl := (1,q13z,q59,8,q1cg)
def q13w (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7595d65544d271128440f6ce24334c68b2021c5601180 6 i.val)
theorem qrb : q1u6 1 q13z q59 q1cg 8 := q1uj q13w qs4
def q1cz := 0x1d01d740
abbrev q1d3 := q1uh &&& q1cz
abbrev q5k := q48 q1cz q1ug [1,2,6,8,9,10,4]
def q13q := (1,q1cz,q5k,8,q1d3)
def q11g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7595d65544d26d124f34b70729014468320e08160018c 6 i.val)
theorem q102 : q1u6 1 q1cz q5k q1d3 8 := q1uj q11g qs4
def q1cb := 0x238e38c0
abbrev q15n := q1uh &&& q1cb
abbrev q5b := q48 q1cb q1ug [1,2,3,6,7,11,4]
def q14p := (1,q1cb,q5b,7,q15n)
def q164 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7126da4d759855465d40c3ce3512892051030860401cb 6 i.val)
theorem quc : q1u6 1 q1cb q5b q15n 7 := q1uj q164 qvt
def q1bb := 0x2d02db40
abbrev q19q := q1uh &&& q1bb
abbrev q7t := q48 q1bb q1ug [1,2,6,8,9,11,4]
def q13m := (1,q1bb,q7t,8,q19q)
def q17m (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7195d65544d26d024f34a7472d114468320e08160018c 6 i.val)
theorem qy5 : q1u6 1 q1bb q7t q19q 8 := q1uj q17m qs4
def q18y := 0x33000cf3
abbrev q18z := q1uh &&& q18y
abbrev q9e := q48 q18y q1ug [0,1,6,7,10,11,4]
def q1db := (1,q18y,q9e,7,q18z)
def q15h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6da18061759551349140f1c164e34c2c5749203284702 6 i.val)
theorem qvk : q1u6 1 q18y q9e q18z 7 := q1uj q15h qro
def q10x := 0x33cc0cc0
abbrev q1gh := q1uh &&& q10x
abbrev q8b := q48 q10x q1ug [1,3,6,7,10,11,4]
def q1ej := (1,q10x,q8b,7,q1gh)
def q18j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6da5544503d774e2cd3167092881536441c3092601180 6 i.val)
theorem qtd : q1u6 1 q10x q8b q1gh 7 := q1uj q18j q104
def q1e7 := 0x35000d75
abbrev q1e5 := q1uh &&& q1e7
abbrev q5w := q48 q1e7 q1ug [0,1,6,8,10,11,4]
def q1f1 := (1,q1e7,q5w,7,q1e5)
def q1fg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6d918061759551349140f20268e34c2c57491c3284701 6 i.val)
theorem quh : q1u6 1 q1e7 q5w q1e5 7 := q1uj q1fg qro
def q12q := 0x35d40035
abbrev q1aj := q1uh &&& q12q
abbrev q9l := q48 q12q q1ug [0,3,6,8,10,11,4]
def q1cs := (1,q12q,q9l,7,q1aj)
def q14q (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6d94806154d140f38d30b50268a2485c5747183584701 6 i.val)
theorem qtf : q1u6 1 q12q q9l q1aj 7 := q1uj q14q qro
def q1cj := 0x35d75000
abbrev q1cv := q1uh &&& q1cj
abbrev q8s := q48 q1cj q1ug [2,3,6,8,10,11,4]
def q13r := (1,q1cj,q8s,7,q1cv)
def q149 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6d95533cd2d174a5c921070758614c60448308e681500 6 i.val)
theorem qts : q1u6 1 q1cj q8s q1cv 7 := q1uj q149 q104
def q1bo := 0x36d80d80
abbrev q1h1 := q1uh &&& q1bo
abbrev q6t := q48 q1bo q1ug [1,3,7,8,10,11,4]
def q1ga := (1,q1bo,q6t,7,q1h1)
def q13s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6d85524503d774e2cd3167092861536441c3094681200 6 i.val)
theorem que : q1u6 1 q1bo q6t q1h1 7 := q1uj q13s q104
def q1g1 := 0x38e38000e
abbrev q1b8 := q1uh &&& q1g1
abbrev q5d := q48 q1g1 q1ug [0,3,4,7,8,9,5]
def q1gz := (1,q1g1,q5d,7,q1b8)
def q1e9 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e279d7185d649140f39934c69b2df2898212131c6515141100083 6 i.val)
theorem qyn : q1u6 1 q1g1 q5d q1b8 7 := q1uj q1e9 qri
def q1cn := 0x555015540
abbrev q1dt := q1uh &&& q1cn
abbrev q8v := q48 q1cn q1ug [1,2,4,6,8,10,5]
def q1cq := (1,q1cn,q8v,8,q1dt)
def q1iu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e17dd6d95d65544d244f88d81e2c970769814428320608140038c 6 i.val)
theorem qvs : q1u6 1 q1cn q8v q1dt 8 := q1uj q1iu qs4
def q18w := 0x555540015
abbrev q17d := q1uh &&& q18w
abbrev q65 := q48 q18w q1ug [0,3,4,6,8,10,5]
def q15u := (1,q18w,q65,7,q17d)
def q1af (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e17dd6d95d44965534503ce34c2e07a228921a61c1c61420040c1 6 i.val)
theorem qr4 : q1u6 1 q18w q65 q17d 7 := q1uj q1af qyr
def q117 := 0x555555000
abbrev q1dg := q1uh &&& q117
abbrev q6z := q48 q117 q1ug [2,3,4,6,8,10,5]
def q1fs := (1,q117,q6z,8,q1dg)
def q12w (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e17dd6d95d54d13cd2ca88981e20770669814458351208140038c 6 i.val)
theorem qzt : q1u6 1 q117 q6z q1dg 8 := q1uj q12w qs4
def q19p := 0x5c05d7000
abbrev q161 := q1uh &&& q19p
abbrev q63 := q48 q19p q1ug [2,3,6,7,8,10,5]
def q10r := (1,q19p,q63,7,q161)
def q12a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e175c6da6585d544f2d02895a220d1c64df14c10349e08e040520 6 i.val)
theorem qu1 : q1u6 1 q19p q63 q161 7 := q1uj q12a qri
def q10i := 0x5d7017000
abbrev q1cx := q1uh &&& q10i
abbrev q60 := q48 q10i q1ug [2,4,6,7,8,10,5]
def q1cc := (1,q10i,q60,7,q1cx)
def q1hj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e175b5d655e51360c4a044f68e2df28964d2071851030a2040710 6 i.val)
theorem qv7 : q1u6 1 q10i q60 q1cx 7 := q1uj q1hj qvt
def q1fj := 0x5d75c0000
abbrev q1em := q1uh &&& q1fj
abbrev q57 := q48 q1fj q1ug [3,4,6,7,8,10,5]
def q13o := (1,q1fj,q57,7,q1em)
def q1f5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e175b5d54503ce34c2da2898142191c67d315810379209c040896 6 i.val)
theorem qv1 : q1u6 1 q1fj q57 q1em 7 := q1uj q1f5 qri
def q12h := 0x659019640
abbrev q1gk := q1uh &&& q12h
abbrev q96 := q48 q12h q1ug [1,2,4,6,9,10,5]
def q1bt := (1,q12h,q96,8,q1gk)
def q1fl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e07dd6995d65544d244e6cd61c2c83c73101448437a208124018a 6 i.val)
theorem qyj : q1u6 1 q12h q96 q1gk 8 := q1uj q1fl qs4
def q178 := 0x659640019
abbrev q1gg := q1uh &&& q178
abbrev q5r := q48 q178 q1ug [0,3,4,6,9,10,5]
def q1g9 := (1,q178,q5r,7,q1gg)
def q1cf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e07dd6995d54965134503ce34c2e17a22892030041c615b61c081 6 i.val)
theorem qvx : q1u6 1 q178 q5r q1gg 7 := q1uj q1cf qyr
def q10j := 0x71c01c700
abbrev q12k := q1uh &&& q10j
abbrev q6s := q48 q10j q1ug [1,2,4,8,9,10,5]
def q1e8 := (1,q10j,q6s,8,q12k)
def q16k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8df79d6585d65544d244d70c69b2c788682114440338f081280209 6 i.val)
theorem qse : q1u6 1 q10j q6s q12k 8 := q1uj q16k qs4
def q1hy := 0x71c70001c
abbrev q15a := q1uh &&& q1hy
abbrev q5j := q48 q1hy q1ug [0,3,4,8,9,10,5]
def q116 := (1,q1hy,q5j,7,q15a)
def q172 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8df79d6585d45564d24503ce34c2da6dc2892208621c61420c4040 6 i.val)
theorem qz0 : q1u6 1 q1hy q5j q15a 7 := q1uj q172 qyr
def q1eo := 0x74074001d
abbrev q1as := q1uh &&& q1eo
abbrev q8r := q48 q1eo q1ug [0,3,6,8,9,10,5]
def q15i := (1,q1eo,q8r,7,q1as)
def q14o (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8df75c6da6621166174d140f38d3200942ca2610d520719e012141 6 i.val)
theorem qtu : q1u6 1 q1eo q8r q1as 7 := q1uj q14o qyr
def q1a3 := 0x75d00001d
abbrev q1az := q1uh &&& q1a3
abbrev q7v := q48 q1a3 q1ug [0,4,6,8,9,10,5]
def q141 := (1,q1a3,q7v,7,q1az)
def q1d2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8df7595d65544d24503ce34c2ca2607a22211da61c19b142004043 6 i.val)
theorem qsd : q1u6 1 q1a3 q7v q1az 7 := q1uj q1d2 qwp
def q1dc := 0x75d740000
abbrev q190 := q1uh &&& q1dc
abbrev q7q := q48 q1dc q1ug [3,4,6,8,9,10,5]
def q16r := (1,q1dc,q7q,7,q190)
def q1b6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8df7595d346271640f38d30b2892216d51c616069410309e612040 6 i.val)
theorem qvn : q1u6 1 q1dc q7q q190 7 := q1uj q1b6 qyr
def q14m := 0xaeb00002b
abbrev q1bs := q1uh &&& q14m
abbrev q8l := q48 q14m q1ug [0,4,6,7,9,11,5]
def q17c := (1,q14m,q8l,7,q1bs)
def q1bk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8a071a5d65544d24503ce34c2ca25f7a32211d961d19b101005083 6 i.val)
theorem q107 : q1u6 1 q14m q8l q1bs 7 := q1uj q1bk qwp
def q1hg := 0xcf3000cc0
abbrev q1dl := q1uh &&& q1hg
abbrev q7r := q48 q1hg q1ug [1,4,6,7,10,11,5]
def q1g2 := (1,q1hg,q7r,7,q1dl)
def q192 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8606da5d65541df65349140f38d30919e6081442e37430812a2700 6 i.val)
theorem qx5 : q1u6 1 q1hg q7r q1dl 7 := q1uj q192 qro
def q151 := 0xd75d40000
abbrev q191 := q1uh &&& q151
abbrev q7d := q48 q151 q1ug [3,4,6,8,10,11,5]
def q1e4 := (1,q151,q7d,7,q191)
def q1eg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x85f6d955345052068f38d30b28920749e6061445e37430815a2700 6 i.val)
theorem qyg : q1u6 1 q151 q7d q191 7 := q1uj q1eg qro
def q17p := 0xd80036d80
abbrev q1b9 := q1uh &&& q17p
abbrev q6m := q48 q17p q1ug [1,2,7,8,10,11,5]
def q1c1 := (1,q17p,q6m,7,q1b9)
def q1is (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x85e75c6da6585d65544d18d22cf31088928614d7c41c308e801200 6 i.val)
theorem qv0 : q1u6 1 q17p q6m q1b9 7 := q1uj q1is q104
def q1ht := 0xd80d80d80
abbrev q18m := q1uh &&& q1ht
abbrev q8y := q48 q1ht q1ug [1,3,7,8,10,11,5]
def q15y := (1,q1ht,q8y,7,q18m)
def q1di (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x85e75c6da6585524503d78ce2cd3168892861537c41c3094801200 6 i.val)
theorem qzr : q1u6 1 q1ht q8y q18m 7 := q1uj q1di q104
def q1av := 0xe40e40039
abbrev q1hb := q1uh &&& q1av
abbrev q7s := q48 q1av q1ug [0,3,6,9,10,11,5]
def q1ho := (1,q1av,q7s,7,q1hb)
def q1ek (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x81f75c6da6585610d44d140f38d30b49e00a2485e31471825a2101 6 i.val)
theorem qwf : q1u6 1 q1av q7s q1hb 7 := q1uj q1ek qro
def q19x := 0xf0003c03c
abbrev q1cr := q1uh &&& q19x
abbrev q6f := q48 q19x q1ug [0,2,8,9,10,11,5]
def q11h := (1,q19x,q6f,7,q1cr)
def q154 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x7de75c6da6583c385759551348d30b38280a2484458c7181404880 6 i.val)
theorem q108 : q1u6 1 q19x q6f q1cr 7 := q1uj q154 qro
def q16t := 0xf00f00f00
abbrev q14e := q1uh &&& q16t
abbrev q5q := q48 q16t q1ug [1,3,8,9,10,11,5]
def q12z := (1,q16t,q5q,7,q14e)
def q1dj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x7de75c6da6584d24503cb8ce5cd30a887586149844543088801500 6 i.val)
theorem qs5 : q1u6 1 q16t q5q q14e 7 := q1uj q1dj q104
def q1dy := 0x6db6db
abbrev q1a4 := q1uh &&& q1dy
abbrev q73 := q48 q1dy q1ug [0,1,2,6,7,9,10,3]
def q1es : List (Nat × Nat × List Nat × Nat × Nat) := [q1lc,q1p9,q1lz,q19d,q1gr,q10q,q15s]
def qre : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,12,13,3,9,10,16,19,22,0,0,0,6,1,7,15,4,18,21,6,6,6,6,6],rfl⟩
def qnh := (0xa8582416020582a130904c0e1303834020d090301e0c030300e0a03028080a078241e030200c0800,18)
def qb0 := q47 q73 []
def qvg := q7x 0x19 0x65000bb 3 1 12 1 1 1
def q1i1 := qqk 2 14 0x94042ec
def q1fb := qgx q1dy 18 (qj7 q73 0xfc0038070000387c0000e040f80001e00007 0xd88008013904301c4048a80010c063808413 18) 8 q1i1
def qm5 := q1fo q1dy q73 8 1 q1i1
def qt5 := qfz q1dy q1a4 qre (q4c q1a4 q1es) 2 qm5 #[] qvg qnh q1fb
def qn4 (t : Nat) : Bool := let s := qsk q73 8 1 t; !q5g qb0 s.2.2.1 || q1iw q1dy q1a4 qre (q2x q1es) s || q1td 2 qm5 #[] qvg 0 t s
set_option maxHeartbeats 0 in
theorem q62 : qs6 0 256 qn4 = true := by decide +kernel
theorem qzy : qdy q1dy q1a4 qre (q4c q1a4 q1es) qb0 (q1td 2 qm5 #[] qvg 0) q73 8 1 = true := ql (fun _ => qb (by decide +kernel)) q62
set_option maxHeartbeats 0 in
theorem qnj : qs6 0 2 qt5 = true := by decide +kernel
theorem qo3 : qs6 0 2 qt5 = true := qnj
theorem qyu : q1tq q1es := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qrm) qs4) qwe) qri) q16o) q1bi) q10h
set_option maxHeartbeats 0 in
theorem qsz : q1u6 1 q1dy q73 q1a4 9 := q1tx (qmp (m:=q1dy) (g:=q1a4) (w:=36)) q19v qyu qzy qo3
def q1dm := 0x79e79e
abbrev q1ag := q1uh &&& q1dm
abbrev q90 := q48 q1dm q1ug [0,1,2,7,8,9,10,3]
def qj5 : Array (Nat × Nat × List Nat × Nat × Nat) := #[q1oz,q1k0,q13x,q1p9,q1lw,q1cl,q11b]
abbrev q1g3 : List (Nat × Nat × List Nat × Nat × Nat) := qj5.toList
def qls : Array Nat := #[0x490009201000401000400,0x90048001000,0x12040,0x0,0x12009031000,0x2446,0x800,0x0,0x0,0x12008000000,0x440,0x2009000000,0x90200000,0x52041200,0x924a000,0x24a409000]
def qr7 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[13,3,9,10,16,19,22,13,13,13,13,13,1,7,2,8,14,15,4,20,21,1,1,1],rfl⟩
def qqw := (0xa8582816020582a130a04c0e130084c100a03828080a0a8241009038242a030200c0403,16)
def qbr := q47 q90 []
def qyh := q7x 0x26521003cc0000690018200002883201 0x381d2810501c3b1d5034101046303e28281c1b25101c7e3676356b36631d5835481d301320120811006b 9 4 11 4 1 4
def q10p := qqk 5 16 0xc6c1c6a166c163a106a1068a03a1c607c50702610385024164a2038202210d60
def q1fr := qgx q1dm 16 (qj7 q90 0xfe00e1c0003f00001e00000001f80007 0xd8242042902449110688000005982243 16) 7 q10p
def qm6 := q1fo q1dm q90 7 1 q10p
def qy7 := q3f q1dm q1ag qr7 qj5 qls 3 7 16 qm6 #[] qyh qqw q1fr
def qmc (t : Nat) : Bool := let s := qsk q90 7 1 t; !q5g qbr s.2.2.1 || q1iw q1dm q1ag qr7 (q2x q1g3) s || q1td 16 qm6 #[] qyh 0 t s
set_option maxHeartbeats 0 in
theorem q55 : qs6 0 256 qmc = true := by decide +kernel
theorem qva : qdy q1dm q1ag qr7 (q4c q1ag q1g3) qbr (q1td 16 qm6 #[] qyh 0) q90 7 1 = true := ql (fun _ => qb (by decide +kernel)) q55
set_option maxHeartbeats 0 in
theorem qqe : qs6 0 16 qy7 = true := by decide +kernel
theorem qqm : qs6 0 16 qy7 = true := qqe
theorem qsu : q1tq q1g3 := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qsh) qw7) q1a5) q1bi) q104) q1dh) q1by
set_option maxHeartbeats 0 in
theorem qxk : q1u6 1 q1dm q90 q1ag 8 := q1tx (qmp (m:=q1dm) (g:=q1ag) (w:=36)) q1c5 qsu qva (q95 (q9 q1dm q1ag qr7 qj5 qls 3 7 16 qm6 #[] qyh qqw q1fr (by decide +kernel)) qqm)
def q180 := 0xf3c03cf
abbrev q1gq := q1uh &&& q180
abbrev q9m := q48 q180 q1ug [0,1,3,6,7,8,9,4]
def q1h8 := (1,q180,q9m,9,q1gq)
def qkr : Array (Nat × Nat × List Nat × Nat × Nat) := #[q1kf,q1sg,q1n1,q1gj,q168,q1ns,q1ku,q1nn,q1l6,q1px,q15k]
abbrev q195 : List (Nat × Nat × List Nat × Nat × Nat) := qkr.toList
def qjh : Array Nat := #[0x10120211210101111111122121222112331312222113223,0x111120111222121222331312222223,0x11112233323,0x11010020122222233332223,0x1b1112233323,0xb101010101122123331323,0x40401404202202242202222212220230333331222223,0x600420200242110202220,0x60048282,0x860482820242,0x20604028112,0x4041404282222213033333122,0xaa082033,0xa0282303,0x40422333,0x8004828002421103032,0x40b404002220333323,0xa02203323,0xba2233323,0x4040040280222030323,0x2a02023223,0xaaa00a20200222220033223,0xa020220222122222233133222223,0xb022323,0xa0002020202202220303223,0x4a0400242222220333223,0x101101302303113101111111131013033031130132235113,0x610a33023033231011111113101,0x610a3002001077,0x6907,0x7606a,0x606a0300033,0x63a0a0111,0x7606a010011,0x60001a0103220301301111310,0x60001a01071,0x2320b101a01111,0x661600132203003132101011310,0x6616001200001,0x26161601,0x616160103030313,0x23260616010102111,0x10110100200111130330311301322,0x111103313032,0x10100120300130,0x1a20360,0xa0103a3a02,0xa0700000360302,0x10100103000313220300130235,0x1a030003220360235,0xb1010011110333303013013,0x1103a3a313,0x1010010100111222030013013,0xa001010362013,0xa0a30300111131003a3a023513,0xa003030031010131003603023513,0x10110120202202112101111111111202202112012222112,0x910a2202220220210111111111,0x909a00020,0x8b000111,0x9ba0111,0x891a1011,0x80001a01020020212011111,0x1011111,0x8819001820021231010111,0x8181901080212,0x10100100021232020012022,0x1a000232029022,0xb1010011110222012012,0x102a212,0x10110111111111122222021121112,0xa1122a2012,0xa0112222012,0x1010101101112202012012,0x1a01110222012,0xa020a2020011102a2a02212,0xa002020021010110290202212,0x101010202021201010111142101820212012202126303130122221323,0x61a02002220101011210820202122212,0x6a000878202021022,0x61902002228220222,0x679202,0x67a101012200212,0xa0200000,0x101820120101111142116301322213,0x81a0202020101011216303031222213,0x8160202026330322,0xa000002,0x100102001182021210226301302223,0xa07002100230223,0x111102020212822120226331302223,0x11121262313023,0x101110101122012126220313011323,0xa020201101121012102212310221323,0x0,0x1]
def qt3 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,19,3,9,24,25,26,0,0,0,0,0,6,18,1,7,2,8,20,21,27,6,6,6],rfl⟩
def qnr := (0xd868281a010683619038640c19008643618090600e180306036130a84c28130904c0e130304c02130d8242a09090241009038240c090d80c2a030100c02030a8002400038000c00010000200,34)
def qcf := q47 q9m []
def qxz := q7x 0x9419319129018d30008b20000008a10000008910008810008537ba7927720007520000007230007020006d30006c10006b10000000000006745e95b35925815440005135014c44b10000004834714073f13e10003d13a30000003823710003610000003423042792612420002222020001e20000001c21b10000000001740000000001430b90a1000091000081053005 0x5f640596285b634520285101c5b6405632850028599404f02856334513285133452640503344f31c5ef495dc4c5c94c5a64058628573425533454328530424e0344a6344333447640456284a6343d01c486364762a3f02a456283c01c43634410343a01c410343f3403d3363c32a3b31e3a0364c9424b93649642466404463642342400423e0363902835634313342f31c336282e31c2d328356342c340290342101c33628240282001c2d334316342c340280341f01c2d3282d328270281e0101d01c2f6362e62a2c3362b329260362302a1c01c27034270342702829334280342601024328230101e0341e0341e02a1d01d213362032a1f0361c01037942369363464232636303422a31c25042220361b0280e31c146340d31c176361262a116280c31c146340a0341264011628090340e9350d6360c62a080360a334090340801019c4118942169401593613642106360f3420b31c070420463404634026360594203642016404d0df380de1a0dd060db0005f 12 4 12 7 1 4
def q136 := qqk 7 19 0x640bfe933b13274a64e640b6c813a502cb144e3429c66958cd271944e0429cc813ccd2899a4f31c9e0693837c04a13993672c6929909cb1b4762a8ec80e58a22b1b3963486684e40d20821393407e06ce4cd9d1953a31e7406ce80a1c86f009423726c6d8d1ab211b62866c6c6d8d189a11b63656c54acca1699b2b329566386ccd1301a260284e02098108d994230104606c6ccd8e1951c0363805474074e8081c028361ba031043ca1076362f2801e4d83b1a146420ec80458a08b1b073420f26a318d863150c31c0e668200d04008080420e1b6025080b1a0464202c6c09900082f80
def q17h := qgx q180 34 (qj7 q9m 0xffe0000000000ffc0e00000000787f000001e0000fc007f000000003f000000003ff 0x9110208024460c3206004042082905084904a289051023861300c6187030880100c3 34) 8 q136
def qnt := q1fo q180 q9m 8 1 q136
def qvd := q3f q180 q1gq qt3 qkr qjh 4 15 96 qnt #[] qxz qnr q17h
def qok (t : Nat) : Bool := let s := qsk q9m 8 1 t; !q5g qcf s.2.2.1 || q1iw q180 q1gq qt3 (q2x q195) s || q1td 96 qnt #[] qxz 0 t s
set_option maxHeartbeats 0 in
theorem q6d : qs6 0 256 qok = true := by decide +kernel
theorem qwk : qdy q180 q1gq qt3 (q4c q1gq q195) qcf (q1td 96 qnt #[] qxz 0) q9m 8 1 = true := ql (fun _ => qb (by decide +kernel)) q6d
set_option maxHeartbeats 0 in
theorem qr2 : qs6 0 16 qvd = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qjp : qs6 16 16 qvd = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qiw : qs6 32 16 qvd = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qir : qs6 48 16 qvd = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qjc : qs6 64 16 qvd = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qkv : qs6 80 16 qvd = true := by decide +kernel
theorem qi8 : qs6 0 96 qvd = true := (@q4n 0 48 48 qvd (@q4n 0 16 32 qvd qr2 (@q4n 16 16 16 qvd qjp qiw)) (@q4n 48 16 32 qvd qir (@q4n 64 16 16 qvd qjc qkv)))
theorem qp9 : qs6 0 96 qvd = true := qi8
theorem qst : q1tq q195 := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qtm) q16u) q1al) q19r) q10z) q1gn) qys) qxd) q17e) q1fm) q1br
set_option maxHeartbeats 0 in
theorem quq : q1u6 1 q180 q9m q1gq 9 := q1tx (qmp (m:=q180) (g:=q1gq) (w:=36)) q1ew qst qwk (q95 (q9 q180 q1gq qt3 qkr qjh 4 15 96 qnt #[] qxz qnr q17h (by decide +kernel)) qp9)
def q110 := 0x175c05d7
abbrev q11c := q1uh &&& q110
abbrev q7j := q48 q110 q1ug [0,1,3,6,7,8,10,4]
def q11u := (1,q110,q7j,9,q11c)
def q112 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75b71a6195d51020014503ce34c2c9288187143594493 6 i.val)
theorem qvb : q1u6 1 q110 q7j q11c 9 := q1uj q112 quq
def q1eu := 0x1b6c06db
abbrev q10n := q1uh &&& q1eu
abbrev q5o := q48 q1eu q1ug [0,1,3,6,7,9,10,4]
def q12u := (1,q1eu,q5o,10,q10n)
def qjf : Array (Nat × Nat × List Nat × Nat × Nat) := #[q1au,q16a,q1da,q15k,q138,q1ie,q10g,q15s]
abbrev q166 : List (Nat × Nat × List Nat × Nat × Nat) := qjf.toList
def qjj : Array Nat := #[0x2252265562223530333111111113122575666337117,0x22222663111111122775666117,0x2424462263332223311111111314470422666337117,0x22666226333222331111111131,0x24244522544622655633332230223530333333111111111111111113144704427225755667066337117,0x2424452254444202255533322322353033331111111111111131,0x2424032222444420200111111111111,0x4400440111,0x4444545544553335303111131,0x2225055225666622655633322302353333331111111111111131,0x50555336666603556111111111111,0x4353111,0x2222226666263332303111131,0x88404444820222422850555452558606664626566834303332302225303336303333814101112101115101116101113118747044427022257055567066637177,0x84482022242855452580664442022555834302325303338141021151011131,0x848204285421806442020008343023333,0x882028028002000,0x0,0x40400400343033,0x84822021855258000202583032325333,0x84820228505258000205581012151011,0x44554500044503243053331141510131,0x884448204228554044222086046266666834332303336303814101112110111611311,0x88448242284022084320000814112110110111,0x88448043085400008604606666814101101611]
def qzo : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,19,3,9,10,22,24,25,0,0,0,0,6,18,1,7,21,4,27,28,6,6,6,6],rfl⟩
def qns := (0xe06436190a8640e190206402190d8602a18090600c180206002180e0582a16090580e16030580816008582a130904c0e130204c02130e0280e0a03028080a0e02436090a8240e090302436030900c0e030300c08030080c2400038000c00020000200,44)
def qcg := q47 q5o []
def qza := q7x 0x9620008c58828420008210008017c27255305010004c24824610004223e2364000341000321019 0x2e43402900d1eec4cba9930303340b8c709e040580cd0240285825002001c0880a022634092500200340ab13028340698ca0260400780a0ed2587b3d60dcc58b725615c64c5b19011c6344b18a09c34ca70d00ac3346b0ca06c04c1701002c0340700a1163284598d81632a06250814334038ca10e635038ca410635030ca1126404298d01204c0280a0060400098d01a0ffe203f8480fd2203edc80f79103d9400f52003cec80efd003b8400ed2103ad880df810379440dd30036e880bfc002f8440bd3102ec0807f4101dc0406f40017c0003f 12 5 13 5 4 5
def q11n := qqk 5 17 0x669731cb81a3b131e680f0407ca0418d2206900287814383fc1284a32a599a28130ac6a63293994180a0a0fe00401837818d0207e0
def q13j := qgx q1eu 44 (qj7 q5o 0xfff00000000000fe0f00000000000ffe0fc001f0000003f0000001f000fff00000000000ff800000000007ff 0xc208008c40088284298042630410064001411254112900c28820a94218618022101041846198c0c306310063 44) 9 q11n
def qpn := q1fo q1eu q5o 9 1 q11n
def qii (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de74719a2895d34945954503ce34c2d960871b141002103 6 i.val)
def q2j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de74719a2895d34945954503ce34c2d960871b141002103 6 i.val)
def qez (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75255a4d65d86d465c4503ce34c2c00c80441462421ca 6 i.val)
def q33 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75255a4d65d86d465c4503ce34c2c00c80441462421ca 6 i.val)
def qg3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75549a5935c91942874503ce34c2c300810115b602719 6 i.val)
def q2u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de74111a0035d971461b4503ce34c2d3588495147282189 6 i.val)
def qem (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75b71a6195c31140014503ce34c2c9288187155582493 6 i.val)
def q2p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75b71a6195c31140014503ce34c2c9288187155582493 6 i.val)
def qep (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7461da24a5c00540c44503ce34c2d86486dc1524c2556 6 i.val)
def q27 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7461da24a5c00540c44503ce34c2d86486dc1524c2556 6 i.val)
def qi5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7556da2435d67142844503ce34c2d36481c1152602180 6 i.val)
def q3k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7556da2435d67142844503ce34c2d36481c1152602180 6 i.val)
def qfg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75219a6005d31d46414503ce34c2d62887041552426c3 6 i.val)
def q2a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de74705a4d95ca11459c4503ce34c2c90c855b146002498 6 i.val)
def qev (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75b55a0c95d84940064503ce34c2d94c804715c58210a 6 i.val)
def q3d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de74471a2965c36d42554503ce34c2c06081921416421d3 6 i.val)
def qf0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de74649a0185c95540db4503ce34c2ca58811c1474c2059 6 i.val)
def q25 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de74649a0185c95540db4503ce34c2ca58811c1474c2059 6 i.val)
def qie (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c11a58a5d90544c74503ce34c2d800848615b0c2549 6 i.val)
def q3g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c11a58a5d90544c74503ce34c2d800848615b0c2549 6 i.val)
def qd7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de74705a4d95ca11459c4503ce34c2c90c855b146002498 6 i.val)
def q11 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75219a6005d31d46414503ce34c2d62887041552426c3 6 i.val)
def qbv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de74471a2965c36d42554503ce34c2c06081921416421d3 6 i.val)
def q17 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75b55a0c95d84940064503ce34c2d94c804715c58210a 6 i.val)
def qd6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7411da6535c01946124503ce34c2c32486d5144282716 6 i.val)
def q1k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de7411da6535c01946124503ce34c2c32486d5144282716 6 i.val)
def qbj (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de74111a0035d971461b4503ce34c2d3588495147282189 6 i.val)
def q14 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75549a5935c91942874503ce34c2c300810115b602719 6 i.val)
def qf8 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfe493f924, 0), (0xc0003, 3), (0x600, 15), (0xc0, 21)], [(0x600018, 3), (0x3000000, 15), (0x18000000, 21)])],qii,q2j),([([(0xfe493f924, 0), (0x400010, 2), (0x28000a, 6), (0x40001, 10)], [(0x1000040, 2), (0xa000280, 6), (0x10000400, 10)])],qez,q33),([([(0xfe493f924, 0), (0x400010, 3), (0x80002, 5), (0x200008, 7), (0x40401, 9), (0x80, 11), (0x200, 13), (0x40, 15)], [(0x1000000, 21), (0x8000000, 23), (0x2000000, 25), (0x10000000, 27)])],qg3,q2u),([([(0xfe493f924, 0), (0x9000240, 1), (0x12, 17), (0x9, 19)], [(0x12000480, 1), (0x240000, 17), (0x480000, 19)])],qem,q2p),([([(0xfe493f924, 0), (0x410, 14), (0x208, 16), (0x82, 20), (0x41, 22)], [(0x1040000, 14), (0x2080000, 16), (0x8200000, 20), (0x10400000, 22)])],qep,q27),([([(0xfecd3f9a5, 0), (0x2, 5), (0x200000, 7), (0x400, 9), (0x10, 14), (0x200, 16), (0x8, 21)], [(0x40, 5), (0x10000000, 7), (0x80000, 9), (0x40000, 14), (0x2000000, 16), (0x1000000, 21)])],qi5,q3k),([([(0xfe493f924, 0), (0x1000000, 1), (0x10, 2), (0x80000, 3), (0x40000, 10), (0x80, 14), (0x2, 17), (0x40, 21), (0x1, 24)], [(0x400, 1), (0x8, 3), (0x2000200, 6), (0x400000, 12), (0x200000, 17), (0x10000000, 21), (0x8000000, 26)])],qfg,q2a),([([(0xfe493f924, 0), (0x8000000, 1), (0x40000, 3), (0x200002, 6), (0x40, 12), (0x200, 15), (0x1, 19), (0x8, 22)], [(0x80, 1), (0x1000000, 2), (0x10, 3), (0x80400, 10), (0x2000000, 15), (0x400000, 19), (0x10000000, 24)])],qev,q3d),([([(0xfe5b3fd26, 0), (0x10, 3), (0x40000, 9), (0x200, 13), (0x8, 16), (0x40, 22), (0x1, 25)], [(0x80, 3), (0x8000000, 9), (0x400000, 13), (0x80000, 16), (0x10000000, 22), (0x2000000, 25)])],qf0,q25),([([(0xff49bf96c, 0), (0x400000, 3), (0x1, 9), (0x80, 11), (0x400, 14), (0x2, 20), (0x10, 23)], [(0x2000000, 3), (0x200, 9), (0x40000, 11), (0x1000000, 14), (0x200000, 20), (0x8000000, 23)])],qie,q3g),([([(0xfe493f924, 0), (0x200, 1), (0x1, 3), (0x80008, 6), (0x400, 12), (0x10, 17), (0x80, 21), (0x2, 26)], [(0x2000000, 1), (0x40, 2), (0x400000, 3), (0x10000000, 10), (0x200000, 14), (0x40000, 17), (0x8000000, 21), (0x1000000, 24)])],qd7,q11),([([(0xfe493f924, 0), (0x40, 1), (0x400000, 2), (0x2, 3), (0x201, 10), (0x400, 15), (0x8, 19), (0x10, 24)], [(0x10000000, 1), (0x200000, 3), (0x8000080, 6), (0x40000, 12), (0x1000000, 15), (0x80000, 19), (0x2000000, 22)])],qbv,q17),([([(0xfe697fb34, 0), (0x80000, 5), (0x8, 7), (0x40, 15), (0x80, 20), (0x1, 22), (0x2, 27)], [(0x1000000, 5), (0x400, 7), (0x200000, 15), (0x8000000, 20), (0x400000, 22), (0x10000000, 27)])],qd6,q1k),([([(0xfe493f924, 0), (0x8, 21), (0x10, 23), (0x1, 25), (0x2, 27)], [(0x2000080, 3), (0x1000040, 5), (0x10000400, 7), (0x8080200, 9), (0x40000, 11), (0x400000, 13), (0x200000, 15)])],qbj,q14)]
def qz5 := q16m qf8
set_option maxHeartbeats 0 in
theorem qxy : qox q1eu q10n 36 qz5 := q4o (by decide +kernel)
def qrq := q3f q1eu q10n qzo qjf qjj 4 15 25 qpn qz5 qza qns q13j
def qmk (t : Nat) : Bool := let s := qsk q5o 9 1 t; !q5g qcg s.2.2.1 || q1iw q1eu q10n qzo (q2x q166) s || q1td 25 qpn qz5 qza 0 t s
set_option maxHeartbeats 0 in
theorem q8z : qs6 0 256 qmk = true := by decide +kernel
theorem qym : qdy q1eu q10n qzo (q4c q10n q166) qcg (q1td 25 qpn qz5 qza 0) q5o 9 1 = true := ql (fun _ => qb (by decide +kernel)) q8z
set_option maxHeartbeats 0 in
theorem qqj : qs6 0 16 qrq = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qkf : qs6 16 9 qrq = true := by decide +kernel
theorem qgh : qs6 0 25 qrq = true := (@q4n 0 16 9 qrq qqj qkf)
theorem qo8 : qs6 0 25 qrq = true := qgh
theorem qz4 : q1tq q166 := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qrm) q100) qxr) qu8) qtm) q10c) quy) qz2
set_option maxHeartbeats 0 in
theorem qvy : q1u6 1 q1eu q5o q10n 10 := q1tx qxy q125 qz4 qym (q95 (q9 q1eu q10n qzo qjf qjj 4 15 25 qpn qz5 qza qns q13j (by decide +kernel)) qo8)
def q1a7 := 0x1b6db01b
abbrev q1i8 := q1uh &&& q1a7
abbrev q5s := q48 q1a7 q1ug [0,2,3,6,7,9,10,4]
def qk9 : Array (Nat × Nat × List Nat × Nat × Nat) := #[q1o7,q1sm,q1lz,q163,q188,q1bc,q1q9,q1or,q1au]
abbrev q15c : List (Nat × Nat × List Nat × Nat × Nat) := qk9.toList
def qj8 : Array Nat := #[0x3350233223531111511311311511310111133055303111110,0x35032531513138538813000,0x3213183810,0x35002515113150181305110,0x1100110110,0x33523025511111511133055083111,0x3322111131101131111105303111110,0x33321318001,0x22222322231111211311211211311111220223311001110,0x22323121312823812000,0x23213128,0x222223222320122331211211311111,0x23232112311,0x22323023212311200223310,0x232312912311,0x2323121319123112100100,0x22226252225121011211511211210115111122020255111110,0x22652521021512828851112000,0x22521512881,0x2525128850,0x2225521015121018512005110,0x222511519101851,0x75510185510,0x2225251215191210512001100,0x2551510881,0x222252551121011115122008255111,0x7755255100108255,0x2225522251111210115100120255110,0x22225222522302223353224221454013312202250533440,0x252532353942540320400,0x292323328,0x22220222122322233312202208533,0x2323390,0x2235222533122145413322505440,0x222325022523022353210121513121210151013101111420020503100110,0x222502252323532020532121051131011,0x22252520205120200,0x222505123035320703,0x30307,0x232302012103111,0x30000080,0x200080000,0x22232525202015121215111200208100,0x2220212323312101210113120080101,0x207203233100080,0x222505123203153210115131208003100,0x705503203153008003,0x32031131080100,0x22522503223531121051031100000310,0x22252253112151312151111400010110,0x2232231121310121013111002010010]
def qtp : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,12,13,19,3,16,22,24,25,0,0,0,18,1,15,21,4,27,28,18,18,18,18,18],rfl⟩
def qoe := (0xe06436190a86424190086438180d86024180086038160a85824160205838130d84c2a130904c02130e0401e1002040020d090301e0c0d80c2a030900c1e030200c02030e0002400020000200,34)
def qao := q47 q5s []
def qxg := q7x 0x88400211411000f8c003d1782000003b1000e84003735d2000002c2000ac541a530008c800203000000f1000000708ba9520005040013100048472000166000000a10002442a005 0x1799a2701c5c668b0ca130082f9405c6809404161a0240104c050998d13ca02503448038cb1318ca63064c5a680accd1519429041500528c071031a9e0353c65085900f9941d04134650580a498089a3343006a60cd0a81a120102cc80541009b201204036c8064cd0b82094035220223807050080e0401866a2810078208d01d1603824044399b040290402213100162006c400a6500c0a40808a20fd381ea403b4406e800bd 11 4 12 6 1 4
def q1am := qqk 6 18 0x3132394c8d9323940b8d02e3408cd02c3348cca230418c0a63940918d2603490072401c8c3f40640758d6032874ca1e041743d4064044cd1a33444cd18041459015040540d51640481012011443b4004124100e01d24cd4c01c24100a0112437403361f1001328071004029071002011042f40
def q12g := qgx q1a7 34 (qj7 q5s 0xff800000001e0e000000000fc3e01f100007800303c01ff000000003f000000003ff 0xc646208221130a02a622311d0022011011111082210c4c6098400001110022213033 34) 8 q1am
def qm7 := q1fo q1a7 q5s 8 1 q1am
def qzx := q3f q1a7 q1i8 qtp qk9 qj8 4 15 51 qm7 #[] qxg qoe q12g
def qof (t : Nat) : Bool := let s := qsk q5s 8 1 t; !q5g qao s.2.2.1 || q1iw q1a7 q1i8 qtp (q2x q15c) s || q1td 51 qm7 #[] qxg 0 t s
set_option maxHeartbeats 0 in
theorem q7o : qs6 0 256 qof = true := by decide +kernel
theorem qy4 : qdy q1a7 q1i8 qtp (q4c q1i8 q15c) qao (q1td 51 qm7 #[] qxg 0) q5s 8 1 = true := ql (fun _ => qb (by decide +kernel)) q7o
set_option maxHeartbeats 0 in
theorem qo0 : qs6 0 16 qzx = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qkq : qs6 16 16 qzx = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qk2 : qs6 32 16 qzx = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qiy : qs6 48 3 qzx = true := by decide +kernel
theorem qf1 : qs6 0 51 qzx = true := (@q4n 0 32 19 qzx (@q4n 0 16 16 qzx qo0 qkq) (@q4n 32 16 3 qzx qk2 qiy))
theorem qnx : qs6 0 51 qzx = true := qf1
theorem qxl : q1tq q15c := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qz2) q18n) q16n) qz7) qvt) qtx) q16o) q127) q1fy
set_option maxHeartbeats 0 in
theorem qte : q1u6 1 q1a7 q5s q1i8 9 := q1tx (qmp (m:=q1a7) (g:=q1i8) (w:=36)) q1a6 qxl qy4 (q95 (q9 q1a7 q1i8 qtp qk9 qj8 4 15 51 qm7 #[] qxg qoe q12g (by decide +kernel)) qnx)
def q1bf := 0x1d74075d
abbrev q1fq := q1uh &&& q1bf
abbrev q8a := q48 q1bf q1ug [0,1,3,6,8,9,10,4]
def q1h5 := (1,q1bf,q8a,9,q1fq)
def q1f7 : List (Nat × Nat × List Nat × Nat × Nat) := [q1p0,q13y,q18t,q1gj,q138,q1hl]
def qze : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,3,9,10,22,24,26,0,0,0,0,0,6,18,2,8,20,21,4,27,28,6,6,6],rfl⟩
def qov := (0xe068361a04068041a0e06036180906038160a858081604028080a0a82410090a80c0403090000400,18)
def qa9 := q47 q8a []
def qt7 := q7x 0x19 0x71c0eb 3 1 10 1 1 1
def q14z := qqk 2 12 0xc713ac
def q1c0 := qgx q1bf 18 (qj7 q8a 0xfe00007c0000f3c0000e00c0700003c0000f 0xcd0022540448a0c095020080a2a202404145 18) 8 q14z
def qqn := q1fo q1bf q8a 8 1 q14z
def qv8 := qfz q1bf q1fq qze (q4c q1fq q1f7) 2 qqn #[] qt7 qov q1c0
def qpk (t : Nat) : Bool := let s := qsk q8a 8 1 t; !q5g qa9 s.2.2.1 || q1iw q1bf q1fq qze (q2x q1f7) s || q1td 2 qqn #[] qt7 0 t s
set_option maxHeartbeats 0 in
theorem q9q : qs6 0 256 qpk = true := by decide +kernel
theorem qxh : qdy q1bf q1fq qze (q4c q1fq q1f7) qa9 (q1td 2 qqn #[] qt7 0) q8a 8 1 = true := ql (fun _ => qb (by decide +kernel)) q9q
set_option maxHeartbeats 0 in
theorem qqc : qs6 0 2 qv8 = true := by decide +kernel
theorem qm3 : qs6 0 2 qv8 = true := qqc
theorem qzz : q1tq q1f7 := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qrb) qu8) qxd) qsj) quw) q13v
set_option maxHeartbeats 0 in
theorem qy0 : q1u6 1 q1bf q8a q1fq 9 := q1tx (qmp (m:=q1bf) (g:=q1fq) (w:=36)) q11f qzz qxh qm3
def q13k := 0x1e78079e
abbrev q1f0 := q1uh &&& q13k
abbrev q8i := q48 q13k q1ug [0,1,3,7,8,9,10,4]
def q111 := (1,q13k,q8i,9,q1f0)
def q1fi (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75b71a6195c31024814503ce34c2c9288187155594013 6 i.val)
theorem qti : q1u6 1 q13k q8i q1f0 9 := q1uj q1fi qy0
def q1d0 := 0x2bac0aeb
abbrev q1fv := q1uh &&& q1d0
abbrev q94 := q48 q1d0 q1ug [0,1,3,6,7,9,11,4]
def q1a2 := (1,q1d0,q94,10,q1fv)
def q165 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de71d6da6585975544d24503ce34c28b2481c61050c2040 6 i.val)
theorem qxp : q1u6 1 q1d0 q94 q1fv 10 := q1uj q165 qvy
def q11y := 0x2db40b6d
abbrev q1eq := q1uh &&& q11y
abbrev q5i := q48 q11y q1ug [0,1,3,6,8,9,11,4]
def q1dk := (1,q11y,q5i,9,q1eq)
def q1h0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de71d6da6585975544d24503ce34c28b2481c61050c2040 6 i.val)
theorem qvf : q1u6 1 q11y q5i q1eq 9 := q1uj q1h0 qy0
def q1d8 := 0x2e02ebae
abbrev q1he := q1uh &&& q1d8
abbrev q6r := q48 q1d8 q1ug [0,1,2,7,8,9,11,4]
def q1f3 := (1,q1d8,q6r,9,q1he)
def q1hd (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de71b75a6195c31425815544d240c2892c818710f44e00d 6 i.val)
theorem qxw : q1u6 1 q1d8 q6r q1he 9 := q1uj q1hd qy0
def q1ge := 0x33cf3cc0
abbrev q17y := q1uh &&& q1ge
abbrev q6y := q48 q1ge q1ug [1,2,3,6,7,10,11,4]
def q19o := (1,q1ge,q6y,8,q17y)
def q194 : List (Nat × Nat × List Nat × Nat × Nat) := [q1er,q1aq,q1r5,q1nk,q1bd,q14p,q1ej]
def qxm : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[12,13,19,10,16,22,11,17,23,24,25,12,6,18,7,28,29,6,6,6,6,6,6,6],rfl⟩
def qq8 := (0x3a19038643a180906024170904c0e130e8440e0d090300c0c038280c0a,13)
def qbo := q47 q6y []
def qx6 := q7x 0x19 0x72809d 3 1 10 1 1 1
def q19f := qqk 2 12 0xca1274
def q1i2 := qgx q1ge 13 (qj7 q6y 0xf0004800078d03060700078003 0xa1050800008521c68e20000857 13) 7 q19f
def qqi := q1fo q1ge q6y 7 1 q19f
def qtk := qfz q1ge q17y qxm (q4c q17y q194) 2 qqi #[] qx6 qq8 q1i2
def qo1 (t : Nat) : Bool := let s := qsk q6y 7 1 t; !q5g qbo s.2.2.1 || q1iw q1ge q17y qxm (q2x q194) s || q1td 2 qqi #[] qx6 0 t s
set_option maxHeartbeats 0 in
theorem q8k : qs6 0 256 qo1 = true := by decide +kernel
theorem qwb : qdy q1ge q17y qxm (q4c q17y q194) qbo (q1td 2 qqi #[] qx6 0) q6y 7 1 = true := ql (fun _ => qb (by decide +kernel)) q8k
set_option maxHeartbeats 0 in
theorem qmo : qs6 0 2 qtk = true := by decide +kernel
theorem qmm : qs6 0 2 qtk = true := qmo
theorem qua : q1tq q194 := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qtd) quc) qz1) q17v) q1ap) q105) qyx
set_option maxHeartbeats 0 in
theorem qve : q1u6 1 q1ge q6y q17y 8 := q1tx (qmp (m:=q1ge) (g:=q17y) (w:=36)) q17u qua qwb qmm
def q15x := 0x36036db6
abbrev q1do := q1uh &&& q15x
abbrev q77 := q48 q15x q1ug [0,1,2,7,8,10,11,4]
def q137 := (1,q15x,q77,8,q1do)
def q10k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6d85d65544d17452d23d070428c24d6411c60ce682200 6 i.val)
theorem qt9 : q1u6 1 q15x q77 q1do 8 := q1uj q10k qxk
def q1dn := 0x3cf00f3c0
abbrev q176 := q1uh &&& q1dn
abbrev q76 := q48 q1dn q1ug [1,2,4,6,7,8,9,5]
def q1ax := (1,q1dn,q76,9,q176)
def q1hm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e275c5d654e2146a04cc19261e44d1d065f2ca1440c204f2406e1 6 i.val)
theorem qyc : q1u6 1 q1dn q76 q176 9 := q1uj q1hm qte
def q1be := 0x5d75d7000
abbrev q1ca := q1uh &&& q1be
abbrev q8j := q48 q1be q1ug [2,3,4,6,7,8,10,5]
def q18p := (1,q1be,q8j,9,q1ca)
def qlg : Array (Nat × Nat × List Nat × Nat × Nat) := #[q1cc,q13o,q1it,q10r,q1ks,q1fs]
abbrev q146 : List (Nat × Nat × List Nat × Nat × Nat) := qlg.toList
def qjy : Array Nat := #[0x412082492124920985249249444a,0x5a000001049224a2,0x140092,0x1681248a2,0x16000084924829249244a,0x2800080024909248a,0x2d00400024248a,0x5a0012484110a88a,0xb45165121b0a88a,0x186d80c00db00000b2492494d249241044a,0x30db01801b60208b249249,0xed0d9,0x2b000449249,0x140002249,0x168009,0xc0b5b0db600019249,0x140600249,0x1bb5801925a40a,0x3d8001925a48a,0x6c0606c0065a48a,0xed6cb48a,0x2d48a,0x18b7648a,0x768768a1969540a,0x15860024924a49241044a,0x501800124a49040a,0x1680c000129040a,0x360300300070410410464104106168208208288a,0xc001801c104824641061,0x140120824061,0x5000,0x36050000e41008c8241061,0x1b000019048,0x24108221,0x2,0x28000,0x1b0280039040206824104a2,0x1208820a2]
def qt6 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[12,24,13,19,25,26,16,22,31,32,12,12,18,14,20,28,30,34,18,18,18,18,18,18],rfl⟩
def qpu := (0x44200f08038200a0801c201107c3c1f110683c1a0e068281a0706838190f06038180a06024180706044160f05838160a05824160a04c2413110403c100e0402410070401c0d0f030380c090301c0c,35)
def qe5 := q47 q8j []
def qup := q7x 0xdcc00000000035200000d068c98a5188e0200000001d300000001c10000000000610f9000e10000034400000b215805 0x12ca061328ba6388650101941d940c7e9b9313314a6de642bec69718a121a023336446547c100f01b1c0282cc6838070680e1562a2003c30070a3140b01c2d28055900a314109401d26a358d4631a0b62a3588266504c4a01793626c6c498a88b148f01e140380cca0118f0363404668231083c9a866420ac6c118d009951b0ef921dd003b448758006f 10 4 12 6 1 4
def q1ih := qqk 6 18 0x94094d01c33670ca9c94080ca20040700d9c940740a1c0ef03104a9412a500a9362a5014640518a14636298a8a6292a501001e2a4d4b6352d8d0b62a2c070a0eb031081935059081636058d0163408cd0232a041bc0
def q12b := qgx q1be 35 (qj7 q8j 0xfe000000000007cf83e7c00000030400c100007c001e03ff800000000fe000000003ff 0xc784306114a9450a1060c51418800000000428492a9440941021040861e21040820031 35) 8 q1ih
def qn3 := q1fo q1be q8j 8 1 q1ih
def qih (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8d48564d274e6d034c5e05627de45a3dc6582ca2481c61440c2040 6 i.val)
def q2c (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8d48564d274e6d034c5e05627de45a3dc6582ca2481c61440c2040 6 i.val)
def qf3 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xa28a28fff, 0), (0x410000, 10), (0xc3000, 12), (0x104000, 14)], [(0x104000000, 10), (0xc3000000, 12), (0x410000000, 14)])],qih,q2c)]
def qwn := q16m qf3
set_option maxHeartbeats 0 in
theorem quu : qox q1be q1ca 36 qwn := q4o (by decide +kernel)
def q103 := q3f q1be q1ca qt6 qlg qjy 3 7 38 qn3 qwn qup qpu q12b
def qmx (t : Nat) : Bool := let s := qsk q8j 8 1 t; !q5g qe5 s.2.2.1 || q1iw q1be q1ca qt6 (q2x q146) s || q1td 38 qn3 qwn qup 0 t s
set_option maxHeartbeats 0 in
theorem q9b : qs6 0 256 qmx = true := by decide +kernel
theorem qsp : qdy q1be q1ca qt6 (q4c q1ca q146) qe5 (q1td 38 qn3 qwn qup 0) q8j 8 1 = true := ql (fun _ => qb (by decide +kernel)) q9b
set_option maxHeartbeats 0 in
theorem qot : qs6 0 16 q103 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qlp : qs6 16 16 q103 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qlr : qs6 32 6 q103 = true := by decide +kernel
theorem qfd : qs6 0 38 q103 = true := (@q4n 0 16 22 q103 qot (@q4n 16 16 6 q103 qlp qlr))
theorem qm4 : qs6 0 38 q103 = true := qfd
theorem qyq : q1tq q146 := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qzt) q187) qu1) qvj) qv1) qv7
set_option maxHeartbeats 0 in
theorem qvr : q1u6 1 q1be q8j q1ca 9 := q1tx quu q1ef qyq qsp (q95 (q9 q1be q1ca qt6 qlg qjy 3 7 38 qn3 qwn qup qpu q12b (by decide +kernel)) qm4)
def q11q := 0x6c06db01b
abbrev q1h2 := q1uh &&& q11q
abbrev q9h := q48 q11q q1ug [0,2,3,6,7,9,10,5]
def q1c8 := (1,q11q,q9h,9,q1h2)
def q1h7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e075c6da6585d444e2d354a59224d3c840c1df84689e1410c2100 6 i.val)
theorem qxn : q1u6 1 q11q q9h q1h2 9 := q1uj q1h7 qsz
def q1gv := 0x74075d01d
abbrev q18q := q1uh &&& q1gv
abbrev q7g := q48 q1gv q1ug [0,2,3,6,8,9,10,5]
def q1i9 := (1,q1gv,q7g,9,q18q)
def q15g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8df75c6da6627a06215d64944d544d2ca2481d030e18f144002043 6 i.val)
theorem qyi : q1u6 1 q1gv q7g q18q 9 := q1uj q15g qy0
def q1ez := 0x75d01d740
abbrev q1c9 := q1uh &&& q1ez
abbrev q7m := q48 q1ez q1ug [1,2,4,6,8,9,10,5]
def q1gu := (1,q1ez,q7m,10,q1c9)
def q15p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8df7595d655e8948214d871269b44d2c71440cc40238f046280209 6 i.val)
theorem qv6 : q1u6 1 q1ez q7m q1c9 10 := q1uj q15p qvy
def q1hn := 0x75d74001d
abbrev q14t := q1uh &&& q1hn
abbrev q9o := q48 q1hn q1ug [0,3,4,6,8,9,10,5]
def q1bq := (1,q1hn,q9o,9,q14t)
def qjd : Array (Nat × Nat × List Nat × Nat × Nat) := #[q1gt,q15i,q1g9,q141,q116,q16r,q1p0,q15u]
abbrev q19g : List (Nat × Nat × List Nat × Nat × Nat) := qjd.toList
def qka : Array Nat := #[0x38358533522223222413145122468636355226446,0x1131153351120123222111111510112111133565226116,0x11311301112012322211133665226,0x3320030160133665,0x300,0x1112021626,0x1181133831112223202111111111211116860633226116,0x11111333111222320211111111121,0x1111110011111111,0x1813831585351201223202221111115101211601860663652616,0x1113315053512023202211151121,0x11150502111511,0x3203511151,0x8603835853502232022111151021,0x8603830010223222,0x1813831010112022322216086663626,0x773337357505575335272272022222676663360355226,0x7773765750557555272272022222,0x777300575055255,0x0,0x773373750575357272023252747433542476763603552646,0x73775075572720257474035424,0x7505574040354,0x40403,0x1080305010202020401010101060305]
def qrt : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,24,26,3,22,32,33,0,0,0,0,0,18,2,20,21,27,4,28,30,34,18,18,18],rfl⟩
def qpt := (0x110843c210d8842a21110803c200a08004200e068361a0a068041a0f06038180d86028180906044160a85828160905808160a80c08030100c3c000a8002400020000400,30)
def qb8 := q47 q9o []
def qur := q7x 0xe43b8b41800cc388ae1d8200150800000a0519400441804f84003a26c4c8800019 0x2e668366400b19a1d6530aac8015034098140c8cd024050716402899a0440a09c6800e04026194038070186800b32826b261298d01e6500d04c05020020c708ec50070347219a390c7408054056290199a38990004650180ff4487f3503f4521f7090f74087b4003d4421e6c90ef430773003b4c21d6e90df5086f3803744c1b6140bf4005f0402f4401760907f0303b9041bc020be0003f 11 5 12 5 4 5
def q1id := qqk 5 16 0x1fe066976696069517e005130512051117a0650a038e098a680b650b080a0fe0638806870ee0c5230544668365020be007e0
def q167 := qgx q1hn 30 (qj7 q9o 0xff0000000001f00f00003803fc0000000f807c03fe00000007c0000000ff 0xcc0840422211142304222200cc44214408885083180001221ba300440163 30) 8 q1id
def qqt := q1fo q1hn q9o 8 1 q1id
def qh6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8dc61a7db7627a06615d64944d54503ce34c2ca2481c6144002043 6 i.val)
def q3m (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8dc61a7db7627a06615d64944d54503ce34c2ca2481c6144002043 6 i.val)
def qgl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28217de7440836405d65154d24503ce34c2ca2481c615c69b058 6 i.val)
def q1v (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28217de7440836405d65154d24503ce34c2ca2481c615c69b058 6 i.val)
def qed (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8dc6987db7440806435d65124d54503ce34c2ca2481c616281e061 6 i.val)
def q37 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8c40037c27627a16605d64954d44503ce34c2ca2481c615c61b05a 6 i.val)
def qfx (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8c40037c27627a16605d64954d44503ce34c2ca2481c615c61b05a 6 i.val)
def q2e (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8dc6987db7440806435d65124d54503ce34c2ca2481c616281e061 6 i.val)
def qgu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8c40c07c275c6d865a5d65524d44503ce34c2ca2481c616285e060 6 i.val)
def q21 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8c40c07c275c6d865a5d65524d44503ce34c2ca2481c616285e060 6 i.val)
def qec (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8d481a7c27527986405d689c4c44503ce34c2ca2481c615585b043 6 i.val)
def q2q (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8d50e17db7540a065a5d61224dc4503ce34c2ca2481c615201e058 6 i.val)
def qf4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8d58437db7527806585d68844dc4503ce34c2ca2481c615480205a 6 i.val)
def q3n (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8d58437db7527806585d68844dc4503ce34c2ca2481c615480205a 6 i.val)
def qgn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8d26007de7556c36615d67044e24503ce34c2ca2481c6154682060 6 i.val)
def q2f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8d26007de7556c36615d67044e24503ce34c2ca2481c6154682060 6 i.val)
def qer : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0x8a2dbfff6, 0), (0x8040001, 3), (0x14000000, 6), (0x1000000, 9)], [(0x40200008, 3), (0x500000000, 6), (0x200000000, 9)])],qh6,q3m),([([(0xce2cfffe2, 0), (0x100100000, 1), (0x8, 23), (0x11, 24), (0x4, 25)], [(0x200200000, 1), (0x4000000, 23), (0x11000000, 24), (0x8000000, 25)])],qgl,q1v),([([(0x8a2cbffe2, 0), (0x100000, 1), (0x40000, 2), (0x8000000, 3), (0x10000000, 6), (0x4000000, 7), (0x1000000, 8), (0x8, 21), (0x10, 24), (0x4, 25), (0x1, 26)], [(0x200000, 3), (0x40000000, 28), (0x100000000, 29), (0x400000000, 30), (0x200000000, 33)])],qed,q37),([([(0x8a2cbffe2, 0), (0x40000, 3), (0x4, 28), (0x8, 29), (0x10, 30), (0x1, 33)], [(0x200000, 1), (0x100000, 2), (0x40000000, 3), (0x400000000, 6), (0x200000000, 7), (0x100000000, 8), (0x1000000, 21), (0x10000000, 24), (0x8000000, 25), (0x4000000, 26)])],qfx,q2e),([([(0x8baebffe2, 0), (0x1040000, 2), (0x4, 28), (0x18, 30), (0x1, 32)], [(0x4100000, 2), (0x40000000, 28), (0x600000000, 30), (0x100000000, 32)])],qgu,q21),([([(0x8a2cbffe2, 0), (0x100000000, 1), (0x1000000, 2), (0x4000000, 6), (0x40000, 10), (0x100010, 14), (0x1, 24), (0x4, 28)], [(0x40000008, 3), (0x10000000, 8), (0x400000000, 13), (0x200000, 17), (0x8000000, 25), (0x200000000, 30)])],qec,q2q),([([(0xaa3cbffe6, 0), (0x8000000, 3), (0x40000, 10), (0x200000, 13), (0x10, 16), (0x1, 26), (0x8, 29)], [(0x40000000, 3), (0x10000000, 10), (0x400000000, 13), (0x100000, 16), (0x4000000, 26), (0x100000000, 29)])],qf4,q3n),([([(0x8eacbffe6, 0), (0x200000, 7), (0x1000000, 9), (0x40010, 16), (0x8, 23), (0x1, 32)], [(0x10000000, 7), (0x200000000, 9), (0x400100000, 16), (0x4000000, 23), (0x100000000, 32)])],qgn,q2f)]
def qwl := q16m qer
set_option maxHeartbeats 0 in
theorem qxq : qox q1hn q14t 36 qwl := q4o (by decide +kernel)
def qtw := q3f q1hn q14t qrt qjd qka 4 15 25 qqt qwl qur qpt q167
def qme (t : Nat) : Bool := let s := qsk q9o 8 1 t; !q5g qb8 s.2.2.1 || q1iw q1hn q14t qrt (q2x q19g) s || q1td 25 qqt qwl qur 0 t s
set_option maxHeartbeats 0 in
theorem q8f : qs6 0 256 qme = true := by decide +kernel
theorem qta : qdy q1hn q14t qrt (q4c q14t q19g) qb8 (q1td 25 qqt qwl qur 0) q9o 8 1 = true := ql (fun _ => qb (by decide +kernel)) q8f
set_option maxHeartbeats 0 in
theorem qph : qs6 0 16 qtw = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qk1 : qs6 16 9 qtw = true := by decide +kernel
theorem qes : qs6 0 25 qtw = true := (@q4n 0 16 9 qtw qph qk1)
theorem qps : qs6 0 25 qtw = true := qes
theorem qzu : q1tq q19g := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qr4) q13v) qvn) qz0) qsd) qvx) qtu) qy1
set_option maxHeartbeats 0 in
theorem qzn : q1u6 1 q1hn q9o q14t 9 := q1tx qxq q1ao qzu qta (q95 (q9 q1hn q14t qrt qjd qka 4 15 25 qqt qwl qur qpt q167 (by decide +kernel)) qps)
def q13p := 0x79e780780
abbrev q1et := q1uh &&& q13p
abbrev q56 := q48 q13p q1ug [1,3,4,7,8,9,10,5]
def q181 := (1,q13p,q56,9,q1et)
def q11t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8de7585d24503ce34c2d970669b15f8848210d3582515047280209 6 i.val)
theorem qtl : q1u6 1 q13p q56 q1et 9 := q1uj q11t qsz
def q1gx := 0x9e70279c0
abbrev q122 := q1uh &&& q1gx
abbrev q8o := q48 q1gx q1ug [1,2,4,6,7,8,11,5]
def q1an := (1,q1gx,q8o,9,q122)
def q1b4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8a171b5d655e19460c4e021268e41f1cf64d2891440c20632c0751 6 i.val)
theorem qxb : q1u6 1 q1gx q8o q122 9 := q1uj q1b4 qte
def q1h3 := 0x9e79e7000
abbrev q152 := q1uh &&& q1h3
abbrev q5v := q48 q1h3 q1ug [2,3,4,6,7,8,11,5]
def q1d6 := (1,q1h3,q5v,9,q152)
def q13u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8a38607de71d6da6585975544d24113ce34c2ca2481c61440c2040 6 i.val)
theorem qzq : q1u6 1 q1h3 q5v q152 9 := q1uj q13u qvr
def q1bp := 0xb6d02db40
abbrev q19w := q1uh &&& q1bp
abbrev q6h := q48 q1bp q1ug [1,2,4,6,8,9,11,5]
def q19h := (1,q1bp,q6h,10,q19w)
def q1c7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x89f7195d655e8d48214d875269b40d2871440cc44238f0462c0209 6 i.val)
theorem qw8 : q1u6 1 q1bp q6h q19w 10 := q1uj q1c7 qvy
def q10d := 0xb6db4002d
abbrev q1im := q1uh &&& q10d
abbrev q7w := q48 q10d q1ug [0,3,4,6,8,9,11,5]
def q14r := (1,q10d,q7w,9,q1im)
def q173 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8a38607de71d6da6585975544d24503ce34c2ca2481c61050c2040 6 i.val)
theorem qrl : q1u6 1 q10d q7w q1im 9 := q1uj q173 qzn
def q1hz := 0xbae02eb80
abbrev q16i := q1uh &&& q1hz
abbrev q78 := q48 q1hz q1ug [1,2,4,7,8,9,11,5]
def q15t := (1,q1hz,q78,9,q16i)
def q1bv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x89e7185d65544d240c29974669b15f8c48210cd44238f0472c0209 6 i.val)
theorem qwy : q1u6 1 q1hz q78 q16i 9 := q1uj q1bv qsz
def q1fe := 0xcf3000cf3
abbrev q1a0 := q1uh &&& q1fe
abbrev q6j := q48 q1fe q1ug [0,1,4,6,7,10,11,5]
def q1ha := (1,q1fe,q6j,8,q1a0)
def q12t : List (Nat × Nat × List Nat × Nat × Nat) := [q1db,q1g2]
def q106 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,24,25,10,11,31,0,0,0,0,0,0,6,1,7,4,28,5,29,30,34,35,6,6],rfl⟩
def qnm := (0x0,0)
def qe3 := q47 q6j []
def qz3 := q7x 0x0 0x0 2 1 1 1 1 1
def q1a8 : Nat → Nat × Nat := fun _ => (0,0)
def q19i := qgx q1fe 0 (qj7 q6j 0x0 0x0 0) 7 q1a8
def qmb := q1fo q1fe q6j 7 1 q1a8
def q10b := qfz q1fe q1a0 q106 (q4c q1a0 q12t) 0 qmb #[] qz3 qnm q19i
def qqv (t : Nat) : Bool := let s := qsk q6j 7 1 t; !q5g qe3 s.2.2.1 || q1iw q1fe q1a0 q106 (q2x q12t) s || q1td 0 qmb #[] qz3 0 t s
set_option maxHeartbeats 0 in
theorem q6l : qs6 0 256 qqv = true := by decide +kernel
theorem qwu : qdy q1fe q1a0 q106 (q4c q1a0 q12t) qe3 (q1td 0 qmb #[] qz3 0) q6j 7 1 = true := ql (fun _ => qb (by decide +kernel)) q6l
theorem qp5 : qs6 0 0 q10b = true := rfl
theorem qzm : q1tq q12t := qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qx5) qvk
set_option maxHeartbeats 0 in
theorem qt8 : q1u6 1 q1fe q6j q1a0 8 := q1tx (qmp (m:=q1fe) (g:=q1a0) (w:=36)) q170 qzm qwu qp5
def q183 := 0xf3c03c03c
abbrev q1f6 := q1uh &&& q183
abbrev q5c := q48 q183 q1ug [0,2,4,8,9,10,11,5]
def q128 := (1,q183,q5c,8,q1f6)
def q1ac (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x75c7de69b8e26588215d65544d234c2ca2484501c638f144040083 6 i.val)
theorem qsc : q1u6 1 q183 q5c q1f6 8 := q1uj q1ac qt8
def q160 := 0xf3cf0003c
abbrev q115 := q1uh &&& q160
abbrev q6b := q48 q160 q1ug [0,3,4,8,9,10,11,5]
def q10m := (1,q160,q6b,8,q115)
def q113 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x75c7de69b8e26588214d24503ce34c2ca2485d61c6515144040083 6 i.val)
theorem qsn : q1u6 1 q160 q6b q115 8 := q1uj q113 qt8
def q1ad := 0x6db6db01b
abbrev q10u := q1uh &&& q1ad
abbrev q8m := q48 q1ad q1ug [0,2,3,4,6,7,9,10,5]
def q13a : List (Nat × Nat × List Nat × Nat × Nat) := [q1c8,q1au]
def qy9 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,12,24,13,19,25,3,16,22,31,33,0,18,1,15,21,27,4,28,30,34,18,18,18],rfl⟩
def qom := (0x0,0)
def qdl := q47 q8m []
def qry := q7x 0x0 0x0 2 1 1 1 1 1
def q18u : Nat → Nat × Nat := fun _ => (0,0)
def q18e := qgx q1ad 0 (qj7 q8m 0x0 0x0 0) 9 q18u
def qo4 := q1fo q1ad q8m 9 1 q18u
def qud := qfz q1ad q10u qy9 (q4c q10u q13a) 0 qo4 #[] qry qom q18e
def qny (t : Nat) : Bool := let s := qsk q8m 9 1 t; !q5g qdl s.2.2.1 || q1iw q1ad q10u qy9 (q2x q13a) s || q1td 0 qo4 #[] qry 0 t s
set_option maxHeartbeats 0 in
theorem q7e : qs6 0 256 qny = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3u : qs6 256 256 qny = true := by decide +kernel
theorem q24 : qs6 0 512 qny = true := (@q4n 0 256 256 qny q7e q3u)
theorem qtr : qdy q1ad q10u qy9 (q4c q10u q13a) qdl (q1td 0 qo4 #[] qry 0) q8m 9 1 = true := ql (fun _ => qb (by decide +kernel)) q24
theorem qpv : qs6 0 0 qud = true := rfl
theorem qyd : q1tq q13a := qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qz2) qxn
set_option maxHeartbeats 0 in
theorem qr9 : q1u6 1 q1ad q8m q10u 10 := q1tx (qmp (m:=q1ad) (g:=q10u) (w:=36)) q11w qyd qtr qpv
def q140 := 0x6db6db6c0
abbrev q10t := q1uh &&& q140
abbrev q7y := q48 q140 q1ug [1,2,3,4,6,7,9,10,5]
def q1g7 := (1,q140,q7y,10,q10t)
def q1ix (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8de8607e275255a4d65d86d465c44c3ce3502c81440c20462401ca 6 i.val)
theorem qux : q1u6 1 q140 q7y q10t 10 := q1uj q1ix qr9
def q17s := 0xf7df4003d
abbrev q12c := q1uh &&& q17s
abbrev q6q := q48 q17s q1ug [0,3,4,6,8,9,10,11,5]
def q17a := (1,q17s,q6q,10,q12c)
def ql8 : Array (Nat × Nat × List Nat × Nat × Nat) := #[q1kb,q1ho,q1cs,q1e4,q1r5,q10m,q1s5,q141,q1bq,q14r]
abbrev q130 : List (Nat × Nat × List Nat × Nat × Nat) := ql8.toList
def qlb : Array Nat := #[0x24244622622222222432266622044324244224404,0x11111611611111111111111111111111661180,0x1111161161111155111111111,0x111113233601336226132132011121334312240144224,0x1131313360133664132132012121,0x113101336016164,0x10501,0x8000111,0x11111111606666,0x131312121323360133362261321320121212261233733112211666622533433112240114644224111,0x1313123313360133666413213201212261337331111116666225,0x11310133601661664337551111116666,0x10501776655111111]
def qyv : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,24,26,3,22,23,32,33,0,0,0,0,18,2,20,21,27,4,28,5,29,30,34,35],rfl⟩
def qqz := (0x46210f08436210a88446200f080282001080381a0d868281a010683c180e86024181185c28170905c0a170a8582a030200c3c00090000a00,25)
def q9v := q47 q6q []
def quv := q7x 0xc1b29b91007b6a5a4300392a05 0xc33436c802ccd1d4a62a640140681c0d2398f9701f0e02620c7c3014153340a050d1901219a040280403884c7408090913f8027c0c4f4809d8003f 8 3 12 4 3 3
def q16f := qqk 4 14 0x334ccd2c34a4fc31f604dc2860a142844f401c204843f0
def q1iv := qgx q17s 25 (qj7 q6q 0x1fe00000001e00000083c000301fe000000e03807f0000007c000001f 0x19812048805208040020c10060066100440a431062000488b64022049 25) 9 q16f
def qp1 := q1fo q17s q6q 9 1 q16f
def qig (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x75c61a7db8e27a06615d64944d54503ce34c2ca2481c6144002043 6 i.val)
def q35 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x75c61a7db8e27a06615d64944d54503ce34c2ca2481c6144002043 6 i.val)
def qfr (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28217de1440836405d65154d24503ce34c2ca2481c675c69b058 6 i.val)
def q3r (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28217de1440836405d65154d24503ce34c2ca2481c675c69b058 6 i.val)
def qht (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x75c6987db1440806435d65124d54503ce34c2ca2481c68e281e061 6 i.val)
def q1y (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x1440037c28e27a16605d64954d44503ce34c2ca2481c675c61b05a 6 i.val)
def qhr (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x1440037c28e27a16605d64954d44503ce34c2ca2481c675c61b05a 6 i.val)
def q3q (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x75c6987db1440806435d65124d54503ce34c2ca2481c68e281e061 6 i.val)
def qfv : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0x82dbfff6, 0), (0x8040001, 3), (0x34000000, 6), (0x1000000, 9)], [(0x40200008, 3), (0xd00000000, 6), (0x200000000, 9)])],qig,q35),([([(0xcc2cfffc2, 0), (0x100100000, 1), (0x8, 23), (0x31, 24), (0x4, 25)], [(0x200200000, 1), (0x4000000, 23), (0x31000000, 24), (0x8000000, 25)])],qfr,q3r),([([(0x82cbffc2, 0), (0x100000, 1), (0x40000, 2), (0x8000000, 3), (0x30000000, 6), (0x4000000, 7), (0x1000000, 8), (0x8, 21), (0x30, 24), (0x4, 25), (0x1, 26)], [(0x200000, 3), (0x40000000, 28), (0x100000000, 29), (0xc00000000, 30), (0x200000000, 33)])],qht,q1y),([([(0x82cbffc2, 0), (0x40000, 3), (0x4, 28), (0x8, 29), (0x30, 30), (0x1, 33)], [(0x200000, 1), (0x100000, 2), (0x40000000, 3), (0xc00000000, 6), (0x200000000, 7), (0x100000000, 8), (0x1000000, 21), (0x30000000, 24), (0x8000000, 25), (0x4000000, 26)])],qhr,q3q)]
def qu4 := q16m qfv
set_option maxHeartbeats 0 in
theorem qv3 : qox q17s q12c 36 qu4 := q4o (by decide +kernel)
def qya := q3f q17s q12c qyv ql8 qlb 4 15 13 qp1 qu4 quv qqz q1iv
def qqb (t : Nat) : Bool := let s := qsk q6q 9 1 t; !q5g q9v s.2.2.1 || q1iw q17s q12c qyv (q2x q130) s || q1td 13 qp1 qu4 quv 0 t s
set_option maxHeartbeats 0 in
theorem q7n : qs6 0 256 qqb = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3p : qs6 256 256 qqb = true := by decide +kernel
theorem q1w : qs6 0 512 qqb = true := (@q4n 0 256 256 qqb q7n q3p)
theorem qsx : qdy q17s q12c qyv (q4c q12c q130) q9v (q1td 13 qp1 qu4 quv 0) q6q 9 1 = true := ql (fun _ => qb (by decide +kernel)) q1w
set_option maxHeartbeats 0 in
theorem qqu : qs6 0 13 qya = true := by decide +kernel
theorem qn9 : qs6 0 13 qya = true := qqu
theorem qt0 : q1tq q130 := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qrl) qzn) qsd) q144) qsn) q1ap) qyg) qtf) qwf) q1ex
set_option maxHeartbeats 0 in
theorem qrh : q1u6 1 q17s q6q q12c 10 := q1tx qv3 q1hk qt0 qsx (q95 (q9 q17s q12c qyv ql8 qlb 4 15 13 qp1 qu4 quv qqz q1iv (by decide +kernel)) qn9)
def q135 := 0x3befbefb
abbrev q17x := q1uh &&& q135
abbrev q8q := q48 q135 q1ug [0,1,2,3,6,7,9,10,11,4]
def q14b := (1,q135,q8q,11,q17x)
def q148 : List (Nat × Nat × List Nat × Nat × Nat) := [q16c,q19o,q14d,q1pw,q1s1,q1a2]
def qxe : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,12,13,19,3,9,10,16,22,11,17,23,6,18,1,7,15,21,4,5,27,28,29,6],rfl⟩
def qnq := (0x3a190d8642a190386402190e8603618090602a170905c0a170904c0e130e8440e0d00834240c030300e0b0302c0a0b078241e030200c0800,25)
def qda := q47 q8q []
def qvv := q7x 0x680c1 0x6c84bd30b1a027b 5 2 12 2 1 2
def q156 := qqk 3 15 0x6427e9858d093d8
def q19s := qgx q135 25 (qj7 q8q 0x3fc000001c870000000000003be06c000e018100f8000003e000000f0000007 0x3181001084810000001b140030602c8002a1a021d08000000304029c0104213 25) 10 q156
def qpm := q1fo q135 q8q 10 1 q156
def qs0 := qfz q135 q17x qxe (q4c q17x q148) 4 qpm #[] qvv qnq q19s
def qnp (t : Nat) : Bool := let s := qsk q8q 10 1 t; !q5g qda s.2.2.1 || q1iw q135 q17x qxe (q2x q148) s || q1td 4 qpm #[] qvv 0 t s
set_option maxHeartbeats 0 in
theorem q9j : qs6 0 256 qnp = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2z : qs6 256 256 qnp = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3a : qs6 512 256 qnp = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3j : qs6 768 256 qnp = true := by decide +kernel
theorem q2i : qs6 0 1024 qnp = true := (@q4n 0 512 512 qnp (@q4n 0 256 256 qnp q9j q2z) (@q4n 512 256 256 qnp q3a q3j))
theorem qs1 : qdy q135 q17x qxe (q4c q17x q148) qda (q1td 4 qpm #[] qvv 0) q8q 10 1 = true := ql (fun _ => qb (by decide +kernel)) q2i
set_option maxHeartbeats 0 in
theorem qlx : qs6 0 4 qs0 = true := by decide +kernel
theorem qqr : qs6 0 4 qs0 = true := qlx
theorem qrj : q1tq q148 := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qxp) q12s) q159) qu0) qve) qus
set_option maxHeartbeats 0 in
theorem qwz : q1u6 1 q135 q8q q17x 11 := q1tx (qmp (m:=q135) (g:=q17x) (w:=36)) q17r qrj qs1 qqr
def q1bx := 0x3df7df7d
abbrev q126 := q1uh &&& q1bx
abbrev q8h := q48 q1bx q1ug [0,1,2,3,6,8,9,10,11,4]
def qji : Array (Nat × Nat × List Nat × Nat × Nat) := #[q1qp,q1s1,q1s3,q1oa,q1cs,q10s,q1f1,q16c,q13r,q138,q13q,q13m,q1r5,q1op,q1dk,q19t]
abbrev q18v : List (Nat × Nat × List Nat × Nat × Nat) := qji.toList
def qlj : Array Nat := #[0x14aa2140a5008521c84214a4294a0280853948521484210e5294a422524200843a4a5490a9,0x2114421081210800a884208410842220484084221082121401210a4204212102120444204a4,0x422884084242108110824208412102108484084212048408884,0x108a2108409042084212102108841210a42042120444204a4,0x14aa2948a290a4390e42148521484394844a48901087490a9,0x228842104a108822288410842210442084221042208842,0x84510810848420544210420908111024210210848109024110842108110841210800902109084,0x42008420084108222048408421204842908108424088840948421081210210844211084,0x10241082420421210a4204211108129084210210844211084,0x1082110421104212042108824,0x42282a20082104440908108424090852102108422210252108420484200210844211084,0x531401084a53042528026004c5294213042509426294a1284c108021294c6494a632401484a5494a9,0x531401304a5084a500021314a50940109425098a5284a500420084a5,0x84a00842520421084210b821084250842108425084410842108421,0x1a10842e0840108424084410842108421,0x210842e0848120821,0xa628026304a5298c1294a1094a06b82d084c529425694256940109425,0x108a00884110842104a5108211144208841,0x4211da21082208841,0x76b5ae6b82d705a12b825694256940109425,0x422802210442108412942111442084420844210822108411344008441,0x2109ad104410884110822108411344008441,0x12802129025094200842128421088220842108401705a108421,0x380008481084220882108401705a108421,0x680200940128021284a5284a500420084a5,0x1044034810908120484090840908e08481,0x340108021084812082108421085c108021,0x6b4010000210405694a529421295a5700a5,0x2128021084a1084210842108421084a108420084212842108421084210842921021480214842908422,0x425004210942108421084210842508421084210a4840a42108422,0x1084210848108421085240a42108422,0x10842108421004210802408421084210842149021480214842908422,0x84210842108481204214a42902422,0x42500421094210842508021084a108421084210842108421084200842108524205210842110429,0x2108021204210842108421084210840108429205210842110429,0x842409021084210852908829,0x608021300a0084c1094252942509821004252a4a632401484a5494a9,0x2102609021210213108409084090260848120884210862002409084,0x1084210840108424090210842108421084010a4890a40908829,0x42120108484a040111201200242c89109021096242088109021084b4210921108480440088b49109,0x4212012049208022240000848591225804212c48411024004210968,0x4212011ce2491081252410044481c28084859122318625c1601084b,0x8520084210842108524084210852108421,0x2109da10842108421,0x1dae735c01385012da2318625c1601084b,0x852008421084210852408421484210842108421084210860100421,0x421834210842108421084210860100421,0x4400824208242084020802088440842108422088421060208842,0x3810008020b42108421088221060208842,0x4000100025804b008425a1024004210968,0x285ad6b441009a0121024204868842,0x68202080401084200841104420884170842,0x39a0080050844d5c16b3850e43968,0x408001090058042408425a102120421096849108480440088b49109,0x840902688201090042048408481084509129221090088011109,0x82208822100421080210841108221044210884210440088008444,0x630c6331cc319ce01980631ce5298c338063318a31986330cc7318cb39ca632c0358ce7598cb,0x630cc339ca319ce000cc639ca53806700c663146600c66198e6,0x21084210842108e510847108421084210842108421404010842,0x10842108421084420842109c2108421,0x18c2309ce410c24114210846119c601842318c221046308461,0x6308c202082411421084631846210461,0x108421084250842728421384210842108421084210c02008421,0x6309c8338ce300c23394210842119c631044210ce3,0x1906419ce10842118c62108e3,0x18c230808108c0110ce411c21088670042318c231082108ce3,0x630842338c430904510c2118467180231802318c21184630846118d6439063580210846b08842,0x630842338c4309042084631842118463590e41ac2108842,0xc6108460188241144308463184611846118d6420c6b0042108842,0x630842338c2308ce300867208a2184433802118c610842119c631ac8720d611842108842,0x318421184433904710c2118c611842338c63590835842108842,0x318421180610846300867208e2184433802118c61184610846718c6b21063580235842108842,0xa60842529820094a00980231ca211822084c52842608405004a7284c5294a0084c108447284a5,0xa6084253042009421300463944230441098a5084c1080a0094e5,0xa60842530420094213044639442304e1,0x4210842109021084812082108481,0x10842108421084210842108420084250842108422108210844108821,0x21084210842108421084411082108441,0x4210842108420084a1084421042110421084210842108441,0x84210842208841084210842108441,0x2108421084a10842008822104210882108421084210842008441,0xa60842529820094213044639442304e1098a52940109821088e5,0x8421090212042109024104210902108424080210842108481,0x108421094210842108421084200842508421084421042108821104210842508021084210842108441,0x8421084a1084210842108822104210882108425080210842108441,0x8421084a108420084a10042210821088210842108421084220842109420084210842208421,0x421084210844210421084210842110421084210842208421,0x2108421284220884108421084210844108421284010842208421,0x10842108021084210802110841084220842108421084210882108421084210842208421,0x42108425084a108420088221042108821084210842108420084410842128401084210842208421,0x14c500481304c52982009085004c0118e4288a23042200421210a509026088202802229ca13148528025098230802311ca1294c6490a4298c9004240042108442110a9,0x48008424084810908120021080240802108881084220842408422084210802208424080210842110421,0x4210848121024084200842208422084211042108041,0x4210842109024204810842208821,0x108481208210842110441,0x4800842408421204240848409021084222044108421090200842108441,0x48120481684410842108441,0x9001084812048120022104210848108441104210842110421,0x1200211082109022088210842110421,0x41204411042110421,0x90240082109021088220842110421,0x2400481084812004120421084240842208441084810042110421,0x24004820902109022088210902110421,0x24004810808100444088210902208422084240842110421,0x81a110481104211042110421,0x120480004010b421088240842208421004410842110421,0x298a009826294810048500001118e4288a10842200421210a509042088202844539426290a5094ae08c2008c47284a5,0x48020424085c109021110410844108440084241042108441,0x48020481204210848208421,0x6848208421,0x2e0344108441088012082108441,0x120024084240882108081084222044108441084817042108441,0x240902410824088210902e08441,0x4088210b42208422085c108441,0x120081090410848100424104210842109021704410842100421,0x4410842208424085c110421,0x344109041084210842e1042108021,0x2400481004011104108440084240882108821090217042110421,0x10082209022084220842e10421,0x9001210200804120441084240882108022084240b82110421,0x3400080013b44508421100212102410822080a1114e5294252b82100447284a5,0x24004810842408021084240842008882084220842200421204210842208484090040848108422,0x24004810848108481004210848108421090812002120422,0x42108821084212102408422,0x2d08424084210848009022,0x24004810848100422208210882109021104242102108422,0x842210421088212108108422,0xd10421104810882408422,0x42108420088410880108422084840908108422,0x4210042068821088211002408421088212008408422,0xa609026094c10802400426008c7208a23044008484284813042028025394c6490a4298c9084800842108842,0x14c1204c129821204a10982231c8211827098c921485319210884108421,0x8421084210840120421088221042421024084410900108421,0x10842110441204840902110421,0x108422084810042008421084840902120422,0x1084210908408422,0x1084210808100442084400842108821210812042108422,0x208422084242048108422,0x4212042010441084210804109024204810900108422,0x53142409826294c12048528426088c721442304e1084c5214a0084c108462394c6490a4298c90844208421090a9,0x480084240842109021084200848408421110220842208421090200842108423104242102400422084240042108424,0x4810848108424088212044108424080210882120424204800844108424,0x24084210842d08821088210842110481200220848008424,0x9001204210904108424080210042408421084210902008422084210802108484090010848108824,0x24004810848108481084240802108821084242102108824,0xd09021084220842408824,0x1084810882108421084810042110421090812002108824,0x1688210840408421084210844108420084240042408824,0x48008424084200902008882084220042120421084410848100421084011042109084090010842108824,0x240042108882084212042110421204010844108424210240042108824,0x104810844108441084812002108824,0x2400481104810848108441084810044108421210240042108824,0x10040d104211002408421088210842100821090240042108824,0x120021090210842008882084220042120421084410848100421084410842421024004240042108824,0x84201044120421084410842208424090012002108824,0x48008424090210804109022084210902108420088210848100421104210902121024004240042108824,0x630400084c03b44511821100212102409822080a1114e5294250982100447284a5490a6324012002108442110a9]
def qwa : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,12,3,9,10,16,22,11,17,23,24,26,6,18,2,8,14,20,15,21,4,5,27,28],rfl⟩
def qms := (0x3a1a0d868281a07068101a010683a180d8602a18090601e180306004180e85c2a170a05c24170285c3a11078441c1102844240c078301c0c030303a0b0402c0a0b0302836090a8241e09040240c090d80c2a030780c10030300c0a030100c2800090001c00040000c00020000400,49)
def qb5 := q47 q8h []
def qz9 := q7x 0x256f256911c71a3091538a0c44e14f0738290002064fd67d93e49e8af317818001da60007590001d24000713b7cdba400000036c9b420006b9b4959aaca3648b18d8a20006118000000c025f880017c2bc25abac8d622ae3568aa8d522000540a988000a4200000014449c648da38d1a28c1000224d102862428a0c90240004008000fe20003f09e90e8c7130001bc8dc20003599a480006813388000cc20003289814b885b12d095cc0000000001458000501278934898200025892488a84322018fc474a0001c10d886a23230000c445c600016880004ce000128890444421100008043c40000e887042ea13408900000000f207080001a200000002c80ca006 0x4d313530c4149a4d91c636408cd8f00403480d9352584bb1011a634450d30ee0403280d12cc403b0100c80344d49612ac404924d10034c3a8100c20344b3131229343f8cd0d00404b3d31123403300d0c60344b3d30fc3403100d1312584bb1612ac4c4824d11034c3e8cd0ce04048a500f83283a0100f63403980d122f4c438d012725849253120940430d30f4328390100e20403000a10a3403800d11d25846a5610834c378100be028418d0112934428ca0bc02844a530fc9404398a0f66404398d10a64c2e80711494d402505109354318a90832a418ca0b802a3fa500f8628370100fc9343d98a0fef4c3f2500da0343e3d30f66403600d103258403130fa9403d18a0d60403b2504d09353a18a8e232a3700a8ecf4c3324d0e032831a4d0ecf4c3124d0e6628368070e8f4c399900d801c38bd30e064c368c70dac40373d30d831c3c3d30ee94d3aa504ce9353918a8de32a3580a8d0c40322530c032831a500d0f4c332530c494031b100c8f4c3324d0bc04031a4d0c6c40323d30c4934303d30ba0402f1930ba01c34c960cec4032a560c294c2f8ca0b804c4e496136c594cb13528c4147a4d9186364598d10434c3c8cd8d40402d80d8ae9342a0ca0a00402b24d09e0342ba530ac9402701009a0342a1930980402580d0a46412500d09e6282680709e640268d00963352819049c6292600789401c2ca534b09412aa4d4a632a288ca0920402324d0886282080d08c9402198a07a028221900866341e00d08062a1e8c70806401d80707a3341d8070826351f98ac7c32a1e0c787402a23a5048a9352118a8720341980d0640281ba50c6c6421880d0689371998dc6062b190cd85c32a1600a860f4c1580705cc401500705601c15a4d058c4015007062c401798ac5a32a1480a86af4c1400d046934100ca0340340c80a04c9431124d44a6420f8ca83003411a5083c328113d303a3280780a0406420f18d01c0340f31003ef4c0e98d01a034078070369370d18dc2e62b0c8cd82a32a0980a81c01e0bbd302401c0ab1002201c0900702493409b1002201c078cd81cc400c31002c62b0a0ca82002a06807848f4c10a4d43832a0600d010c400180d012f4d043130040280280a80694c010ca014c4d03b1040c6360218d0020362d09fc9027e1c09f44e27b0589dc0007f 13 4 13 8 1 4
def q1ei := qqk 8 21 0x12585b62cadc9626989ab72589562c4abd32598992ac415b92c48253241e99229409049b2dc962352b11a6365b31a2da5360d299129358331a4398aa0cc990a32a83194418d316e4b0f4c4c7a7a63f2501f9280f4f4c7b3203d98a1e866cb6f4c6b4a6b5bd31d9282d6f4c733203998a9ade98e064c7019535bd31b1880da31c6c0153581016e4b0b8f4c686202e24d1992b0b8f4c6262031a4d189298b8f4c601942e193174038ba04c5c01b2d89fc0129a92941494a62b25015926a9264c5419524990548650926414a3202798a5286809a01e4a19aa58071280809227e004a09ca5011926a726404331a2198a8e4c6a74640403159d0ca8e86687a31e3a00e1d80a8e80687227d004a19b1908d9e98509373231b990cd8c988052f4c3031594b100b865452c402a49a158070a8054520342813d80250c94c844af4c0c4a111bd308926a18642207a60eb10078c683a32a0c49b8c98dc6466c32c400d7a60b98ac358802a32a0d62008a4d0480382202a0d19b07b1003803c1a0340c13b80313405e9a10c4c086208098d8040540a634014a6010ca00806c0207f00
def q17k := qgx q1bx 49 (qj7 q8h 0x3ffe000000000000ff870000000000004000000000001ffe03f0000000000007f00780007f0007c000000000001fe000000000000ff8000000000003fff 0x30c10808840010408c850010000000000000120d10881ce000f024224109b200a10488422420c38201083008100cc042040204001518c18081088100183 49) 10 q1ei
def qnk := q1fo q1bx q8h 10 1 q1ei
def qzi := q3f q1bx q126 qwa qji qlj 5 31 157 qnk #[] qz9 qms q17k
def qp2 (t : Nat) : Bool := let s := qsk q8h 10 1 t; !q5g qb5 s.2.2.1 || q1iw q1bx q126 qwa (q2x q18v) s || q1td 157 qnk #[] qz9 0 t s
set_option maxHeartbeats 0 in
theorem q9i : qs6 0 256 qp2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3h : qs6 256 256 qp2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q23 : qs6 512 256 qp2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3s : qs6 768 256 qp2 = true := by decide +kernel
theorem q3e : qs6 0 1024 qp2 = true := (@q4n 0 512 512 qp2 (@q4n 0 256 256 qp2 q9i q3h) (@q4n 512 256 256 qp2 q23 q3s))
theorem qun : qdy q1bx q126 qwa (q4c q126 q18v) qb5 (q1td 157 qnk #[] qz9 0) q8h 10 1 = true := ql (fun _ => qb (by decide +kernel)) q3e
set_option maxHeartbeats 0 in
theorem qmw : qs6 0 16 qzi = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qix : qs6 16 16 qzi = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qj9 : qs6 32 16 qzi = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qiv : qs6 48 16 qzi = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qlu : qs6 64 16 qzi = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qlh : qs6 80 16 qzi = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qks : qs6 96 16 qzi = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qgd : qs6 112 16 qzi = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qh2 : qs6 128 16 qzi = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qhk : qs6 144 13 qzi = true := by decide +kernel
theorem qif : qs6 0 157 qzi = true := (@q4n 0 80 77 qzi (@q4n 0 32 48 qzi (@q4n 0 16 16 qzi qmw qix) (@q4n 32 16 32 qzi qj9 (@q4n 48 16 16 qzi qiv qlu))) (@q4n 80 32 45 qzi (@q4n 80 16 16 qzi qlh qks) (@q4n 112 16 29 qzi qgd (@q4n 128 16 13 qzi qh2 qhk))))
theorem qp0 : qs6 0 157 qzi = true := qif
theorem qsb : q1tq q18v := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qx1) qvf) q1b7) q1ap) qy5) q102) qu8) qts) qus) quh) qx7) qtf) q119) q11o) q12s) q1ib
set_option maxHeartbeats 0 in
theorem qwq : q1u6 1 q1bx q8h q126 11 := q1tx (qmp (m:=q1bx) (g:=q126) (w:=36)) q12v qsb qun (q95 (q9 q1bx q126 qwa qji qlj 5 31 157 qnk #[] qz9 qms q17k (by decide +kernel)) qp0)
def q16v := 0xdf7df7dc0
abbrev q1hh := q1uh &&& q16v
abbrev q72 := q48 q16v q1ug [1,2,3,4,6,7,8,10,11,5]
def q1e2 := (1,q16v,q72,11,q1hh)
def qkl : Array (Nat × Nat × List Nat × Nat × Nat) := #[q1e4,q1ga,q1g2,q15y,q1c1,q19o,q1fs,q1cq,q1d6,q1r5,q1an]
abbrev q13e : List (Nat × Nat × List Nat × Nat × Nat) := qkl.toList
def qkw : Array Nat := #[0x131334114333111422331130134234311111011111411311111141141131111,0x113341113331114223311313423431111141141131,0x333344423334814221118111111411111141141111,0x2321111312222232112223331130122121111110112101131121111111131111,0x232111131222221112122333113122121111111131,0x232111112222232112122333113122121111111131,0x232281332222232221211118111211121111111111,0x22111161222022621122244311122121161111011111141121161111121141111,0x22111161222022621112244311122121161111121141,0x221111612243111121161111141,0x221111612243111111116111101141121161111141111,0x6267166726256557556553571452565363575015225556676611151557557,0x6268166326256552565535814526676617151557,0x2221338222022322822243341222233333311222343222231121221242232,0x22213382233412223333311343221231121242232,0x23221111131222022232112224333311112222223333311301122223431211311111011121011141131121131111111211141131111,0x232111131222223111212243333111122222233331131222343121131111111141131,0x2322111113122202223211212243333111122222233333113112222343121131111121141131,0x2321111312223331112222333311311343121131111141131,0x232228113332222223222222433334811222212113111811112111141121131111121141111,0x2321111312223331112222333311311343111113111101141131121113111111141131111]
def qy2 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[12,24,13,19,25,26,10,16,22,11,17,23,6,18,7,8,14,20,28,29,30,34,35,6],rfl⟩
def qpl := (0x118803c200a0801c2004080461f0f07c241f0387c381a0a0681c1a040683819038643c180e86024180306046170a05c24160a04c0e130e8441c11090340e0d0f030240c03030100b038280c0a,34)
def qaw := q47 q72 []
def qsg := q7x 0xb10000a9008c008100797100695a0000004300003206 0x123344a5314c584d901134040cd0e94c30cd0932825900a94c20cd0663414cd043280990013403c9fcd27e2c9f4727b0c9dc007f 8 3 12 5 1 3
def q1cd := qqk 5 17 0x18b1064084a648d020669027f04a6389f80668c27d04a6219012668827b031a10cd086504277032004d0020fe0
def q11s := qgx q16v 34 (qj7 q72 0xff80000000000630400000400fe1e0000007860330000078038007fe000000007c00000000fe000000007 0xc6011008210024200004400000e0e029040082011090c0590b9004480800848138901010004002228844f 34) 10 q1cd
def qoh := q1fo q16v q72 10 1 q1cd
def qrw := q3f q16v q1hh qy2 qkl qkw 4 15 21 qoh #[] qsg qpl q11s
def qou (t : Nat) : Bool := let s := qsk q72 10 1 t; !q5g qaw s.2.2.1 || q1iw q16v q1hh qy2 (q2x q13e) s || q1td 21 qoh #[] qsg 0 t s
set_option maxHeartbeats 0 in
theorem q64 : qs6 0 256 qou = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2o : qs6 256 256 qou = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q30 : qs6 512 256 qou = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q26 : qs6 768 256 qou = true := by decide +kernel
theorem q3l : qs6 0 1024 qou = true := (@q4n 0 512 512 qou (@q4n 0 256 256 qou q64 q2o) (@q4n 512 256 256 qou q30 q26))
theorem qsw : qdy q16v q1hh qy2 (q4c q1hh q13e) qaw (q1td 21 qoh #[] qsg 0) q72 10 1 = true := ql (fun _ => qb (by decide +kernel)) q3l
set_option maxHeartbeats 0 in
theorem qn5 : qs6 0 16 qrw = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qkj : qs6 16 5 qrw = true := by decide +kernel
theorem qg2 : qs6 0 21 qrw = true := (@q4n 0 16 5 qrw qn5 qkj)
theorem qqa : qs6 0 21 qrw = true := qg2
theorem qw1 : q1tq q13e := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qxb) q1ap) qzq) qvs) qzt) qve) qv0) qzr) qx5) que) qyg
set_option maxHeartbeats 0 in
theorem qt4 : q1u6 1 q16v q72 q1hh 11 := q1tx (qmp (m:=q16v) (g:=q1hh) (w:=36)) q1il qw1 qsw (q95 (q9 q16v q1hh qy2 qkl qkw 4 15 21 qoh #[] qsg qpl q11s (by decide +kernel)) qqa)
def q1fz := 0xefbec0efb
abbrev q1cw := q1uh &&& q1fz
abbrev q71 := q48 q1fz q1ug [0,1,3,4,6,7,9,10,11,5]
def q14s := (1,q1fz,q71,11,q1cw)
def qko : Array (Nat × Nat × List Nat × Nat × Nat) := #[q1lb,q1s5,q1g2,q1ho,q17c,q1ki,q1pl,q1qi,q1r5,q12u,q1a2]
abbrev q1d9 : List (Nat × Nat × List Nat × Nat × Nat) := qko.toList
def qkp : Array Nat := #[0x334130240141241111134301101143334012220124433413123111143133243,0x112112012211112101111211111111112101121111101111111111111111111111,0x1121112101112012211111121111111111111111111111,0x22111210111111211111111111111,0x66111111111111111,0x11112012211110101111101111111111111111111111,0x11112622211011111111111,0x651610111111611111111111111,0x1121120122111111111112101121111111111111111111,0x221111111112101111111111111111,0x22121011111211111121011110111111111111111111,0x4200124044124111313430110114330123111143133,0x4244271012404414412411133133134301101143,0x77775710178144144147111,0x50010014414011130133111143,0x5050161111101117111111111,0x55010041494931737343,0x2210101111111111112101111111101111111111111,0x22211111121811811111111,0x2222112101111112111112101101111011111111,0x1121110111111111112101111111112012211201112112111111111111111121,0x1111111111121011111120122112112111111111111121]
def qs9 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,24,19,25,3,9,10,22,11,23,31,33,6,18,1,7,21,27,4,28,5,29,30,34],rfl⟩
def qpx := (0x118843c210d8842a211187c3c1f0387c021f0e06436190386402190f0603a180d86024181185c2a170905c0a170904c0e131182c0e0b0282c0c0a0f02408030f0000c00028000200,32)
def qdt := q47 q71 []
def quk := q7x 0x60ac94b004cc00007f801e2c655a852489001cc00692d0f01c01 0xa58d0934057132a64044d3083344a4d2f33498ca12942265027334424def6371d8d4f62b9d8a6d32a340d8d0284e50ca941464d4e33494ca8c042264d073340cca04328265023334118a07940198da3634118a239340d900ac4c22500534008ca34c4d53106b640858d8b34c04cd8007f 9 3 12 5 1 3
def q1ar := qqk 5 17 0x3132b882194364a14a4d5926ef62b799a300a1a084c34c0e260a50132802940331b18d004c504640199408cd820fe0
def q1gd := qgx q1fz 32 (qj7 q71 0xff0000000000f38000000040f00000300ff00c00000f000f00ff00000000fc00000003e00000001f 0xcc088228880492820080001030424000033005014409286c20c60000100168000220054401101093 32) 10 q1ar
def qoy := q1fo q1fz q71 10 1 q1ar
def qfk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e27e085e14405a0c02ca1d42464503ce34c5d64c855275c6426d8 6 i.val)
def q3v (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e27e085e14405a0c02ca1d42464503ce34c5d64c855275c6426d8 6 i.val)
def qfi : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xd4413f104, 0), (0x80000000, 2), (0x200, 10), (0xc40, 12), (0x80, 14), (0x8, 22), (0x31, 24), (0x2, 26)], [(0x200000000, 2), (0x80000, 10), (0xc40000, 12), (0x200000, 14), (0x2000000, 22), (0x31000000, 24), (0x8000000, 26)])],qfk,q3v)]
def qu3 := q16m qfi
set_option maxHeartbeats 0 in
theorem qui : qox q1fz q1cw 36 qu3 := q4o (by decide +kernel)
def qu7 := q3f q1fz q1cw qs9 qko qkp 4 15 22 qoy qu3 quk qpx q1gd
def qol (t : Nat) : Bool := let s := qsk q71 10 1 t; !q5g qdt s.2.2.1 || q1iw q1fz q1cw qs9 (q2x q1d9) s || q1td 22 qoy qu3 quk 0 t s
set_option maxHeartbeats 0 in
theorem q9d : qs6 0 256 qol = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q38 : qs6 256 256 qol = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q29 : qs6 512 256 qol = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3w : qs6 768 256 qol = true := by decide +kernel
theorem q1x : qs6 0 1024 qol = true := (@q4n 0 512 512 qol (@q4n 0 256 256 qol q9d q38) (@q4n 512 256 256 qol q29 q3w))
theorem qru : qdy q1fz q1cw qs9 (q4c q1cw q1d9) qdt (q1td 22 qoy qu3 quk 0) q71 10 1 = true := ql (fun _ => qb (by decide +kernel)) q1x
set_option maxHeartbeats 0 in
theorem qmf : qs6 0 16 qu7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qju : qs6 16 6 qu7 = true := by decide +kernel
theorem qhi : qs6 0 22 qu7 = true := (@q4n 0 16 6 qu7 qmf qju)
theorem qnb : qs6 0 22 qu7 = true := qhi
theorem qzs : q1tq q1d9 := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qxp) qvy) q1ap) q120) q18f) q18o) q107) qwf) qx5) q144) q1hf
set_option maxHeartbeats 0 in
theorem qsy : q1u6 1 q1fz q71 q1cw 11 := q1tx qui q1ct qzs qru (q95 (q9 q1fz q1cw qs9 qko qkp 4 15 22 qoy qu3 quk qpx q1gd (by decide +kernel)) qnb)
def q1fa := 0xf40f7df7d
abbrev q14g := q1uh &&& q1fa
abbrev q99 := q48 q1fa q1ug [0,1,2,3,6,8,9,10,11,5]
def q14x := (1,q1fa,q99,11,q14g)
def q1f8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x7dd71b6998e27a06215d64944d52ca18834945030e1cf144002043 6 i.val)
theorem qrv : q1u6 1 q1fa q99 q14g 11 := q1uj q1f8 qwq
def q10w := 0xf7df40f7d
abbrev q10y := q1uh &&& q10w
abbrev q6i := q48 q10w q1ug [0,1,3,4,6,8,9,10,11,5]
def q14u : List (Nat × Nat × List Nat × Nat × Nat) := [q1f1,q10s,q12z,q1s3,q138,q1kb,q1dk,q17a]
def quo : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,24,26,3,9,10,22,11,23,32,33,0,6,18,2,8,20,21,27,4,28,5,29,30],rfl⟩
def qlz := (0x118843c210d8842a21118803c200a0801020010803a1a0d868281a04068041a0e8600c180a85c28170905c0a171182c0a0b0402836090a8242a030200c2400030000a00,30)
def qcb := q47 q6i []
def qto := q7x 0x6c054e181 0x5637b036301e33404640202a994c1034027d 6 2 12 3 1 2
def q1cp := qqk 3 14 0xc6f7202680c15206853e8
def q133 := qgx q10w 30 (qj7 q6i 0xff8000000003f0000000203c0000780ffc0000000c007007f00000003c0000000f80000001f 0xcc000802210870100000020c082070039c42011004806206201004843834010902080210509 30) 10 q1cp
def qmr := q1fo q10w q6i 10 1 q1cp
def qgk (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x1440c07c275c6d865a5d65524d44503ce34c2ca2461c88e285e060 6 i.val)
def q36 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x1440c07c275c6d865a5d65524d44503ce34c2ca2461c88e285e060 6 i.val)
def qg0 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xbaebfe82, 0), (0x1040040, 2), (0x4, 28), (0x38, 30), (0x1, 32)], [(0x4100100, 2), (0x40000000, 28), (0xe00000000, 30), (0x100000000, 32)])],qgk,q36)]
def quf := q16m qg0
set_option maxHeartbeats 0 in
theorem qw3 : qox q10w q10y 36 quf := q4o (by decide +kernel)
def qs8 := qfz q10w q10y quo (q4c q10y q14u) 6 qmr quf qto qlz q133
def qpq (t : Nat) : Bool := let s := qsk q6i 10 1 t; !q5g qcb s.2.2.1 || q1iw q10w q10y quo (q2x q14u) s || q1td 6 qmr quf qto 0 t s
set_option maxHeartbeats 0 in
theorem q85 : qs6 0 256 qpq = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q32 : qs6 256 256 qpq = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3t : qs6 512 256 qpq = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q39 : qs6 768 256 qpq = true := by decide +kernel
theorem q2b : qs6 0 1024 qpq = true := (@q4n 0 512 512 qpq (@q4n 0 256 256 qpq q85 q32) (@q4n 512 256 256 qpq q3t q39))
theorem qz8 : qdy q10w q10y quo (q4c q10y q14u) qcb (q1td 6 qmr quf qto 0) q6i 10 1 = true := ql (fun _ => qb (by decide +kernel)) q2b
set_option maxHeartbeats 0 in
theorem qm1 : qs6 0 6 qs8 = true := by decide +kernel
theorem qmq : qs6 0 6 qs8 = true := qm1
theorem qv2 : q1tq q14u := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qrh) qvf) q1ex) qu8) q11o) qs5) qx7) quh
set_option maxHeartbeats 0 in
theorem qxu : q1u6 1 q10w q6i q10y 11 := q1tx qw3 q1fu qv2 qz8 qmq
def q1hq := 0xf7df7d03d
abbrev q1dp := q1uh &&& q1hq
abbrev q9p := q48 q1hq q1ug [0,2,3,4,6,8,9,10,11,5]
def q1iq := (1,q1hq,q9p,11,q1dp)
def q1go (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x75c61a7db8e27a06615d64944d534b28920745030e18f144002043 6 i.val)
theorem qxs : q1u6 1 q1hq q9p q1dp 11 := q1uj q1go qxu
def q15f := 0xfbe03efbe
abbrev q1i3 := q1uh &&& q15f
abbrev q8u := q48 q15f q1ug [0,1,2,4,7,8,9,10,11,5]
def q1gi := (1,q15f,q8u,11,q1i3)
def qjn : Array (Nat × Nat × List Nat × Nat × Nat) := #[q1lb,q11h,q1c1,q1pt,q1km,q14d,q128,q1e8,q137,q1oa,q1p3,q1s1,q15t,q1f3]
abbrev q16d : List (Nat × Nat × List Nat × Nat × Nat) := qjn.toList
def qjr : Array Nat := #[0x1302322021212101221111122001120232012122222202131131231123103223,0x1111121121111111121111111111111111111111101120111221121121120,0x1111121121111111121111122110111111111111,0x112211211111111211c111111111111111111110,0x112211211111111a11111111,0x11111211211111111111111111112011122112112,0x111112112111111112111111221101111111111101111111111111011110,0x111212111211611210011110,0x1112121111121,0x1111121121111111111112211111111111111101,0x1222022212101221011122001120301131231123103,0x100122222202221222121012210c1001112200112a,0x10010500501221222121012a1,0x11100100a,0x11a,0x10502222052a,0x11001111110a,0x15111111501101011111a,0x1121111115,0x112121111121121011a,0x1110010221201111210,0x441111,0x1122111210,0x44001011114110111111,0x4111141111,0x1121201111110211121011,0x11221121111111211a111121011a11111111111110,0x1155111111111211a1111111111,0x105012212101201301131331123,0xa15555a15a5513a1131331331,0x111101051a111101111111111,0x111110a101011,0xa001111101a11151011111111,0x10550221122052a310303323,0x110500111111110a110101111,0x11551111111111151101111111110101111111111111,0x1112251111111150110101111,0x111222121111111211121011a01c1010111111,0x1111012212111201111111112101101111111111111,0x42111111111111011111111111,0x1111122211121010101111,0x42101111114111101111111111111011111111111111,0x2211114111111010111111,0x11222120111111110211112101111010111111,0x111112112111111121111111210111201112211211201111111111111110121,0x11111111111111121112011122112111111111111121,0x13031011212101201232012122222131131331123223,0x1303115a1331512320121222222131131331331223,0x1111111111a1111120112112122111111111111121,0x1111011111101a1115112022221211111111121,0x11110512212111121,0x11101111111110112111221121111111111121,0x1111111111111111151111111111110112011122112112111111111111111121,0x1111111112121112011111111121011120112112122112111111111111111121,0x11411111111111111201221211121111111111111121,0x11411101111141111011111111111111201221211121121111111111111111121,0x111111141111111111212211211211111111111121,0x11211201111111121111111210111112111221121121111111111111121,0x6336666966727976676609936677002667772622270766833683782808778,0x61166119667279766722211115c166b0111615b111177161227c77b70,0x61166119667279766711191617222211115c171,0x41441194424944442111114c111144141224c4,0x61166119667279766711191617266b0111615b1668111815818081b80,0x169679767111119676b06b,0x494944411944,0x41441194424944441191414222211141441404,0x63366669660299366667772627266833683882778,0x43144449493443124424244222233443442444,0x6116611966b299166166b01913161611177161727b7668111815811b8778,0x4114411944449141111441414222211141441444,0x411441194442494444111144b0111144141224b40222111414411b40444,0x33643362222322622622320222222262222262222223633336303232223223,0x336433222232202262232022222226222220222222,0x3111131461131222232222420126213201221121221,0x31111314611312222212224201,0x3144311113122,0x314433111131222621320121221,0x33643322222220226222220222,0x3144314611311112212224201,0x314433146113126213201211211112212224201222,0x336432222222262262222262223633336303232223,0x33161136623386683631311121660111615011303631311630138301133103,0x33161136623316681363131113166011161501130,0x33161131623388081363131112166011101501130,0x693666962229226226222222226609366620222026229202262222222202,0x6916119622292262262121112111199166122222066b0111612b112b0,0x691611962229226266a1111211119916122221,0x4141194222922422421211121119141222220,0x6036666222222262262222222266003666202220,0x111616612222226266aa1112166b0aa11122b01,0x1116166162a56166aa11121,0x111414412222224221a11121,0x1116166162b5661262221112166b0b0116112b0,0x111111662566222,0x1114144122b5412422211121,0x111111161622262622126b3162b02aa,0x11141441222222422422211121b11122b0112b0,0x111111221121111111111111111111111111,0x691611962229226266a11112166b01911122b01111292012612222a22b20,0x69161196629916166a111121111292012612b22a2,0x441411942229224221111121111292012412222a2,0x6916119662991661262121112166b019116112b0111292012612b22222b2,0x441411942291412421211121111292012412b2222,0x44141194222922422421211121111122b0112b0111292012412222222b20,0x331166111362222232262262132012161222124441313161422001212a1112320112611222222220236313131630132230121231c3223,0x3316611366223314681262132011612124441311615c1212a1112321126112822222202,0x111121156111011111111521a4141111a,0x11151111541411,0x31661161623146814441311615c121112211261282202,0x33161113122223220212621320111222144413131c1422001212a1112321120112222222202,0x111212126111012111111221a4141111a,0x22121111241411,0x11111161121222120611101111124111411111c1210111,0x11116114141cc61111111a,0x1161222120411141111c1211,0x1411141141,0x141111261110111411141c141111,0x331611131442331cc126213211122a11112321201222222,0x1114116111015414111111a1112111521212,0x414141111211512,0x316111222221202144413131c14220121112211201222202,0x6141114111111121412012,0x14161161110111411141c111111111214212011212,0x1111112212126111011121111111221a4141111a61111101210111c111c,0x11122121111241411611110210c111c,0x11116611661222222226226222121612214440131612200112a363301316313223121231c3,0x1111111161616222226262221226244c310362002a,0x11111116166425066222226a,0x1111661166144220566126222121612a136330116313312123,0x11111421611115414011111a61011115111111,0x3311661113644223316612621321216122a1211123201261222222363131163013312123223,0x11111142116111011151414111111a111201115212126111110151c1111121,0x11141414111121151261111051c1121,0x3116611612222212624441313161422012111221126122220236311316301223011c3223]
def qwo : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[13,25,26,3,9,10,16,11,17,31,32,33,1,7,2,8,14,15,27,4,28,5,29,34],rfl⟩
def qmg := (0x11884362107884462007080102001080461f0387c021f0e068361a07068101a0106838190d8641e19070640e190086446110e8441e11070440a11070340e0d00834460b0402c0a0b0382836090782410090d80c1e030400c0e030200c0403,42)
def qdg := q47 q8u []
def qxa := q7x 0xe94e81e53e32000e21000e11de3dc2d93d72d61d24000d11d01cf1000ce1000cb3000ca1c46c31000c21c02b97b54b41b13b01af1ab4000a92a81000000a53000000a329e50000009c29750000009529419229118f28e10008d18b28838628330008210008118010007f17c30000007a27557320007036f16c36a26910006726616516055f15b45745615335125014c44a24914634424310004214020003a60003823530003323210002f32e10002d12c10000002b12832261991810001711431310001210000f3069006 0x846293e18f1e00d0d805077034424a6204d30ec080803403a81a1fc0d8fe03881329401941f8108de0686b0283e4a61b8100d4068796403a0141cc070f2c547731d390151bc048eec807102a3999a1ccc70e8c50723403880e1bd900f526c786403b1949d4ca0e006c6e012358091ad900d8c806a01242ca620d8d504c687d34c3d98f1b4100d2068663283218e180100ae0205e034331a618cc70b80805b0342d01a190d30c6650590402b008178070b60205d01c2f0201740d8b40205b0402d00e187104c00825f0372e00e964044ae0985601c339a6994ca4c463a580402a80914c0d0a40504d0282719a130070960204e31e2500f12c0a0960204c31c2501a13d8a89a6684902a283201200d08ac504131c1e80e11593086c824001220026104d307e03c3c0101e9a60f00408cc9a44629213140f8c787603c38c4019b1a0e31306d2682934c139a00da4d060c502634c16b1408cd306526a32c4c101a6078d003a68033c4118c9b8c18d85ec541c3400d9a00b58d0346980931c0280e0aa4d050c68223280c8200600d055284276280b82107cc702c06815036144a109d8a03c638140421219404c10024068243420d98e0441083e650100340781a0380a03ec6c0d0361149b8858dc40c561e32a0e98f0300d836650040100c314058ca020038186340a98e0380402cc681531c06808048070240680e01c071940418a41e6520d01e0cc9a85d8a828654130350880e83007057886299361331b094d0c466521c3280d18e82c108060240801204014024ca00e03c02010020200100700a6500304c010080e7d346f884359421a31a8b98d058c520a34c0318f004078d04fe5427e2893e91c9ec744ee0007f 12 4 12 8 1 4
def q1fk := qqk 8 20 0x94c6994c8463569634693297e3287e01c7f0427e34c6994c7c31e699366e62a796406e640773296e3286e6287131c733407101c710366e6406f0126e040696406a6406b0126a0346927f0034d5534c663295534c633286331d55c415904159037590405d0365d01d590405a01c5a011590405504c5601c560125527e00034520285227d006404862a4931e4e3344931c4a0104b0344a02a490344827b0064d3b64c456293b641436283b34c3f04c4001e3f31e3b34c3c0103c01e3b27700f4d01c4c38c4201934369420163501c412fc4c329372f6362f62a2f634016342d62901c430b9422a9360b94227628276360b3430b342243290b9371d6371d62b1d6361f32a1d31e1d3280b3281b31d0b9350c6341862a0c6341531c1532a0c0350c0341201d0c6290d3290d3280e01e0d01c0c0420b34c01328070280801e0731e013280201c0404c020100201e0107f00
def q182 := qgx q15f 42 (qj7 q8u 0xffc0000000000001f1c000000000080380000001ff1e3e00000000707e0e000003ff80000000001fe00000000007f00000000003f 0x9100040400244001914000021000000980430401b00e0e20a2124030060620440318200480a021868090048410129300908212403 42) 10 q1fk
def qo5 := q1fo q15f q8u 10 1 q1fk
def qx2 := q3f q15f q1i3 qwo qjn qjr 4 15 134 qo5 #[] qxa qmg q182
def qq1 (t : Nat) : Bool := let s := qsk q8u 10 1 t; !q5g qdg s.2.2.1 || q1iw q15f q1i3 qwo (q2x q16d) s || q1td 134 qo5 #[] qxa 0 t s
set_option maxHeartbeats 0 in
theorem q7z : qs6 0 256 qq1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2m : qs6 256 256 qq1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2v : qs6 512 256 qq1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2d : qs6 768 256 qq1 = true := by decide +kernel
theorem q2t : qs6 0 1024 qq1 = true := (@q4n 0 512 512 qq1 (@q4n 0 256 256 qq1 q7z q2m) (@q4n 512 256 256 qq1 q2v q2d))
theorem qsq : qdy q15f q1i3 qwo (q4c q1i3 q16d) qdg (q1td 134 qo5 #[] qxa 0) q8u 10 1 = true := ql (fun _ => qb (by decide +kernel)) q2t
set_option maxHeartbeats 0 in
theorem qpw : qs6 0 16 qx2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qki : qs6 16 16 qx2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qjs : qs6 32 16 qx2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qk8 : qs6 48 16 qx2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qlc : qs6 64 16 qx2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qlo : qs6 80 16 qx2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qj2 : qs6 96 16 qx2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qi6 : qs6 112 16 qx2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qh3 : qs6 128 6 qx2 = true := by decide +kernel
theorem qga : qs6 0 134 qx2 = true := (@q4n 0 64 70 qx2 (@q4n 0 32 32 qx2 (@q4n 0 16 16 qx2 qpw qki) (@q4n 32 16 16 qx2 qjs qk8)) (@q4n 64 32 38 qx2 (@q4n 64 16 16 qx2 qlc qlo) (@q4n 96 16 22 qx2 qj2 (@q4n 112 16 6 qx2 qi6 qh3))))
theorem qod : qs6 0 134 qx2 = true := qga
theorem qzj : q1tq q16d := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qxw) qwy) q12s) q14c) q119) qt9) qse) qsc) qu0) q14v) q1h6) qv0) q108) q1hf
set_option maxHeartbeats 0 in
theorem qrc : q1u6 1 q15f q8u q1i3 11 := q1tx (qmp (m:=q15f) (g:=q1i3) (w:=36)) q14i qzj qsq (q95 (q9 q15f q1i3 qwo qjn qjr 4 15 134 qo5 #[] qxa qmg q182 (by decide +kernel)) qod)
def q1e0 := 0xfbef80fbe
abbrev q19l := q1uh &&& q1e0
abbrev q8t := q48 q1e0 q1ug [0,1,3,4,7,8,9,10,11,5]
def q1ai := (1,q1e0,q8t,11,q19l)
def q162 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da65849140f38d5d65544cc2ca2481c61440c2040 6 i.val)
theorem qwc : q1u6 1 q1e0 q8t q19l 11 := q1uj q162 qrc
def q123 := 0x7df7df7df
abbrev q1ft := q1uh &&& q123
abbrev q68 := q48 q123 q1ug [0,1,2,3,4,6,7,8,9,10,5]
def q1dz := (1,q123,q68,13,q1ft)
def qlt : Array (Nat × Nat × List Nat × Nat × Nat) := #[q18p,q11u,q1h8,q1gu,q181,q12u,q1i9,q1ax,q1c8,q111,q1gz,q1h5,q1sg,q14d,q1g7,q1cl,q1qi]
abbrev q1c2 : List (Nat × Nat × List Nat × Nat × Nat) := qlt.toList
def ql4 : Array Nat := #[0x501320c1098a828425298a840c21319203152521061090842908920ca2084a229445494842842108421084a10042908481094214040108421084210a4212042508421,0x1084c80842628421294c542061098c9018a9290830848421484490a510425114a22a4a42142108421084250802148424084a1,0x2109901084c8084213002840c21319264a4a420c2121080211242944109445288a929085,0x84264042132101098c840421319600a103084c6499292a5252944109445288a511525,0x108508084284042422103085293a525294410944511525,0x42142021085010842840c214a4e949484184242116401089214a2084a2288a929085,0x10850840425084252a4a420c2121085214a2084a22944421421084210842508424084a1,0xa0264182132021084c00a103084c6499292908308484200844906510425114a22a4a42142808021084210842148424084a1,0x501320c109903084c642021098cb0050818426324c94952928ca2084a229445288a92850100421084210842108429084a1,0xa0284042140c21211081842949d2928ca2084a2288a928501004210842108429084a1,0x280a10108428404210a103085293a5252106109084590042248328821288a22a4a42142808021084210842148424084a1,0xa02840c212a0a1094a929083084842148328821288a51108508421084210942109021284280802108421084212042508421,0x84110423088440086320424114431942129085108e318421210e0214e510842188211002220842108e20882118421084212840109c21104220842108421084213842208421,0x10822084611088010c640848200863084240044238c6108484390e72884210c410880111042108471044108421084210842708441,0x21084110c421100218c822084010c61108800884718c420908721ce5088210842108421084e1,0x21084110c421440218c221096218c221084238c62104e739ce5088210842108421084e1,0x18c4210c430884239ce31884139ca10842108421084e1,0x6310843111a40106320882184421116139ca318841210e439ca1084210842108421084e1,0x31098210c4c02c630884761c831884139ca10842108421084e1,0x42088211844288043184210896218c210844238c61084e739ce510842188211002210842108471044108421084210842708441,0x318421184610842739c630842739442108620844008842108e208421084210842708441,0xc61084612348020c64084830842122c27394630842421c873944210843104220044410842108e20842108421084210842708441,0x31058108c2c02c630842761c831842139ca2608431042200442108e208421084210842708441,0x842104431084400863208821144319442210a211c631082421c85394220846108421084a1004270844108421084210842708421,0x1884c1086229443194423b0e418c42094e5084211842109420084e108421084210842708421,0x4208821184423886308422288632842529ca21084310422088e210841104230842108425084220844108421084210842208421,0x1882c08461294431942129d8720c61084a72898210c41088011084238821084610842508021384220842108421084213842208421,0x86210840088621084319042208431a8425108a108e318c4121c8751c05108831888121084210e410842108411084a108e21104211c610882421c0139c2739c8438847,0x10c421080110c42108611082210c6a109473844238c63104e721d472884418c4409084210872084210842088425084710882,0x21884210c2210c6a39c2208c6339c8751ca22046321084210e410822108425084710882,0x10c421080110c42108632084410863188240104220c6220484210821084210822108021104211c610882421c273848438847,0x862108400886210843190422084218c412104210c6210484800821106311024210842108211c610882421c27384e709087,0x10c421080110c42108631082210c620884211063110242108211c6108827384e709087,0x21884210c6210c621088118c842104208c27384e709087,0x10c4210863208431908210863212002088118c84210842104208c2421c27384e709087,0x4310842004431084218c621044218c621044220c62204842104210842104421404010882108e30844139c273848438847,0x8621084318c4218c622046321084108221084280802110421046139c273848438847,0x431084218c8210c632008220463210842084110842100422084208c2421c273848438847,0x21884210c64108635108a10463190e43a8e02888118c842108439042088421094211c422084208c2421c0139c2739c8438847,0xc4130428098c2320c1098c2421c10b8c6718c940c21099264b920290c422080184212188421089204c10a021084c10042108521090213042108421304010b8214842408421,0x18826085013184878421309087042e7382632503084294992e480a431088200610848f21084224813042808421784210842908481,0x3082608421318487902130904085ce704c64a06108529325c901426085010842f0842108521,0x6104c1084263090f2042612101085e0704c10a021085e108421,0x3104c10a0263090f0842612061085e0710c4220801842123c8421026085010842f0842108481,0x6209821404c612101084c2421c10b929098c940c210a5264b92521884410610848921084224813042108421484217042908481,0x184130421098c231881098c241021718ce3192818421324c97240509821404210982108421484260842108426080217042908421,0x6104c108426308c620426309080842601826085010842608421084c108421084c10042008421,0x188260850131846418213184818421300c43108820061084862108409821404210982108421204260842108426080210042408421]
def qyf : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,12,24,13,19,25,26,3,9,10,16,22,6,18,1,7,2,8,14,20,15,21,27,4],rfl⟩
def qqq := (0x44210f08436210a8841e21110803c200a0801c200408004201107c3c1f0387c021f0e068361a0a0681c1a040680c1a0106838190d8640c19008643c180e0602418040600e181105838160a05808160a84c28130904c0e130084c44100e0401c1002040360d078341c0d03834020d0f030240c070300c0c11028280a040280e0a02028040a0a8241e09040240e090d80c2a030780c04030080c3c00090000c00010000200,73)
def qco := q47 q68 []
def qzv := q7x 0x26a9865200249002418ca14809f27a5da74400725ba68c00665835c8005a55a5293a4c52246511001093ccd42d0a9268912086b00061000591283a08c04 0x5c64c56034540285c62852034543405431c566285234c5e9345a65858340500404a9343a040489354432a4232848f58403284263442c4c44f58406344af58469353e32a3af584d2643c93438040306402c3342432830c581c3282894d2433428c58223402033428c581e340206412094c2094c2494c2264d1e6292cc582a959269351c34034f64329402e64c1a3340c058126340a0580804c129400605814c41106360405808328086340a9350632a0c9400403416c4c0e340020644e7bb3677e18777003bf 10 3 13 6 1 3
def q11x := qqk 6 19 0x49a50628b8cb140d0283145231ca86994810283dd8126471eb0fbd62449abef5881899098d201953e93471eb0e8101c3bf00f64352806b16183261ac58392b273161449a9c94c3cc9a7a53103149e3403866869ddc062602c4121280498d881a0029400926a198d0419506034080c808efc0
def q13g := qgx q123 73 (qj7 q68 0x7fff0000000000000000000000783c01f8001f00000000000003fe007e1fc000000000000000f01e00f87c000000000000f80001e0003e0003fffc000000000000000001ff0000000000000000007ffc000000000000000001ff8000000000000000003ff 0x630c00108040220004210440846834011000070010200201800338001e074044822132421000300210180c041085082022a01001a00038400306210090000200110040085c00221084044010000013080420001106218080426180800440880422100c063 73) 12 q11x
def qoo := q1fo q123 q68 12 1 q11x
def qvw := q3f q123 q1ft qyf qlt ql4 5 31 48 qoo #[] qzv qqq q13g
def qqy (t : Nat) : Bool := let s := qsk q68 12 1 t; !q5g qco s.2.2.1 || q1iw q123 q1ft qyf (q2x q1c2) s || q1td 48 qoo #[] qzv 0 t s
set_option maxHeartbeats 0 in
theorem q7u : qs6 0 256 qqy = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2k : qs6 256 256 qqy = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q20 : qs6 512 256 qqy = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q3c : qs6 768 256 qqy = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1m : qs6 1024 256 qqy = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1c : qs6 1280 256 qqy = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1h : qs6 1536 256 qqy = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qv : qs6 1792 256 qqy = true := by decide +kernel
theorem q2s : qs6 0 2048 qqy = true := (@q4n 0 1024 1024 qqy (@q4n 0 512 512 qqy (@q4n 0 256 256 qqy q7u q2k) (@q4n 512 256 256 qqy q20 q3c)) (@q4n 1024 512 512 qqy (@q4n 1024 256 256 qqy q1m q1c) (@q4n 1536 256 256 qqy q1h qv)))
theorem qxc : qdy q123 q1ft qyf (q4c q1ft q1c2) qco (q1td 48 qoo #[] qzv 0) q68 12 1 = true := ql (fun _ => qb (by decide +kernel)) q2s
set_option maxHeartbeats 0 in
theorem qoq : qs6 0 16 qvw = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qkg : qs6 16 16 qvw = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qkz : qs6 32 16 qvw = true := by decide +kernel
theorem qfc : qs6 0 48 qvw = true := (@q4n 0 16 32 qvw qoq (@q4n 16 16 16 qvw qkg qkz))
theorem qpg : qs6 0 48 qvw = true := qfc
theorem qsa : q1tq q1c2 := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) q120) qw7) qux) qu0) q1fm) qy0) qyn) qti) qxn) qyc) qyi) qvy) qtl) qv6) quq) qvb) qvr
set_option maxHeartbeats 0 in
theorem qyb : q1u6 1 q123 q68 q1ft 13 := q1tx (qmp (m:=q123) (g:=q1ft) (w:=36)) q1bh qsa qxc (q95 (q9 q123 q1ft qyf qlt ql4 5 31 48 qoo #[] qzv qqq q13g (by decide +kernel)) qpg)
def q1df := 0xfffffffff
abbrev q12p := q1uh &&& q1df
abbrev q83 := q48 q1df q1ug [0,1,2,3,4,6,7,8,9,10,11,5]
def qk7 : Array (Nat × Nat × List Nat × Nat × Nat) := #[q17a,q1ej,q1a2,q1ga,q14x,q15y,q1iq,q1bt,q19h,q1lb,q1ai,q14s,q1cs,q14b,q1op,q129,q137,q1s5,q1r5,q1e2,q1gi,q16q,q1s1,q1ha,q1kb,q189,q1oa,q1dz]
abbrev q174 : List (Nat × Nat × List Nat × Nat × Nat) := qk7.toList
def qip : Array Nat := #[0x194606810b026a2d6c5842b294a560c21094a9320610a4014acc52a421084210802108425085210d0200842108561094214842109a8642461484c6295284a42148429,0x604210b02b5856c5842b294a560c21094a9320610a4014acc52a42108421080210842508521480c848c29098c52a50948429,0x18363021084210b02b32c2b62c21594a5294a560c21094a949929320610a4014acc52a4210842108421080210842508521,0x1836302108421085665856c58421294a5294ac18421295293252640c214852b314a9,0x183630294252840d665856c5a566294a5294ac1952129421084210842908421084a1,0xc084210ad615b161084a529583084252a4c8184290a566295290190918521318a54a129,0xc0a5081ad615b169598a5295832a42528421085210842109429019091a121318a548429,0x328c084213516b62c21094a52b061084a549903085214acc52a43408021084215842508521350c848c29098c52a50948429,0x328c499033516b62d2b314a52b065484a5084210a421084212843408021084215842508421350c848d09098c52a42148429,0x4210c42a0c210868108c231889458c6b085631a53410c410a40149023086810842108021584010a4211842108421084214842108869108491052122c484a42148429,0x4210c42a0c210868108c231889408c210ac231a53410c410a4292046108421084210852110d22109220a4245890948429,0x4210c42a0c2108681084631128b18d610ac231a53410c410a4292046108421084210852110d22109220a4245890948429,0x4210c42a0c690a682188631128b18d69204610d02108521085610846108421084210842110d2210922424245882148429,0x4210854184210d0211846358044a2c635842b18ca5a1402188210948118434084610842008421084a108c210842308421584250842110e821087400834090452d021a0434,0x108421082108681080231ac022516b1042b18ca5a1402288210948118434084010842008421084a108c2108420084215842508421,0x108421084210842104210882108441004425804212d6b208410ac4228845008a5108a208425204410882100421104010842008421084a1,0x108421084210842104210882108441004425804212d6b208410844228845114a211441084a4,0x109e0208421084208421104210882009482114452884510421,0x215c42109e0208410948211445294a2,0x108421042110842294a429042288a5,0x421084110842084210882110401294a4290422884510421,0x21084210842108410884b008425ac4b5904228845114a5288a4,0x8421084210842108210842110422080210884b008425884b5902158845108a0108a229441084a4,0x42108420084213c410842108421104210884b008c41096b2042b,0x41084013c0478821084210842208421,0x5188a204210884a104210842108821,0x5886b914a20421104210842108421,0x21042118575288a53c2108441,0x108421084210421104210842108421108c011886310c620426,0x8421084278082104210842208441004212904228042288a510421,0x4210841084221084108421104220802529485208450084510421,0x1084213c4210840104210842108441004425804622d6410821584410802100421104010842108421,0x1084210842119e230842108c2008461042108421084210882008846008c4218c43188210426,0x310860114a219e23084211840108c208421084210842110401,0x188430080118063194a219e230821,0x25ee650421,0x421210172294f,0x4212108a53c4615c2108820,0x842108421180631842119e230821108c01188431886118c4,0x84230821088c0218c6,0x23c0478842100410842108421104010842108021004211040108421,0x80100cf011e208421084200840108401,0x24842900c80090633c047882108421,0x282250426,0x180108442b8424,0xa311440842251821084210854108021,0x1000319410842208420080260a02f,0x3004200421204210842040412,0x210080014a2294f08421084c10002f,0x2c43008a510210844208421084210842108421b0401098210bc2108421,0x1114452821084210d83778421,0x146228811094208421084211040108421084210a8211040108421,0x422944529e2108c2004210882008421084c103c2208021,0x42108061084f1042212c02311625ac8110420084010840108421,0x210842900c210906308427882108421109601188b1090b12d64,0x42108c61042108822300c4318c208020098280bc21,0x42108421084108422104210842108421108c011886310c62042608821b0401098210bc210842108421,0x213c041084210841084220842110401290422804528845104210842108821004211040108420084a1,0x108021084f01042084a4108a0114a528821084220840100420084a1,0x21484210848008421084f01042084210842520845008a5294a5294a2,0x41108210884229445014a5,0x42104210884208424294a2280a5,0x8421082108842114a5214821140229421084210844108020084a1,0x842108410848529445014a10842108901048a1,0x8421082210841084211042208025294852084500845104210842108421088211040108420084a1,0x84210842108421042212c021096b12d64108a211402294a51148110422084010042008421084a1,0x42108421084210842108421084108421084425804212d621216212d64108a211402294a5294a5288a4,0x84210841084340840118d601128b5882108c652d0a2288210948118421084010842b084a1,0x208021082108681080252168511441084200842108021084a1,0x41108250044108410842120420094a4214842144510421,0x21084252882108425080211042114a42148211445288a2,0x85710842100421148211445288a2080210842108820084a1,0x8421082108442108452948520845114a1804010902108421084a1,0x842108421084210821084210844108820094a5290a4108a2114410843008021090210842110421084a1,0x421084210842108425804212d6212c4211442288a5114452044108421084410042b084a1,0x421084210842108410842208441004220884b008425884212c410ac422884500845108a208425204410842110421104010842b084a1,0x4210842008421084108421084410844110960118821084b1042b0882108422084220802108561,0x8210840108021082108421088210882100421084410844100421,0x2884510421084210942128401088210821084210844108441,0x40c4010210842110842b882108421084220843008021204210842208421,0x8c2104c2b84220854150441,0x588435c82b88220842108421084410a821084210844100421,0x10821084211857108820082108441104240a82208820,0x8421084210822084210842108441108c011884318823082130441084210842208021084c1,0x8421084210802108210844108820084412904228042288451042108021084220842208021084a1,0x108421084210842108425080211042104210844108820084412948429042280422884510421,0x10842104210842210842104210842208441004a5290a4108a0108a20842180401090210842110421084a1,0x3108401042108421004635804622c410ac230840108021084210842118421084010842b08421,0x6310c62108c0118410842108421080231980231086310c2084c1184210842108021084c1,0x1884300801180230821084210842100420084210842100421,0xc4210c421944210c022942208ca11841084210842108541,0x21084212114252846508210842108541,0xc421804008c0318c200842108c20a821084210842110401,0x6310c430022ba82a20421,0x9ae150541,0x97b9ae15042108820,0x8424202e0208020902a08820,0x18c631886310c0108c2b982108422081415048108441,0x2098c230ae1084410054150441,0x108421090840088011ae208421084210840108421204010842100421,0x4210842108c0318c210842108c2108c011884318863084610441084210842108820084c1,0x8423082230086318410842110406,0x8010041084210840108421080210042108420084210802108421,0x51080228022094208421084210042108421084200840108421,0x5108a22904128c2508021104250821084210842a0840108441,0x5284a510ca1008a,0x842121142528465082108421085410842108421098200854108421,0x400806100420082108420084010844108021084210882008421,0x24842900c800906308021004100421084210842110401,0x20842600421318ca08421,0x842210ae1084468040408421,0x180108442b84400902108820,0x58043008010421098c108421b0426084200842a084210842108421,0x4440021086c00848150421,0x21084c10042408421,0x100188020421088403042108421080210042180401090210842108421,0x8c800421304000854150421,0x10003180110420080260a022504210842208021,0xc010801100210842102020104240842208021,0x10804000010044100c2004210842608001104240a82208021,0x2c0210c020802108410842108421084410042108436080210982108821084210a82108421084220802108421,0x8421086310c00842108421b06e60842a0a88108421,0x2108442042108421b06e10854150421,0x210884108820042110401084360dc41084240a82208021,0x8421104010842109822084210902110421,0x800c62008210840104210842108421104010842108421084200844100421084300802109021084211042108421,0x2108c6108c200421104010842608041004215054110421,0x2108000844008c01042108421084210042108421084210982008401084210842109020084210802108421,0x210840308421004212c023116b10962088210042008422084210844108421084410042b08421,0x1084214806108483184210802109601188b1090b109620882108421084210882008561,0x10841084c20842631846018c23082108426,0x8421084210421098c21180231886310c6104410d82130421004210842110421084210842608421,0x1084231841108c0310c630820080260a02208441084210844101821,0x42108421084210841084210842108441004423004631086310461042608821b0401084c1084410842108421084410842108421104010842608421,0x820084208421a042009485a140228821084210868108021084010942100421084010842508421,0x2088412802208420842109021004a5210a4210a0114410842108421084240840108420084a1,0x21084252082108425080211042108a5210a4108a0114a22882108421084220840100422084a1,0x12842520821094201045288a0294a5,0x4200842108021084520845008a511441084211042008021104250840108421084410042508421,0x10a4210842400421084210042108a4108a0114a5294a51144100421084210842108820084a1,0x210421108420842108842114a2280a52c02020421084a1,0x108410842210822114a5114052842408422080a1,0x42108420842110842114a5214821140229421084210844108020084a10c02008481084210842508421,0x84210841108a5288a029421084211202011421090210882028421,0x210842108421084208421084211042208025294a429042280422882108421084210842110422080210840109421804010848108421088210842508421,0x2108421084210842109601084b5ac425884228845008a5114452044108821004010882108421284220842108422080215842508421,0x1084210842108421084210842108425804212d621216210962108a211402294a5294a2288a4088210842108421084410042b084a1,0x4210854184210d0211846358044a2c635842118ca5a144310421290230842108c2108561094221d04210e8010681208a5a0434,0x104310a8308421a042309485a1443104210802108423084212848210843a0041a04a5a0434,0x41108218c43108830842109021184a5210a4210a21882109082210421086400824090a4,0xc4210c41084210846118d60118831ac2158461080211842108421084230842108c2108561084221d0c210e801068120821a0434,0x318863108431886208421084210846118cc01188431883198213046108421084230842130443318c231842198020982410426,0xc4218041886310c41084210842108c21004210842108c2109046308c6108660082608426,0xc4210c421944210c020c621886310c4108421084210846121044208841108210c8010481,0x4210842420c4318863104210842108c24208841108210c8010481,0x108421090841886310c62084210842108461084212040108421184212104420884108640082408424,0x20c431042108421184210842008461084210802108423084210848230843a0041a0421a0434,0x28840106310c43104210842108c21084210842100423084210908221044108640082408424,0x84212106218c4318821084210846108421084210982008461084212104420884108640082408424,0x21083188431886310421084210842118421084210842109820084610842108421090200842108c2108421210422104420843200412042120424,0x20862150610843408461290b42804310421084210d0211842108021284200842108c21084a108424108421d0020d0252d021a0434,0x10442086310c4220c210842408461294842908428043104210842108421090211842108021284841108210843200412048520424,0x70c63751c5284b4295c573871a55cea94b52b8a5a140528ca5096a54b929a210e194a900528494a93b8e7384ee08427094a73a4e97252843920195214d5052a50949ce9,0x1c370e8829425a14a00b9c38d2b5aa0a5a95c52d0a029465284b52a5c94d10800ca548029424a549dc739c2700421384a539d27,0x2139c27884e10a8229425a14a12a0a00b9c28d2af5a0452d4ae29685008a5114a229425a950e422824010242100114a800508414a8,0x2139c27884e10a8242028a090842100139c28d2af5a048415c52d0a229445288a8096a5,0x848122827384f11cae70a34aa10f595c52d0a2294a5116a5,0x2121c24504e709e2388a5096852a0a00942e70a34aa10f594b52b8a5a140229445288a5096a5,0x7090e121a27384f11c45284a5095050942e70ab52a10f594b5,0x84e309ef139c27884e109e229425794a509425414017384f7d5eb23deb408a5a95c52bca01084229445288a5096a5,0x709c6108427384f109c243c45284a5094a1284a82802e709f52bd647bd68114b5,0x70902421c610842294ae709e2295ce13ea5409eb23deb,0x1090243c4e309ef114a57384f114ae709efaa04f591ef595c52bca0114a2108a5116a5,0xe139c27884e1200229425284a12a0a00b9c2ad4af5a0452d50e420024010242100114a80a108,0x7384e7094a108427884e121e86890f114a129425284a12a0a00b9c2518862bcc8114b5,0x39c273848121084194a10842788a57384a310c5409e6,0x38481210e709e2295ce156a5409eb43908009084210012108,0x1ce139c252847108e2114a129425284a17384a31aa5798a5aa1c84690d121e8121e8114a80a0c6,0x109024504e709e2295ce14695409eb2b8a5a1402294a5116a543908a09084010800908414a8,0xe1b874425214d108021ce1c695ad509415c52d0a528ca9096a53b8e7384e009c27094a7,0x8481228213842139c28d2a842045714b4288a529445a94ee39ce1384e838027094a7,0x84870914109c2108a5096852a0a00950173851a5508220452d4ae29685008a5114a229425a94ee39ce13a0e13a0e008427094a7,0x38487090d109c2408a5094a12a0a12a02e70ab52a104408a5a9dc739c2741c2741c01084e1,0x386e18105284a50940173875a96b5414b54b92902100194a90a5093b8e7384e00842709d27,0x39c37386e1cda8d18a5094a129425005ce1ccc4316b5314b53b8e7104e709c01084e1,0x1ce139c240908420c270908123427384a310c545448a88ea3884139c2709d07004e1,0x1c24090813848009ce156a545448a890e420024210842048420ee39ce1384e83802709d07,0x39c273848114a52990e7095531aa5454487211a1234812108420c63a8e7384e709c2709d07,0x1ce109ce109c211845284a5084a509505005ce12aa621aa5454452d50e4234868848d2048420452a028318ea39ce109ce13a0e00842709d07,0x4240914109c21504e70a34aa2a245445714b428045294a22d4a8721141210802108121082950771ce709c2741c01384a539d07,0x70c63751c948534421c373871a55ceaa505714b4294a32a425a94ee39ce13b82709c2529d2e4a5087240342429aa0a549ce9,0xe18c6e194a129425715ce1d6a573aa52d52e4a408438652a429424ee39ce13b82109c2749d2e4a508724032a429aa10949ce9,0x1ce1b9c318dce1b865284a5094a12b8ae70e66218ae754a5a9dc738827384ee084270a5c94a4c64990e48065484d531ce9,0x5410842a0c612d0a31946358044a2c63594ab18ca528862284a418d2910c622a429590a548863104430846118c2328c6918869150421a40229520090452a50948869,0xa821085418c29a08634886358044a2c635a443194a510c45094831a52218c484852b214a910c620886118c231846518d23,0x4a0862150691268218d22290a510c450a4044886312121295231844110c231846518d23,0x822086310c4220d282244420863488a5210a4214431142318463088221846308ca3,0xa821085410c25a14a02846358044a2d6229563194a511445094831a522400454852b214a910c620880108c231846518d23,0x4a08021504509685280a1290a5114450a40448900115212952318441100211846518d23,0x8220a2011042208a121424214a0284a5210a4214451142318463088220042308ca3,0x108421084210842114a1090a1108a211401294a521482288451142882008410882084212045404a5408410884110442100211044510902,0x2504310a83284b428c65290a510c450a4044886311521295231844110c211846518d232085410869008a5480252a50948869,0x822086310c4220ca12142421463294a421484288622846308c61104430846119464208841088210c80110a40048520864,0x1806318c03084200846118c6b02c635842b18ca529463084ab28c758a463186a15a4a5a846108423084210ac20084a10d421184200802118421084212843508421,0x6018c631842108421184631ac231ac2158c65294a31842559463ad52318c350ad252d42308421184210856100425086a1,0x1806318c61084210846118c6b08c610ac23194a528c610956518eb548c630d42b494b5,0x18c610842108c2a52d6118c21584a5294a518c212acaa325b548c630d42a494b5,0xc6308421084615296b08c6b08565294a528c61095655192daa463186a1524a5a842108421184210856100425086a1,0x18da210da010c4218c2268c21084216842308c625848d58c6b08563194a5114a228c410956418e2d889b11246310621590a588461084210842118421085610042508621,0x63688436804310863089a308421085a108c231896122c2118c2158463294a229445188212ac831c5b11362248c620c42b214b1,0x842210c6108421084612096118c21584a5114a2188212ac8d889b110c620c42b214b1,0x842210c6108421084612344b08c6b08565288a510c41095646c44d8886310621590a5884210842118421085610042508621,0x6018c6300c2108021184631ac231842b08c65294a31842559463ac52318c350ad252d42308401004230842108425086a1,0xc421b4021086d189a300c625ac2408c6118ca5294431156418e2d8a5a218c4b214b108c216842d084610842508621,0x421882118c4b0ad6118ca5114a5590638bc4d8a5642962118438085a10842508621,0x211086d1904b584630944528c45591a26c52318964296216842d084610842508621,0x8421b40208438085a100c625848b0856118ca5114410956418e2f136220c42b214b108c21c042d084210842508621,0x210421c04825842b0944510425591b113c41885642962168438084210842508621,0x84268c01085a1004612088b08c610ac25288a510c41095646c44d8886310621590a5885a1085a100423084210842508621,0x63109a210871189a3004218842d0802308c65290a21882118e312362218c41884a58846108421084610842128431084610842d08461084212843108421,0x6218c410884368c7118c65294a4188638b62989063114b108c2108421184250862108c216842108c212843108421,0x4218c4308421c043108c65288a4084638bc5120621296211842108421084250862108c21c0421084212843108421,0x6210da01084368c4d1806312dab2356018d63194a5288622ac831c5b14b443189642962118421084211842b0802128431084610b42168423084212843108421,0x210c4108c625e16b6ac63294452956418e2f13629590a5884610842108561004250862108c21c042d084212843108421,0x10884368c8d12dab18d65114a311564689b148c62590a588421084230856100425086210b42168423084212843108421,0x4210da010421c042d0806312f0b2356008563194a2288212ac831c5e26c441885642962118421084210842b0802128431084610e02168421084212843108421,0x210421c048d12f0b0856511441095646c44f10621590a588421084210856100425086210b421c0421084212843108421,0x42134600842d08023091a2235631ac21594a22944310425591b11362218c41885642962108421084610842158401094218842d0842d0802118421084212843108421,0xa821886218a83084210d0211846358043251631ac2158c652d0a01086310821084ab210634a68210c621042900429590852a4230868108461084210042158401084a10a421184340802108c21084210ac210942148421088691504910d2010c214802122c49295284a42148429,0x5410862150630853410c6910c6b0089458c6b4ac43194b428043188a10956418d29a0863121210a564295211843408461084210ac20084a10a42118434084211842148421584212842908421,0x2a084310a831853410c6910c62250231852b10c652d0a218c45084ab20c694d043189090a4852a42308681084610a4210842508521,0x1884310c621852618d2218d601196418d69588634a40218c4848429590230840108c2108421584214842308421084610a4215842908421,0x18c431884310c6218861318c6498634886330046310c620c66318431a4c6488c64804318909084c620461084210842108c214842608521,0x3188631042218862188614a0c618d2218cc0118c431063318c208c21084210842118429084c1,0x13910c40846310c4312449418c31a44150421084210842308521,0x1886d906310c6218922318c930c6912764319223192010c62424210a82108421084211842908521,0x18c431884310c62188614a106498634886330046310c418cc63082308661084c10042308421084c108461084210842108c214842608421,0x4e443106310c62189224a106498634882108661084c100423084210a82108421084211842908421,0x83188631244930c69124044804318909084210840108c2108429084010842108c214842908421,0x1442114418c4310c624a504124c31a44631884224044a8431890908421084210a8211842108521,0x854a2288310c43189284a50930c6910421084215042308421,0x232210831886218c4942089124c31a441084210876108c21084260842408021084211842908421,0x2106218d284a46902644224c91a421084c1d8c29084210902a0846948421,0x9410c62150691268218d22290b428043188a148089a086312121094a908421a0423084210942148420084340842118421484212842908421,0x10821108218c42188441a5284104420863488a52108521085008631142631884211202108218c48484252a421084210848108c210842508521,0x1084841104310c4220d284a50420863488a5214a4210a010c6228421084210902118421084a1,0x84110431886211069420891108218d22294842908428043188a1084210842408461084212842608421204010848108423084290842508421,0xa8210862a0821086810802118d601128b5ac410ac6329685008a2104212ac831a5341090010821480214ac8429521184340842008421080210ac21084a10a42118434084210042108421584212842908421,0x421084210842108421084210421088210842110401109601084b5ac841082158845108a0114a210845108210956410902108487a04210848008410a0010a164214a8088211042178421084410042108401085610842508501,0x84210842108421084210821084410842110401109601084b5ac821042b08845108a22944211442084255904240842121e81084240042085010a164214a8,0x108421084210842108420842108422085010842212c021096822c810ac2211442288a5108a51082109564,0x421208210944108210842108821404210948211445288a510421,0x42129441084210842084211042108441004a4108a229442288210a24420842121e8108424004208501094a8,0x842b884212944108210948211445294a2448841084245d08421e2114a8,0x8421084210842108420842212c021096b12d64108a211445294a5108ab208481084245d08421e212164214a8,0x21084210842108421084108421084220844100421109601084b1096b2042b108a2114021144229442084255904240842108481090f408410a0010a164214a8,0x84210842108421084210421120221084240908109621096212d6442c821144228845108a5108a809564,0x42108427884213c410842108421088210844258046590425ac810ac42421e2108481090f408410a02142c84,0xf208427894a23c410842108421104210a244221e2108481090f408410a021,0x842108421294410821084210882110401084a4108a0108a229441085122104210842408487a04208501094a8,0x42108421084210842108424044212108109001084b1084b5ac8212164108a2114452884228845404ab20441088210bc210844100421404210ac21084a1,0x4210842108421084210421109621096822c8211442288a5294a2115640882110421404210bc210ac21084a1,0x21084210842108421084108421084220850100421109601084b411640856211442280452884528841084ab20441088210a021085e108421080210ac21084a1,0x42108486884213c4108421084210a02108442580465910459021584410bc210a021085e1084210842158421,0xf22088689447882108421084214042108421085e10a0210bc2108421,0x8424104212882104210842108821404210948211402294452882108421084410a0210bc2108420084a1,0x421084f10842109e208421084210844100442580465916b208410ac42421e2121e81084240042085010a164204410bc210bc210844100421084210ac2108501,0x1e45288f1084213c410842108421088200a244221e2121e810842400420850108421085e10bc21088200842108501,0x3c88120ca511e2085122110f10908421087884108421784280842f08501,0x42109061084f1042212c0232c8812d6410908788484210843c4242c840882178421404210bc210ac2108501,0x1084a5108210842108420842110421084220802520845008a51084510421448841084243d02108424004208501094a808421088217842108820084210042508501,0x42120421094a208420842520845008a52944891082108484210843c42295010842110428080217842508501,0x42108421084210842108210884b008425a04b5904228845008a5294a211564109021084842008421e212164214a8088211042140401085e1085610842508501,0x541084315041084340840118d601128b5ac410ac23194b4288a2104212ac831a534109001082148429590852a4230868108401084215842508521,0x4210842108421084210842084211042808421104425804212d0b2104208561108a21144528842114420842559022084410850108422080210842b084a1,0x108489108210842108410842208501084220948211445288422882108541088210a0210844100421084a1,0x128200854104210d021004a42d0a2288210a404226821200210429084a5484010d021080210842508521,0x10822104a50882110410842109021504a5210a4210a228821098c62108448084210424284208521094a9,0x8424208825094211041084212042a094a4294842144510421,0x1082110519084410882084210842120432094a4210a4210a228821084c108424080212042190421084a1,0x210ae210842b884229042288a5114489108210848ba10810842295015042208421084410042508501,0x108421082108841b94a529445286089210822082109020a0254282a090220882128501,0x2108421084210842108425804212d6b10962108a21144529445108ab208481084245d084084212164214a8088211042108422080215842508501,0x10842108421084210842108210844108820084220884b00842589621096208562114422804228842114420842559042408421084810842120021042800428590852a02208441084220842108820084210842b0842508501,0x2108421084210842108421090110842120421084212c4212c4b1084b12164108a21144228842114422a02559022084410844108422080210842b084a1,0x42108421084210842104210842108821404220884b008425a1641082158845108a0114a2108a2104212ac81104220842140421088210842108561084a1,0x21084240842108410842108421085010882212c0232c8859042085611042108428084220842108561,0xb9112220421084108421084210a0211042a08421085010844108421,0x210912208421084108421084410a021104a4108a0114a2114410842a0842208421404210882108421084a1,0x21084210ae21084210821084210882108441109601196412c4212c410ac4242262108481084212002104280850b21022084210844108422080210842b08501,0xb904210ae215c421042108421104211051221113108424084212002104280842a0842108441084410042108501,0x2108421084215c42104210882110401088252084500845108a2084289108210842120421090010821404252a02a08422084211042108820084210842508501,0x2a084218a821a429a090010c6b1128b5ac495906329685114422a425590230868108401085210842b08421284230868108401084215842508421,0x1084210842108421084212c4212d0b2084211442288a5288a211564088211042140421088210ac21084a1088211042108422080215842508421,0x1084210842108421084210821084410a020084220884b008425a164208410ac4228845008a51084228841084ab20441088210a0210842208021084200842b084212842208441084280842108820084210842b0842508421,0x210842121a21084210821084210a02108441109601196442c8410821584410e4210a0210842208021084210856108422084210850108422080210842b08421,0xc91122110d1084210821084210a02108441084210e42140421088200842108541084210a021084410042108421,0x421224420842108421042108821404210882520845008a510845104210842108821404210882008421004250854108441084280842108820084210842508421,0x1884200821084210802118d60119645ac410ac634a40212002104290852b210230840108401084210842b08421484230842108401084215842908421,0xc6210c62108d7108c2084210842108420084633004631086310c61042618d2632442118c900848c88410a4213188408c2108421084210bc210842608521,0x318863104210884a1184108421084210cc2118cc0118c4310c61042608c21084210842178421084c1,0x9c88620421989423082108421084219842150421084210842f08421,0xc421b64d88d7118410842108421080214ec8431922118c900848c88410a4210a82108421084217842108521,0x1368d88d221902322624210212821085020bd01,0x1084830842308c0310c6309064084644c484204231041084210a04179901,0xc6210c621094d108c2084210842108433084633004631086218c2084c11843308421098200843308421084213042108c2108421084210bc210842608421,0x272210c49894d108c2084210842108433084210843308421304010cc21084215042108421084217842108421,0x200401042108421004290108900848008410a421084210802100421084290840108421080210842908421,0x14421144528441284108421084215042631884211202112a1090a108214842108421084215042a0842108521,0x842a511445094250821084210842a08421084210842a0854108421,0x4644210919084414841084210842108641084210842108421d843208421084c10842408021084219042108421,0x88120c20084012244222621210842042108210842008501084410a0215042108428084410042808421,0x4d222846409084042a30501405410842840421,0x8a0822093121080843b40501505440842840421,0x80008410842208244521a2108c8109020a0210a83709822084280a82108421105e140421,0xc01080108422082089210822093109020a021084210ec41b84280a82a090210882140421,0x84008000842100409910842248648b220a421084210983bb8429084210902a085e148421,0x42109061084200842580465910b109621090898848421081084242c84088210042140421088210ac2108501088210842140422080215842808421,0x42104c2300c63090a11902421062082a098214042608501104210850640421,0x42108421082108441008c0310c609848521a2108c8109020a0262082a0dc210982110421084c10a02208421084220bc2640421,0x4a080215041084340840109485a1402288210a404226821200210429084a5484210868108021084010942148420084340842100421084212842908421,0x210422104a5084410882084210842408541094a4210a4210a011441084c63108421120210841090a10821484252a42108421084212042a084210042508521,0x21084841104a1284220821084212042a084a5214a4210a0114410842108421084240854108420084a1,0x42084414642110422082108421084810c82129484214842140228821084210842108421204320842100425084c108421204010848108432084210842508421,0x84240842108021084520845008a511448910821084842108108422950108421104280802110425085010a821088210850108441004212842808421,0x10822114a511410411041090841501084480dca1405415048108821404a140421,0x842108410844110405294a5114050c112421044104212041404a808421084420dc21014280a82a084240844108821084a140421,0x8421084210842108421084b008425a16212c42114422804529445108ab208481084242100420421090b210a540441088210a020084220842b08421284280844108821085010844100421584212842808421,0x6010c4310c63084210842108c231ac435ac231ac2158c652944218c41084ab20c69488431882148029590a5484610842118421080215840109421484434a4024886910c2148424589252a50948429,0x18de210c636804310c4318c4218c2108421084210842308c6b10d6b2116118d610ac63294a2108a510863104212ac831a52910849488431882148029590a54846108421084210846108420085610042508521,0x31bc4218da01086218c4218c2108421084210846118c435ac84584630842b08c6529442114a210c6208425590634a5221252218c410a429214a9,0xc2118c4310421084230a88a510630842a094a2114a210c6208425510c61252218c410a429214a9,0xc6f10c636804310c4318c4318421084210842108c231ac435ac8b08c6b0856118ca52884528843188210956418d294884948843188214852b214a9,0x6108c62188210842118544528831a821504a5108a510863104212a8863084948843188214852a214a9,0xc6f10c636804310c4318c4318469085284252818c431ac435ac8b08c6b4ac83194a5108a510863115212ac811842108421084230852108561084a1,0x6108c62188c64250318944528831a92a214a2114a210c622a4255102108421084230852108541084a1,0x610846310c410842108c2a2294418d410a8a5108a510863104212a88630849488431882148029510a548421084210846108420085410042508521,0xc0210c43184210842108c231886b08c610856118ca528843188210956418d2910c6208521490a5488694804910d22184290848b124a54a129,0x18c4308421084230a8845282318421504a5108a510863104212a8863092910c6208521490a54a5491252d4804910d22184290848a124a54a129,0x30086218863184210842108c231ac435ac231ac2158463294a210c6208425590634a44218c410a429590a548869480421a44148424588a54a129,0x18c42184210842108c2a5108a504635042a094a2108a510863104212a886308424a44218c410a429510a54a5491092d480421a44148424508a54a129,0x30086218863184690852818c431ac435ac231ad2b20c652944218c45484ab2046108421184290842b0842508869480421a44848424588a548429,0x18c42184c64212818c4a5108a504635254429442114a210c622a425510210842108421184290842a084250a5491092d480421a44848424508a548429,0x18c42184210842108c2a5108a504635042a29442114a210c6208425510c610849488431882148029510a5484210842108423084210042a08021284290a549124496a4024886910c2148424509252a50948429,0x2a084310a8308421a042308c621928118c210ac23194b4288431884108425590831a53410c6208521490852a4230868100423084210842128429088691504910d221842900424589252a50948429,0x5410c4310c54184210868108c231ac021928b18d610ac23194b4288431884108425590831a534108631082148429590852a4230868100423084210ac212842908869150421a4020a42122c452a50948429,0x2504318854184210d021184a42168510c620842901089a0843188410a421295210043408423084210942148482150421a4020a4252a50948429,0x42088410c62188441842108424084612948421484210a218c41084c631084224042108210c6210429084a5490822104220843200412048521124,0x4212104410c43108830842109021184a5210a521084288631042121044208441086400824090a4,0x841088218c4218844184210842109021184a521084290842144318821084c108424080212042118421084a1210422104220843200412048520424,0x2a086218862a0c690853410c6218d621928b18d69590632968510863108a9084ab210230868108461085210842b08421284230868100423084210ac212842108869150421a4024242122c452a42148429,0x621886218c41084210846118d601196418d610ac634a40210c62104290852b210230840108461084210842b0842148423084210846108421584290842110d2612443480410a40122c484a42148429,0x18c4218c621886218c4218821084210842108c231980231884318831982130c6931922108c64804218c4208521098c42046108421084210846108421304290886631846118c2308660082130024308c930426,0x6310c6310c210844310c4310421084210842308c66008c6218831982130461084210842108c210842608866318463184610cc0104260048610426,0x13910c408423188621882108421084211842a08421084210846108424118c23184219802084c008426,0xc421b6418c43188620842108421084614ec8431922118c900843188410a4210a82108421084211842108521208c6118c210cc010426004c930426,0x18c4218c621886218c4218821084210842108c231980231884310633042608c2198421084c1004211842108421098210846108421084210846108421304210886631846118c23086600821300243082130426,0x4e4421883188631086208421084210842308421086610842608021184210842a0842108421084230842108424118c2118c210cc0104260042130426,0x20c6218c410842108461480844804218c4208521084210840108c21084214842008421084610842148421090461086900821480284a42148429,0x1442114418c4310c62084210842108c2631884211202112a1086310821484210842108421504230842108521210442088210c80104240048920424,0x10854a2288310c4318821084210842308421084210854108c21084242088411042190020848008424,0x8c884210631086218c4108421084210846108421084210843b0846108421098210848100421084230842108424208442088210c80104240042120424,0x2106218c21084610264421089219221882908421084260ec610a421084240a821185210848410884190012012409024,0x128218c42a0c210868108c25210b428043188210a4042268210c6210429084a5484210868108c2108401094214842008434084211842108421284290842120922a0843480410a401295284a42148429,0x420844208631086211061084210848108c252908421484210a010c620842631884210890108420843188410a421295210842108421090211842108021284290908220884110441086400821200242908920424,0x4210908220862188441842108424084612948429484210a010c6208421084210842120423084210042509082210822088210c80104240048520424,0x841088218c4218844184210842109021184a521084290842140218c4108421084210842109021184210802128426084210902008424084211842108421284210908220884110441086400821200242902120424]
def qvc : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0,12,24,13,19,25,26,3,9,10,16,22,6,18,1,7,2,8,14,20,15,21,27,4],rfl⟩
def qpa := (0x118843c210d8842a21078840c21118803c200a0801c200408004201187c3c1f0907c0e1f0087c381a0d868281a07068101a0106838190d8642a19078640e19008643c180e8603618090601e180306046170e85c2a170a05c0a170905846130e84c2a130a04c0e130084c3a11078441c1102844240d078341c0d03834020d0f030280c090301e0c03030100b0282c0e0a0302836090a8241e09040240e090302436030a80c1e030400c0e030200c3c00090001c00030000800,82)
def qdi := q47 q83 []
def qra := q7x 0xd6d7574d4974c6d28b473d14b423cedf383cd13313cbcb2c3ca13235c84b1f2c7871c2c64f163c50b104c3c70d2c3070a2c247072c10c000c0c4000c084000c046fd4be16f35bc0eef1bad2e83b98ae33b6a6d82b5c6d340002d21b4440000002cd4b304000b2c6c0bafc6bd2af04000ae88000ae46b63aba2aa4aa0aa53a7da9e1a6ce974a54a923a444000a4068e2a346876a148000a10683100028219f1a7b19e4a7549c526f29a966910002663989260200025f196d0000964a57200025610002524944400093c800093864b3911e3c88e8a3918dca343000233100023218b562c18a8a2910002281898a2330002203862214484c60f483860d182500000002072810c000808800000020027ed5fa10001f917dc9f610001f517cc9ec77a89e7300000007949e410001e317885df37785dc276c5d83758800074cdd217409cb57285c737185c42704c0006fc80006f85b956e040006dc5b520001b320001b216b55a85694da2367919b36649963649190263c58d2628d882614d84160898025f4d7855cd57035b116a25a09635571d5a25591515529d46450cd41250053c44d992e84a9123748851f300011e1461913544490f243850950000000418d05141040003f98f593d04f313c48ec53920e2237ccdb43684d823588d510000d41341000033c4c963150bf62f0cb932d14b222c08af10000ad22b04a75290ca0427889c226c498325c495224508e3230888421108221fcc7e11f447a31d547051b886c21a88664189060200005e217445c116c45a1000000015cc51612d84a11208471000000011484230fcc3a50e083530d0400000000000c4c2f20b0c2b10a840000a442720948205069816400000000000133048411104040f1000000003480a301cc007 0x5a5298ae98d16d1ac2860403d8068b419015c1942840343d4050b3a5316d32c2b63345040807a00d16662c2dc966568c80b60d99400261e60404f00807900d1681a626c0343c40509a80a0f000e2d064c4d00687780a16a92dad295a59529cb19939671ad2660403b8068b119013201a1da0285952c8b09931310201d8034588c809700d0eb01425a0283a8038b119612c01a1d202858d2c8b099312b0201d00345998c8b225696032d25404c39c080aa8d61240262b834c45c0688b00a15c1a622a034574cb4ad8d69140202b4c6454c6b0888131511ac1cc040558c80aa0d015219a2a005853c098ab49654e02729a04c5524b2a601394b0262a525952809ca78cd14d01a29602853deb0a6bd614b7ac2a1264538668a600d14a0142af565554c80a98d015119a29205a5118c89ea5612532623434c440080a2b1013b4a62323344e5280a2b169374a623034043c0689b19011719428404c4d46688b00713432028434c454050a33d6d4462126694c50ccb4949909231a12283345040b48701093e6202749644e12b09f3139374ac26034e4340689ca4d13849a27294e4e1284978d090c01426a0404d46809e3d3d3b627a74c434dd26c9b1939323212506364b8684910cd9340272160364b46689919612c1a025e6584bcc54968cd12d1a62609364b8cb0960d013f7a7a7ac424cd2b09899392732125634e4846848501092832624033444c6508480d11f1942100284a0cb08f0cd10701a24ac4c4a52c89399611d1a02243344180808280d1256212383424100848c25012232624033440c0688f8ca1020142446584786688080d11f1a023e34c480cb08f0d310001a234c4c48d2c89099611d1a02383343fc0808c2560fe01a1fa0284580808b010119627a3093645c69c898cd9150271f80363ec050899960fa01a234c424512b0890d08f902121e958434c98828d00fe0202186403f406887a4d10b32621233440c0687e00a10c3262186284206508100a10d49a21665841c6688080d1081a01f601c42069882a5010932c20e34c3e805082a4d10001a1fa634408680810d30fe4a02066584046988000a0fd3261fa6283ec0507d8d30fe49a1f86583e80688831010e4b2214658418680820cd0ff0201f203451de9ca031912a4ac24c64e490c808d8d39111a01f004e3c4c807a8130f019a1de6403d4698772530f632d1e805a3c0080780d00f27a79e264e3b4c84758d08ef0271d43343b4cb0748d00ea19a1d434c3accb0748d00ee4ac1d864e3a069c79b190e74ac1cc3345adee0afb1915e4a62b264c560c80a40d90f702c1ca04c38a4b0703d60da19a1a6058364668714990df7a61bac4c3606686b8cd0d619a1c126437de986e3130d519a1baf4c3718986cbd30d76261a404c365eb06b3100d77ac1acc4036a4b26c3d38d56271a204e3340986900a0d27ac1a72643440506700a0ce7a699f25933405071d594e192d1bcf5a36d8b46a0cd0d002d19805831c0686200a0ca32d18c04030c06864313cc71a718c95831069c61a560c963218a04c3080805c00d0c032716e0402cc0805d1930b41a01640342ed2685880d0bb4a11723422c0050578070b931515c02a2f18865d24d8b81a116c3362b406c5400a0b44a016c34c29c0685300a0b449b14a0362c06805300d0ac01515e0362ac03c578c70b14a11606282b80845500d8a80141560402ac6385618a0aa02614c6342a00805318a0b249a15a34c2a40845380d0a501417ac422dcc985a8d08b319a1480422fd2b05f1900a302613a6402546504380d09c4a61286342846b44301009b32013c34c1fc0684d0cd06a01413cc4126466c3380a09f7a793064227469c3300d09a1a00c602816c0384d25005a00e136c4e26469c2c80a09832c0b00342712b04b99385702008a02825469c2200d0944ac08604022ccb0408d3042014114958200c98490d084a1a00820342392683e99005619a0923281000b03b19008d19a07e0281ccc68460ca84819407c04c1bc6681e80706e19a07804c23529c4619386c1a011204e0ec03847b13c8e4a70d664022c66c238cd0880270740280f06983480d03e3260d03342240542300a0404a691062a19c6682a80a84500e120c4f22926c3319005419b08832821c09c1c80d88349a0f065814c6981c00d07532c0ca34c0dc050381930821950da34c1958844119086c1a606c01c21188641a5086b3260c834220466c1a80a07c4a68fc9411ed26a3b98a86319a0a432a1a80801a00a87a49a0e8628188668280ca07c6268fcc411e526c3998a06119b09e3280cc0983918a07a4a00e26280c80503d25007c7a70f6c4e1e529c3818a0511a00620281c8c983a19007131a0c03340c0038378ca02f00e0be3400b80382f0ca0724a08e8935174654370c782d0200e4c421c5284368c782c00805604017d26c3799086e1a10da3361a4084150040776218ec9431d526e3999087031b0b83361b06543401082900e0b60280ac080168d006900f0d49350ccc82340c785a01509c01e1fd8863ea50c7849b8d662a16466c268ca86702105002a17c698138070654a08b834c0980383118d46018f0b603409403c2f0c70624a00ba31c178668120040230080bc6341812842f98d45d1a104401016cc6831a508613218a263517063c2d01082100f0a6941190c542c8d302001510ac4320126c331930581a109833607c06c2418a04f19a03c04c078c98230ca04e01a0ac94e11cc68268d005502703a0281446980e00a05032003601c0680382824d41902003234014988628a4d84f32109c04206003829b1084d1a602e0281292802a19604c1a602c03411cc980a80a04831402804c04c0802419084602102401c04c6800a19044618f09294311cc5422810811015094936110c980800d83b1a606c0400e8c981a8d004201b02a0340f8c50198cd01e01402801c0bc6681e80a02d19407801e04c0381600a02b01407a6420f06841500d03f4a187c6420a46681d80a812014080c4e0e8c50140d001d01402201c0c46980e01002e1a604e04009d26c1501003749b85234009806c1b00a83231a06031c0940680d80702d18e03201c0c92840d00d02401405801c08c068158048233150583360ac06c1824dc2f31b85c62b0b466c1100a82a00f068c430cd2841898d82918e0420360600381181002731a8440400900201218d82319484a9420686681100401c32004c31c0840981c25083531405034c0800840b80a01318e032028078c84090ca01801a03404006d26e0d18a81919b0389360600800a98d01d1a602e040048680098c701319b0289420486380a98a0111a60829340e4cb00f8d301601a0200282458844325605732609634210c668078108a063212c95824cc800701300c4a0016640028c68030d60051ac00804e00c09c020cd00301a00c640014680010168084a600e64c0046c87227fccb4ff1829fd2893f606a7dc094f78001ff 14 4 13 9 1 4
def q1b3 := qqk 9 22 0x12cd6c32c5b46cd6c7b83964b7674ad59cc99681ad59d8c9604b25952b5604b2584cb162326584cb560632395298e532d56c6995c1ad56d8c95a326394c80e5ab2d264b3563205264b3541a05264b35219a5264c94a7ac53c6694a7ac5340694a7ac52c0514a02d5246c8e57a73e1eb74162d5158854132d5046994202d5058c8f87a7cad89d3e6214ade9f34627cd1887344a74e12853849b4d0c9d341a04d409d344ac4accb1323274ad26d2c3154bccb12c1a64b46812c1a74ad2b0f84b249ccb12832c49cc9cf8621494c80f84b2470cb12232c470cb11e1a647c6991e1a04706691c1a73e188512627c5526d151a7454081160274552b11232c44c685121a03e1880f949a43d2c8f949a42cc510c32c42ccb0f932c41c699081a641c680f949a414668f932c400699021a6400051000203e5268fa3143f4cb0fa1a63ec068fa01a3e409cf802c394cb4f41a63d40b4f4632399e9eef3273bc680f00273bd2b0e832c3b4c9ce832c3a4698ea1a03a469ce84ac398668e60263953fe00ab2b324c8e292d3324c8df7a637deb4cc7a6371898dc62d3324b2d57ac365e9cd57ac359880d6627354668cc932345eb0d20143440b4cc92cb35e9ace0143340b0cc4ff000cb4ca63230989ec71a731d2b0c602630869cc44ac30c080c24fe800c9cc04ac28cc80a3621291886b84a12ed26cb83152e4684b8326290698b61a129126cb419a291268a54a12b8c50ae18e2bc084ae1a6294c50aa18e2ac098aa021294080a801a294c50a6014294084a402628d3f6001ad2858c80e7a7a758829e1a72752b0976272652809a1a7264cb09832725d2b00e1a72552b0943200386849262103d89e87627a2d29c8b4a7230c9c8c19b22d26c87015224c548802721d2b00f621961886814a1204c848219b20526c5862199d8827e4a199de9c796271e52807a4a71e526e676219b12866c49b9b126a743211b1884714a11c4c6c6c3211b46846d19b1b46546c31519d26a6800f1a463c6802119cc98584a0994c54594a1169280623219692845d31a974c685e1a117463c5a31a16c0845a1a61646845832603d29c55027154cb04c6211358864e49b13926a503211380844e1a61346984c1a103d26c444a1914c844831511463c46021114c984419a03c06c4249a04189c3a4a18ecc843b3210f06843c0150ecc503a32c0412842049b8d805436314081886294a10a52843231b0a526e2a31b8a8c562a19b0a866c2b01b0ac03c2a18e0a46982031a89c638214a1088c6c2319488c02022026084084201a6040c841e1a605d26c1849b864c541919b0640801802005c068103140452841219b04c638121a60440501002103c0980e4fb8012800a320028c680a4f780129801326004c80021a00086680301a00c0b4021b20043fe00
def q18a := qgx q1df 82 (qj7 q83 0xffff80000000000000000000000007c0780180000000000000080000180003f000000000000001ffe003f07e000000000000000003e07e001f87c00000000000007e00000f80007c0001ffff800000000000000000001ffe000000000000000000007ffe000000000000000000007fe000000000000000000007ff 0xc30c0004104000800004208200008658480080000000041000000000000084e000838510422041c70000f01e0002084444082100006006000180c04104045060004a08010a8820688001860c20840001040010821040869810602082021002081000330404104042104102004020d8e30800420820040884080021 82) 13 q1b3
def qos := q1fo q1df q83 13 1 q1b3
def qu2 := q3f q1df q12p qvc qk7 qip 5 31 367 qos #[] qra qpa q18a
def qr1 (t : Nat) : Bool := let s := qsk q83 13 1 t; !q5g qdi s.2.2.1 || q1iw q1df q12p qvc (q2x q174) s || q1td 367 qos #[] qra 0 t s
set_option maxHeartbeats 0 in
theorem q74 : qs6 0 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q2g : qs6 256 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q31 : qs6 512 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1u : qs6 768 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qy : qs6 1024 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1b : qs6 1280 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qz : qs6 1536 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qx : qs6 1792 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1q : qs6 2048 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1d : qs6 2304 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q16 : qs6 2560 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q19 : qs6 2816 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1o : qs6 3072 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1n : qs6 3328 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem q1f : qs6 3584 256 qr1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qw : qs6 3840 256 qr1 = true := by decide +kernel
theorem q2y : qs6 0 4096 qr1 = true := (@q4n 0 2048 2048 qr1 (@q4n 0 1024 1024 qr1 (@q4n 0 512 512 qr1 (@q4n 0 256 256 qr1 q74 q2g) (@q4n 512 256 256 qr1 q31 q1u)) (@q4n 1024 512 512 qr1 (@q4n 1024 256 256 qr1 qy q1b) (@q4n 1536 256 256 qr1 qz qx))) (@q4n 2048 1024 1024 qr1 (@q4n 2048 512 512 qr1 (@q4n 2048 256 256 qr1 q1q q1d) (@q4n 2560 256 256 qr1 q16 q19)) (@q4n 3072 512 512 qr1 (@q4n 3072 256 256 qr1 q1o q1n) (@q4n 3584 256 256 qr1 q1f qw))))
theorem qtb : qdy q1df q12p qvc (q4c q12p q174) qdi (q1td 367 qos #[] qra 0) q83 13 1 = true := ql (fun _ => qb (by decide +kernel)) q2y
set_option maxHeartbeats 0 in
theorem qpj : qs6 0 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qll : qs6 16 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qlv : qs6 32 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qio : qs6 48 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qk0 : qs6 64 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qk3 : qs6 80 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qln : qs6 96 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qi1 : qs6 112 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qfl : qs6 128 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qf2 : qs6 144 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qeg : qs6 160 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qha : qs6 176 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qhh : qs6 192 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qhl : qs6 208 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qff : qs6 224 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qik : qs6 240 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qf7 : qs6 256 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qew : qs6 272 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qi9 : qs6 288 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qhe : qs6 304 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qi0 : qs6 320 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qhv : qs6 336 16 qu2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem qgw : qs6 352 15 qu2 = true := by decide +kernel
theorem qgo : qs6 0 367 qu2 = true := (@q4n 0 176 191 qu2 (@q4n 0 80 96 qu2 (@q4n 0 32 48 qu2 (@q4n 0 16 16 qu2 qpj qll) (@q4n 32 16 32 qu2 qlv (@q4n 48 16 16 qu2 qio qk0))) (@q4n 80 48 48 qu2 (@q4n 80 16 32 qu2 qk3 (@q4n 96 16 16 qu2 qln qi1)) (@q4n 128 16 32 qu2 qfl (@q4n 144 16 16 qu2 qf2 qeg)))) (@q4n 176 96 95 qu2 (@q4n 176 48 48 qu2 (@q4n 176 16 32 qu2 qha (@q4n 192 16 16 qu2 qhh qhl)) (@q4n 224 16 32 qu2 qff (@q4n 240 16 16 qu2 qik qf7))) (@q4n 272 48 47 qu2 (@q4n 272 16 32 qu2 qew (@q4n 288 16 16 qu2 qi9 qhe)) (@q4n 320 16 31 qu2 qi0 (@q4n 336 16 15 qu2 qhv qgw)))))
theorem qpf : qs6 0 367 qu2 = true := qgo
theorem qw0 : q1tq q174 := qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) qyb) q119) qtg) q1ex) qt8) q12s) qx9) qrc) qt4) q1ap) q144) qt9) qzb) q1b7) qwz) qtf) qsy) qwc) q1hf) qw8) qyj) qxs) qzr) qrv) que) qxp) qtd) qrh
set_option maxHeartbeats 0 in
theorem qsi : q1u6 1 q1df q83 q12p 14 := q1tx (qmp (m:=q1df) (g:=q12p) (w:=36)) q17g qw0 qtb (q95 (q9 q1df q12p qvc qk7 qip 5 31 367 qos #[] qra qpa q18a (by decide +kernel)) qpf)
def q8w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [7, 19]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [20, 21]⟩, ⟨.not, [22]⟩, ⟨.or, [23, 24]⟩], 25⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp4 : PEqualNP.MetaComplexity.FanInTwo q8w := by
  intro g hg
  simp only [q8w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2n : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 q8w := by
  have h : ∀ j : Fin q8w.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt q8w j.val).inputs, i < 12 + j.val := by
    decide
  intro j hj
  exact h ⟨j, hj⟩
end PEqualNP.Outside.V_meta_124924__k14_aux
open PEqualNP.Outside.V_meta_124924__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124924__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15163145737 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15163145737 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  constructor
  · refine ⟨q8w, qp4, q2n, by decide, by decide, ?_⟩
    decide +kernel
  · intro C hfan _ hnot hrep
    by_contra hlt
    have hle : C.size ≤ 13 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
    let raw : List (BitVec (6 * 6)) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
    let target : BitVec (6 * 6) := 0x387cb3e09
    let stock : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820, 0xfc0000000]
    have checked : q1u6 1 (q1cm (6 * 6)) stock target.toNat 14 :=
      ql5 (by decide +kernel) (by decide +kernel) (by decide +kernel) qsi
    have root := qs (raw := raw.map BitVec.toNat) (by decide +kernel) checked
    exact qan raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
      ⟨C, hfan, hnot, hle, hrep⟩
