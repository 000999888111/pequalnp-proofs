import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124851__k14_aux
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
def R0 := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
def T0 := 0x1dc75a8ac
abbrev CB := Nat × Nat × List Nat × Nat × Nat
abbrev CH := Option ({ rows : List Nat // rows.length = 24 })
def M0 := 0xe38e
abbrev G0 := T0 &&& M0
abbrev S0 := q48 M0 R0 [0,1,7,8,9,2]
def M1 := 0x596016
abbrev G1 := T0 &&& M1
abbrev S1 := q48 M1 R0 [0,2,7,8,10,3]
def M2 := 0x269a6
abbrev G2 := T0 &&& M2
abbrev S2 := q48 M2 R0 [0,1,7,8,11,2]
def M3 := 0xcb2c80
abbrev G3 := T0 &&& M3
abbrev S3 := q48 M3 R0 [1,2,7,10,11,3]
def M4 := 0xd00d34
abbrev G4 := T0 &&& M4
abbrev S4 := q48 M4 R0 [0,1,8,10,11,3]
def M5 := 0xdb6db6
abbrev G5 := T0 &&& M5
abbrev S5 := q48 M5 R0 [0,1,2,7,8,10,11,3]
def M6 := 0xfffffffff
abbrev G6 := T0 &&& M6
abbrev S6 := q48 M6 R0 [0,1,2,3,4,6,7,8,9,10,11,5]
def M7 := 0x36db6
abbrev G7 := T0 &&& M7
abbrev S7 := q48 M7 R0 [0,1,7,8,10,11,2]
def M8 := 0x38e
abbrev G8 := T0 &&& M8
abbrev S8 := q48 M8 R0 [0,7,8,9,1]
def M9 := 0x32032
abbrev G9 := T0 &&& M9
abbrev S9 := q48 M9 R0 [0,7,10,11,2]
def M10 := 0x34034
abbrev G10 := T0 &&& M10
abbrev S10 := q48 M10 R0 [0,8,10,11,2]
def M11 := 0x32cb2
abbrev G11 := T0 &&& M11
abbrev S11 := q48 M11 R0 [0,1,7,10,11,2]
def M12 := 0x16596
abbrev G12 := T0 &&& M12
abbrev S12 := q48 M12 R0 [0,1,7,8,10,2]
def M13 := 0x6186
abbrev G13 := T0 &&& M13
abbrev S13 := q48 M13 R0 [0,1,7,8,2]
def M14 := 0x34d34
abbrev G14 := T0 &&& M14
abbrev S14 := q48 M14 R0 [0,1,8,10,11,2]
def M15 := 0x9a69a6
abbrev G15 := T0 &&& M15
abbrev S15 := q48 M15 R0 [0,1,2,7,8,11,3]
def M16 := 0x596596
abbrev G16 := T0 &&& M16
abbrev S16 := q48 M16 R0 [0,1,2,7,8,10,3]
def M17 := 0xd80db6
abbrev G17 := T0 &&& M17
abbrev S17 := q48 M17 R0 [0,1,7,8,10,11,3]
def M18 := 0xcb2cb2
abbrev G18 := T0 &&& M18
abbrev S18 := q48 M18 R0 [0,1,2,7,10,11,3]
def M19 := 0xdb6d80
abbrev G19 := T0 &&& M19
abbrev S19 := q48 M19 R0 [1,2,7,8,10,11,3]
def M20 := 0xdb6036
abbrev G20 := T0 &&& M20
abbrev S20 := q48 M20 R0 [0,2,7,8,10,11,3]
def M21 := 0xd34d34
abbrev G21 := T0 &&& M21
abbrev S21 := q48 M21 R0 [0,1,2,8,10,11,3]
def M22 := 0xac0ac0aeb
abbrev G22 := T0 &&& M22
abbrev S22 := q48 M22 R0 [0,1,3,6,7,9,11,5]
def M23 := 0x36036db6
abbrev G23 := T0 &&& M23
abbrev S23 := q48 M23 R0 [0,1,2,7,8,10,11,4]
def M24 := 0xac002b02b
abbrev G24 := T0 &&& M24
abbrev S24 := q48 M24 R0 [0,2,6,7,9,11,5]
def M25 := 0x74001d01d
abbrev G25 := T0 &&& M25
abbrev S25 := q48 M25 R0 [0,2,6,8,9,10,5]
def M26 := 0xd80036036
abbrev G26 := T0 &&& M26
abbrev S26 := q48 M26 R0 [0,2,7,8,10,11,5]
def M27 := 0x4d34c04c0
abbrev G27 := T0 &&& M27
abbrev S27 := q48 M27 R0 [1,3,4,6,7,10,5]
def M28 := 0x9e79e7
abbrev G28 := T0 &&& M28
abbrev S28 := q48 M28 R0 [0,1,2,6,7,8,11,3]
def M29 := 0x9c09e7
abbrev G29 := T0 &&& M29
abbrev S29 := q48 M29 R0 [0,1,6,7,8,11,3]
def M30 := 0x1c01c7
abbrev G30 := T0 &&& M30
abbrev S30 := q48 M30 R0 [0,1,6,7,8,3]
def M31 := 0x9a6980
abbrev G31 := T0 &&& M31
abbrev S31 := q48 M31 R0 [1,2,7,8,11,3]
def M32 := 0x1c7007
abbrev G32 := T0 &&& M32
abbrev S32 := q48 M32 R0 [0,2,6,7,8,3]
def M33 := 0x8e38c0
abbrev G33 := T0 &&& M33
abbrev S33 := q48 M33 R0 [1,2,6,7,11,3]
def M34 := 0x1c01c0
abbrev G34 := T0 &&& M34
abbrev S34 := q48 M34 R0 [1,6,7,8,3]
def M35 := 0xf3cf
abbrev G35 := T0 &&& M35
abbrev S35 := q48 M35 R0 [0,1,6,7,8,9,2]
def M36 := 0xb2cb
abbrev G36 := T0 &&& M36
abbrev S36 := q48 M36 R0 [0,1,6,7,9,2]
def M37 := 0x965965
abbrev G37 := T0 &&& M37
abbrev S37 := q48 M37 R0 [0,1,2,6,8,11,3]
def M38 := 0x279e7
abbrev G38 := T0 &&& M38
abbrev S38 := q48 M38 R0 [0,1,6,7,8,11,2]
def M39 := 0xeba000eba
abbrev G39 := T0 &&& M39
abbrev S39 := q48 M39 R0 [0,1,4,7,9,10,11,5]
def M40 := 0xaeb000aeb
abbrev G40 := T0 &&& M40
abbrev S40 := q48 M40 R0 [0,1,4,6,7,9,11,5]
def M41 := 0xfbe03e
abbrev G41 := T0 &&& M41
abbrev S41 := q48 M41 R0 [0,2,7,8,9,10,11,3]
def M42 := 0x186006
abbrev G42 := T0 &&& M42
abbrev S42 := q48 M42 R0 [0,2,7,8,3]
def M43 := 0xc30030
abbrev G43 := T0 &&& M43
abbrev S43 := q48 M43 R0 [0,2,10,11,3]
def M44 := 0x3cf00f
abbrev G44 := T0 &&& M44
abbrev S44 := q48 M44 R0 [0,2,6,7,8,9,3]
def M45 := 0xeba03a
abbrev G45 := T0 &&& M45
abbrev S45 := q48 M45 R0 [0,2,7,9,10,11,3]
def M46 := 0xbae02e
abbrev G46 := T0 &&& M46
abbrev S46 := q48 M46 R0 [0,2,7,8,9,11,3]
def M47 := 0x79e01e
abbrev G47 := T0 &&& M47
abbrev S47 := q48 M47 R0 [0,2,7,8,9,10,3]
def M48 := 0x38e00e
abbrev G48 := T0 &&& M48
abbrev S48 := q48 M48 R0 [0,2,7,8,9,3]
def M49 := 0xf3c03c
abbrev G49 := T0 &&& M49
abbrev S49 := q48 M49 R0 [0,2,8,9,10,11,3]
def M50 := 0x3e03e03e
abbrev G50 := T0 &&& M50
abbrev S50 := q48 M50 R0 [0,2,7,8,9,10,11,4]
def M51 := 0xbc0bc002f
abbrev G51 := T0 &&& M51
abbrev S51 := q48 M51 R0 [0,3,6,7,8,9,11,5]
def M52 := 0x4d34c0
abbrev G52 := T0 &&& M52
abbrev S52 := q48 M52 R0 [1,2,6,7,10,3]
def M53 := 0x5d75d7
abbrev G53 := T0 &&& M53
abbrev S53 := q48 M53 R0 [0,1,2,6,7,8,10,3]
def M54 := 0x4d34d3
abbrev G54 := T0 &&& M54
abbrev S54 := q48 M54 R0 [0,1,2,6,7,10,3]
def M55 := 0x4c04c0
abbrev G55 := T0 &&& M55
abbrev S55 := q48 M55 R0 [1,6,7,10,3]
def M56 := 0x1c7000
abbrev G56 := T0 &&& M56
abbrev S56 := q48 M56 R0 [2,6,7,8,3]
def M57 := 0xe40e40e79
abbrev G57 := T0 &&& M57
abbrev S57 := q48 M57 R0 [0,1,3,6,9,10,11,5]
def M58 := 0xd75d75
abbrev G58 := T0 &&& M58
abbrev S58 := q48 M58 R0 [0,1,2,6,8,10,11,3]
def M59 := 0xaebac002b
abbrev G59 := T0 &&& M59
abbrev S59 := q48 M59 R0 [0,3,4,6,7,9,11,5]
def M60 := 0x3cf3cf
abbrev G60 := T0 &&& M60
abbrev S60 := q48 M60 R0 [0,1,2,6,7,8,9,3]
def M61 := 0x38e380
abbrev G61 := T0 &&& M61
abbrev S61 := q48 M61 R0 [1,2,7,8,9,3]
def M62 := 0x2c02cb
abbrev G62 := T0 &&& M62
abbrev S62 := q48 M62 R0 [0,1,6,7,9,3]
def M63 := 0x2cb2c0
abbrev G63 := T0 &&& M63
abbrev S63 := q48 M63 R0 [1,2,6,7,9,3]
def M64 := 0x28028a
abbrev G64 := T0 &&& M64
abbrev S64 := q48 M64 R0 [0,1,7,9,3]
def M65 := 0xc30c0
abbrev G65 := T0 &&& M65
abbrev S65 := q48 M65 R0 [1,2,6,7,3]
def M66 := 0x78078079e
abbrev G66 := T0 &&& M66
abbrev S66 := q48 M66 R0 [0,1,3,7,8,9,10,5]
def M67 := 0xf3cf3c0
abbrev G67 := T0 &&& M67
abbrev S67 := q48 M67 R0 [1,2,3,6,7,8,9,4]
def M68 := 0x39e40e79
abbrev G68 := T0 &&& M68
abbrev S68 := q48 M68 R0 [0,1,3,6,9,10,11,4]
def CA1 : Array CB := #[]
abbrev CL1 : List CB := CA1.toList
def CH1 : CH := some ⟨[2,7,3,13,15,2,2,2,2,2,2,2,1,8,9,14,1,1,1,1,1,1,1,1],rfl⟩
def SM1 := (0x100f040341c070400c12020703c120f07034020d0481c02070480c0203070080202,15)
def W1 := q47 S0 [787457,1032,1050113,265729,527880,1317377]
def LK1 := q7x 0x58b1628c982ac601 0x701c6010501076346028501c494033342328101c003f 7 3 12 3 1 3
def FO1 := qqk 4 16 0x6342028201c294013341328101c103f0
def TG1 := qgx M0 15 (qj7 S0 0x31e04b0c0806c3c08180c0f 0x9410528f50401576940055 15) 6 FO1
def ST1 := q1fo M0 S0 6 0 FO1
def SR1 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def NF1 := q3f M0 G0 CH1 CA1 SR1 1 1 8 ST1 #[] LK1 SM1 TG1
def RF1 (t : Nat) : Bool := let s := qsk S0 6 0 t; !q5g W1 s.2.2.1 || q1iw M0 G0 CH1 (q4c G0 CL1) s || q1td 8 ST1 #[] LK1 0 t s
set_option maxHeartbeats 0 in theorem RS1_0 : qs6 0 64 RF1 = true := by decide +kernel
theorem RA1 : qs6 0 64 RF1 = true := RS1_0
theorem RC1 : qdy M0 G0 CH1 (q4c G0 CL1) W1 (q1td 8 ST1 #[] LK1 0) S0 6 0 = true := RA1
set_option maxHeartbeats 0 in theorem NS1_0 : qs6 0 8 NF1 = true := by decide +kernel
theorem NA1 : qs6 0 8 NF1 = true := NS1_0
set_option maxHeartbeats 0 in theorem NC1 : qs6 0 8 (qfz M0 G0 CH1 (q4c G0 CL1) 8 ST1 #[] LK1 SM1 TG1) = true := q95 (q9 M0 G0 CH1 CA1 SR1 1 1 8 ST1 #[] LK1 SM1 TG1 (by decide +kernel)) NA1
theorem KN1 : q1tq CL1 := (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxHeartbeats 0 in theorem P0 : q1u6 0 M0 S0 G0 7 := q1tj (qmp (m:=M0) (g:=G0) (w:=36)) KN1 RC1 NC1
def F2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d54913cc2ca59350920710108614340d380 6 i.val)
theorem P1 : q1u6 0 M1 S1 G1 7 := q1uj F2 P0
def F3 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d240f2c81cc28944e346103142040 6 i.val)
theorem P2 : q1u6 0 M2 S2 G2 7 := q1uj F3 P0
def F4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da65855448f38c2483514061444d75830811cb280 6 i.val)
theorem P3 : q1u6 0 M3 S3 G3 7 := q1uj F4 P0
def F5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da65855349140f38d08414c24720a2c60c15165c0 6 i.val)
theorem P4 : q1u6 0 M4 S4 G4 7 := q1uj F5 P0
def C0 : CB := (0,M1,S1,7,G1)
def C1 : CB := (0,M2,S2,7,G2)
def C2 : CB := (0,M3,S3,7,G3)
def C3 : CB := (0,M4,S4,7,G4)
def CA6 : Array CB := #[C0,C1,C2,C3]
abbrev CL6 : List CB := CA6.toList
def CH6 : CH := some ⟨[2,5,7,13,16,20,11,22,2,2,2,2,1,8,14,4,10,17,19,23,1,1,1,1],rfl⟩
def SM6 := (0x885810160085822140505002140b8401010008402e0d04034080d0982c1c0b0202c2e070701c0807098141c050501426020880814020b85826160505808160b850261407050221007040141002040260d088341c0d0b82c220b0502c100b0981c14070081c2e05088140805008141c02040080802,52)
def W6 := q47 S5 [1049601,1032,1575425,265729,790024,530945,1318926,1845256]
def LK6 := q7x 0x84210842108421084210842108421078db360d5348cf330c9306001 0x2634040668701014314243343c65088cd0d01a1601c50c98600d0a00e26f4c48c9888d0107a61e64c2403873d30d1a0183282c68050ca09014112581d2b031930531a083400c668101001014000ff 10 4 13 5 1 4
def FO6 := qqk 5 18 0xc9867a614c9851a015e98432611e9831a00c65031a00865020140a4b014ac04c98131a04680119a040801014041fe0
def TG6 := qgx M5 52 (qj7 S5 0xfc0000fe00000000e380003c78e38000f1e00001c00070e000070071c0001c38003f00001fc000000fc00003f8000003f000007f 0x24924cc12240924102890b060081249306091141249002844062488244410288900492038d0244920092040d022492401020099 52) 9 FO6
def ST6 := q1fo M5 S5 9 0 FO6
def SR6 : Array Nat := #[0x880000000a000000c0000e0000002200640000002600023000,0x80000000000000600007000000080c8000,0x11000000000400000300003800000003000,0x11000000000500000008000000018004600,0x1100000000050000000c000100000000100,0x100000000140000000100000004c0004600,0x1000000022002000004c0004600,0x10001c000002200640000010000,0x3000011003200000098000600,0x1000000000000000200000,0x0,0x40200,0x2000000000400000000000,0x0,0x18000003000,0x0,0x6000c0,0x4000000000020,0x800100000000,0x0,0x10000002000]
def NF6 := q3f M5 G5 CH6 CA6 SR6 3 7 21 ST6 #[] LK6 SM6 TG6
def RF6 (t : Nat) : Bool := let s := qsk S5 9 0 t; !q5g W6 s.2.2.1 || q1iw M5 G5 CH6 (q2x CL6) s || q1td 21 ST6 #[] LK6 0 t s
set_option maxHeartbeats 0 in theorem RS6_0 : qs6 0 256 RF6 = true := by decide +kernel
theorem RA6 : qs6 0 256 RF6 = true := RS6_0
set_option maxHeartbeats 0 in theorem RC6 : qdy M5 G5 CH6 (q4c G5 CL6) W6 (q1td 21 ST6 #[] LK6 0) S5 9 0 = true := ql (fun _ => qb (by decide +kernel)) RA6
set_option maxHeartbeats 0 in theorem NS6_0 : qs6 0 16 NF6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS6_16 : qs6 16 5 NF6 = true := by decide +kernel
theorem NA6 : qs6 0 21 NF6 = true := (@q4n 0 16 5 NF6 NS6_0 NS6_16)
set_option maxHeartbeats 0 in theorem NC6 : qs6 0 21 (qfz M5 G5 CH6 (q4c G5 CL6) 21 ST6 #[] LK6 SM6 TG6) = true := q95 (q9 M5 G5 CH6 CA6 SR6 3 7 21 ST6 #[] LK6 SM6 TG6 (by decide +kernel)) NA6
theorem KN6 : q1tq CL6 := (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P4) P3) P2) P1)
set_option maxHeartbeats 0 in theorem P5 : q1u6 0 M5 S5 G5 10 := q1tj (qmp (m:=M5) (g:=G5) (w:=36)) KN6 RC6 NC6
def W7 := q47 S6 [2098688,1319955,1061896,2898944]
theorem P6 : q1u6 0 M6 S6 G6 14 := q1qm W7 P5
def W8 := q47 S7 [1056782]
theorem P7 : q1u6 0 M7 S7 G7 8 := q1qm W8 P2
def W9 := q47 S8 [525313,1032,787969,1052161,265736]
theorem P8 : q1u6 0 M8 S8 G8 4 := q1qk W9
def CA10 : Array CB := #[]
abbrev CL10 : List CB := CA10.toList
def CH10 : CH := some ⟨[7,2,3,7,7,7,7,7,7,7,7,7,1,8,9,1,1,1,1,1,1,1,1,1],rfl⟩
def SM10 := (0x400c12070081c0203,4)
def W10 := q47 S8 []
def LK10 := q7x 0x882 0x1903 4 2 5 1 1 2
def FO10 := qqk 2 7 0x240c
def TG10 := qgx M8 4 (qj7 S8 0x69069 0xc4833 4) 3 FO10
def ST10 := q1fo M8 S8 3 1 FO10
def SR10 : Array Nat := #[0x0,0x0]
def NF10 := q3f M8 G8 CH10 CA10 SR10 1 1 2 ST10 #[] LK10 SM10 TG10
def RF10 (t : Nat) : Bool := let s := qsk S8 3 1 t; !q5g W10 s.2.2.1 || q1iw M8 G8 CH10 (q4c G8 CL10) s || q1td 2 ST10 #[] LK10 0 t s
set_option maxHeartbeats 0 in theorem RS10_0 : qs6 0 32 RF10 = true := by decide +kernel
theorem RA10 : qs6 0 32 RF10 = true := RS10_0
theorem RC10 : qdy M8 G8 CH10 (q4c G8 CL10) W10 (q1td 2 ST10 #[] LK10 0) S8 3 1 = true := RA10
set_option maxHeartbeats 0 in theorem NS10_0 : qs6 0 2 NF10 = true := by decide +kernel
theorem NA10 : qs6 0 2 NF10 = true := NS10_0
set_option maxHeartbeats 0 in theorem NC10 : qs6 0 2 (qfz M8 G8 CH10 (q4c G8 CL10) 2 ST10 #[] LK10 SM10 TG10) = true := q95 (q9 M8 G8 CH10 CA10 SR10 1 1 2 ST10 #[] LK10 SM10 TG10 (by decide +kernel)) NA10
theorem KN10 : q1tq CL10 := (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxHeartbeats 0 in theorem P9 : q1u6 1 M8 S8 G8 4 := q1tx (qmp (m:=M8) (g:=G8) (w:=36)) P8 KN10 RC10 NC10
def F11 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d23ce30b2892071011460c240d440 6 i.val)
theorem P10 : q1u6 1 M9 S9 G9 4 := q1uj F11 P9
def F12 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d23cd30b28920744e4060c1142100 6 i.val)
theorem P11 : q1u6 1 M10 S10 G10 4 := q1uj F12 P9
def C4 : CB := (1,M8,S8,4,G8)
def CA13 : Array CB := #[C4]
abbrev CL13 : List CB := CA13.toList
def CH13 : CH := some ⟨[2,7,3,13,15,2,2,2,2,2,2,2,1,9,14,8,1,1,1,1,1,1,1,1],rfl⟩
def SM13 := (0x403c020f04834100d0701c1c030400c12020703c120f07034020d0481c10070081c12030080c1c02040080202,20)
def W13 := q47 S0 []
def LK13 := q7x 0xd0d0d0d0c1c0c0c0c0b1b0a19109 0x66285b2850284b28403a383930362835202e182d101b0817000f 8 4 11 4 1 4
def FO13 := qqk 4 15 0x628965080a0994083a007200d801a802e005a006c00b800f0
def TG13 := qgx M0 20 (qj7 S0 0xf0f00c6c1801007383e0080e00701f 0xca04214909ea4640129b34d240129 20) 5 FO13
def ST13 := q1fo M0 S0 5 1 FO13
def SR13 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x40,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def NF13 := q3f M0 G0 CH13 CA13 SR13 1 1 13 ST13 #[] LK13 SM13 TG13
def RF13 (t : Nat) : Bool := let s := qsk S0 5 1 t; !q5g W13 s.2.2.1 || q1iw M0 G0 CH13 (q2x CL13) s || q1td 13 ST13 #[] LK13 0 t s
set_option maxHeartbeats 0 in theorem RS13_0 : qs6 0 64 RF13 = true := by decide +kernel
theorem RA13 : qs6 0 64 RF13 = true := RS13_0
set_option maxHeartbeats 0 in theorem RC13 : qdy M0 G0 CH13 (q4c G0 CL13) W13 (q1td 13 ST13 #[] LK13 0) S0 5 1 = true := ql (fun _ => qb (by decide +kernel)) RA13
set_option maxHeartbeats 0 in theorem NS13_0 : qs6 0 13 NF13 = true := by decide +kernel
theorem NA13 : qs6 0 13 NF13 = true := NS13_0
set_option maxHeartbeats 0 in theorem NC13 : qs6 0 13 (qfz M0 G0 CH13 (q4c G0 CL13) 13 ST13 #[] LK13 SM13 TG13) = true := q95 (q9 M0 G0 CH13 CA13 SR13 1 1 13 ST13 #[] LK13 SM13 TG13 (by decide +kernel)) NA13
theorem KN13 : q1tq CL13 := (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P9)
set_option maxHeartbeats 0 in theorem P12 : q1u6 1 M0 S0 G0 6 := q1tx (qmp (m:=M0) (g:=G0) (w:=36)) P0 KN13 RC13 NC13
def F14 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d23ce1ca2cc2480441460c2350440 6 i.val)
theorem P13 : q1u6 1 M11 S11 G11 6 := q1uj F14 P12
def F15 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d240f2c81cc28944e346103142040 6 i.val)
theorem P14 : q1u6 1 M2 S2 G2 6 := q1uj F15 P12
def CA16 : Array CB := #[]
abbrev CL16 : List CB := CA16.toList
def CH16 : CH := some ⟨[2,7,16,13,2,2,2,2,2,2,2,2,1,14,8,4,10,1,1,1,1,1,1,1],rfl⟩
def SM16 := (0x0,0)
def W16 := q47 S12 [787457,1032,265729,527880,1317377,1056782]
def LK16 := q7x 0x0 0x0 2 1 1 1 1 1
def FO16 : Nat → Nat × Nat := fun _ => (0,0)
def TG16 := qgx M12 0 (qj7 S12 0x0 0x0 0) 5 FO16
def ST16 := q1fo M12 S12 5 0 FO16
def RF16 (t : Nat) : Bool := let s := qsk S12 5 0 t; !q5g W16 s.2.2.1 || q1iw M12 G12 CH16 (q4c G12 CL16) s || q1td 0 ST16 #[] LK16 0 t s
set_option maxHeartbeats 0 in theorem RS16_0 : qs6 0 64 RF16 = true := by decide +kernel
theorem RA16 : qs6 0 64 RF16 = true := RS16_0
theorem RC16 : qdy M12 G12 CH16 (q4c G12 CL16) W16 (q1td 0 ST16 #[] LK16 0) S12 5 0 = true := RA16
theorem NC16 : qs6 0 0 (qfz M12 G12 CH16 (q4c G12 CL16) 0 ST16 #[] LK16 SM16 TG16) = true := rfl
theorem KN16 : q1tq CL16 := (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxHeartbeats 0 in theorem P15 : q1u6 0 M12 S12 G12 6 := q1tj (qmp (m:=M12) (g:=G12) (w:=36)) KN16 RC16 NC16
def F17 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d24503cc2ca246388085103347040 6 i.val)
theorem P16 : q1u6 1 M13 S13 G13 4 := q1uj F17 P9
def C5 : CB := (1,M13,S13,4,G13)
def CA18 : Array CB := #[C5]
abbrev CL18 : List CB := CA18.toList
def CH18 : CH := some ⟨[2,7,16,13,2,2,2,2,2,2,2,2,1,14,4,8,10,1,1,1,1,1,1,1],rfl⟩
def SM18 := (0x4040021005034100d020341c070201c1402070401410020401c0d0083414070401c0207070081002020080202,20)
def W18 := q47 S12 []
def LK18 := q7x 0xd0d0d0d0d0c1b1b0b0a1a0a09109 0x301c5838aca1394203a387260d8a1a902e185a206c20b800f 8 4 10 4 1 4
def FO18 := qqk 4 14 0x1c8071f284ca043a00e403600d402e00b401b005c00f0
def TG18 := qgx M12 20 (qj7 S12 0xf8f80c0e000100f3e1f0060700100f 0x49082b6429492c40091b14644a293 20) 5 FO18
def ST18 := q1fo M12 S12 5 1 FO18
def SR18 : Array Nat := #[0x0,0x0,0x10,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def NF18 := q3f M12 G12 CH18 CA18 SR18 1 1 13 ST18 #[] LK18 SM18 TG18
def RF18 (t : Nat) : Bool := let s := qsk S12 5 1 t; !q5g W18 s.2.2.1 || q1iw M12 G12 CH18 (q2x CL18) s || q1td 13 ST18 #[] LK18 0 t s
set_option maxHeartbeats 0 in theorem RS18_0 : qs6 0 64 RF18 = true := by decide +kernel
theorem RA18 : qs6 0 64 RF18 = true := RS18_0
set_option maxHeartbeats 0 in theorem RC18 : qdy M12 G12 CH18 (q4c G12 CL18) W18 (q1td 13 ST18 #[] LK18 0) S12 5 1 = true := ql (fun _ => qb (by decide +kernel)) RA18
set_option maxHeartbeats 0 in theorem NS18_0 : qs6 0 13 NF18 = true := by decide +kernel
theorem NA18 : qs6 0 13 NF18 = true := NS18_0
set_option maxHeartbeats 0 in theorem NC18 : qs6 0 13 (qfz M12 G12 CH18 (q4c G12 CL18) 13 ST18 #[] LK18 SM18 TG18) = true := q95 (q9 M12 G12 CH18 CA18 SR18 1 1 13 ST18 #[] LK18 SM18 TG18 (by decide +kernel)) NA18
theorem KN18 : q1tq CL18 := (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P16)
set_option maxHeartbeats 0 in theorem P17 : q1u6 1 M12 S12 G12 6 := q1tx (qmp (m:=M12) (g:=G12) (w:=36)) P15 KN18 RC18 NC18
def F19 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d23c234414c2481ca2c60ce050440 6 i.val)
theorem P18 : q1u6 1 M14 S14 G14 6 := q1uj F19 P17
def C6 : CB := (1,M9,S9,4,G9)
def C7 : CB := (1,M10,S10,4,G10)
def C8 : CB := (1,M11,S11,6,G11)
def C9 : CB := (1,M2,S2,6,G2)
def C10 : CB := (1,M12,S12,6,G12)
def C11 : CB := (1,M14,S14,6,G14)
def CA20 : Array CB := #[C6,C7,C8,C9,C10,C11]
abbrev CL20 : List CB := CA20.toList
def CH20 : CH := some ⟨[2,16,5,7,11,13,2,2,2,2,2,2,1,17,4,8,10,14,1,1,1,1,1,1],rfl⟩
def SM20 := (0x4040021005034100d020341c0b0202c020b0881c1c070201c1c05050141005088081402088401c10050400810088341c0d00834220b0502c100b0501c10070081c2205020140205070081002020080202,36)
def W20 := q47 S7 []
def LK20 := q7x 0xe40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e21e01de1dc1da1d81d80d61d60d60d60d41d40d40d21d01d00ce1ce0cc1cc0cc0cc0cc0cc0cc0ca1c81c61c41c21c01c00c00c00c00c00c00be1bc1ba1b81b80b80b80b80b61b41b21b01ae1ac1ac0aa1a81a80a61a41a40a40a40a029849238858427e37836e56836045655034c2482442402384323285014 0x6001c6102861034603345f3285f6345e01c5e32a5d3285d9345c01c5c62a5b0105b01c5a0285a0285901c590345801c58010570285732856010560285501054010550285403453011533285201d5231c51034500284f6404e3404d0344c0284b9404a3344902848636470364603545029440284301d4201c41c40403283f0343e9363d01d3c01c3b9363a03639035380293702836640353283401c3333632036310353001d2f3362e3342d0362c0352b0112a9402931c2802827636260362563624634233282231c21029200111f3291e0351d0121c0111b3291a3281901d1831d1731c1602915012140111307f1207e1107d1007b0f07a0e0790d0770c0760b0750a06f0906e0806d0705f0605e0505d0403f0303b020370102f0001f 12 5 12 7 1 5
def FO20 := qqk 7 19 0xd2719a4d63496655164d20b153d01c6a050cc0d18808293284e050840a0f01a1d328346385c0d098141364024680480d090141294022668440a08b1b100362006a400a480141001d1e0383f10071940e0341d26c34074680e0d9361806c300d460148c02818c802cca0580e0b3361406c280d4500e8a33612668240d8481a890111328020c704014086360e06c1d8d8331a063280a638140a42008843290606a0c0481808833290465008074118e8131c020520404808088107f000fc001f4003d8007a000f2001dc003b00075000de001b800368005f000bc00174001f8003b0006e000bc000f80
def TG20 := qgx M7 36 (qj7 S7 0xf800fe000071c01c70c000f000000030000f38e00e38007e001f80001f0007f 0x4d2cd0480082890402a2930a2294544450c410002091b00d20f044b20120b3 36) 7 FO20
def ST20 := q1fo M7 S7 7 1 FO20
def SR20 : Array Nat := #[0x46260f0018430000000000,0x5028000018000040000000,0x160b84c02000c00000000,0x140a00600008600000000,0x0,0x18000000800000100000,0x20000c06000800400,0x3000000000000,0xc0ac0c00b83c00140000,0x158005c1e000a00001,0x6000000000,0xb0602e130005000800,0x30180000420000,0x140000000000000,0x3003000000020000,0xb001588c0028004040,0x100000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x118018400000,0x400,0x0,0x5000200000,0x200,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x20000800,0x0,0x0,0x0,0x0,0x0,0x0,0x40000,0x8000,0x0,0x302b040a00,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x80020180026,0x0,0x0,0x10000000,0x400,0x400180,0x80,0x0,0x0,0x0,0x0,0xc00c0,0x0,0x20200023,0x40,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def NF20 := q3f M7 G7 CH20 CA20 SR20 3 7 98 ST20 #[] LK20 SM20 TG20
def RF20 (t : Nat) : Bool := let s := qsk S7 7 1 t; !q5g W20 s.2.2.1 || q1iw M7 G7 CH20 (q2x CL20) s || q1td 98 ST20 #[] LK20 0 t s
set_option maxHeartbeats 0 in theorem RS20_0 : qs6 0 128 RF20 = true := by decide +kernel
theorem RA20 : qs6 0 128 RF20 = true := RS20_0
set_option maxHeartbeats 0 in theorem RC20 : qdy M7 G7 CH20 (q4c G7 CL20) W20 (q1td 98 ST20 #[] LK20 0) S7 7 1 = true := ql (fun _ => qb (by decide +kernel)) RA20
set_option maxHeartbeats 0 in theorem NS20_0 : qs6 0 16 NF20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS20_16 : qs6 16 16 NF20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS20_32 : qs6 32 16 NF20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS20_48 : qs6 48 16 NF20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS20_64 : qs6 64 16 NF20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS20_80 : qs6 80 16 NF20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS20_96 : qs6 96 2 NF20 = true := by decide +kernel
theorem NA20 : qs6 0 98 NF20 = true := (@q4n 0 48 50 NF20 (@q4n 0 16 32 NF20 NS20_0 (@q4n 16 16 16 NF20 NS20_16 NS20_32)) (@q4n 48 32 18 NF20 (@q4n 48 16 16 NF20 NS20_48 NS20_64) (@q4n 80 16 2 NF20 NS20_80 NS20_96)))
set_option maxHeartbeats 0 in theorem NC20 : qs6 0 98 (qfz M7 G7 CH20 (q4c G7 CL20) 98 ST20 #[] LK20 SM20 TG20) = true := q95 (q9 M7 G7 CH20 CA20 SR20 3 7 98 ST20 #[] LK20 SM20 TG20 (by decide +kernel)) NA20
theorem KN20 : q1tq CL20 := (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P18) P17) P14) P13) P11) P10)
set_option maxHeartbeats 0 in theorem P19 : q1u6 1 M7 S7 G7 8 := q1tx (qmp (m:=M7) (g:=G7) (w:=36)) P7 KN20 RC20 NC20
def F21 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585954903cc21428e0892d71911441d30cd040 6 i.val)
theorem P20 : q1u6 1 M15 S15 G15 8 := q1uj F21 P19
def F22 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d54913cc4c72c134958a1844055080c2380 6 i.val)
theorem P21 : q1u6 1 M16 S16 G16 8 := q1uj F22 P19
def F23 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585524503ce5d635350c1442410862ca0c7200 6 i.val)
theorem P22 : q1u6 1 M17 S17 G17 8 := q1uj F23 P19
def F24 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da65855448f38c2962444081d31813432d7085440 6 i.val)
theorem P23 : q1u6 1 M18 S18 G18 8 := q1uj F24 P19
def F25 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585523cc24628b1481c44110ce3425970544c0 6 i.val)
theorem P24 : q1u6 1 M19 S19 G19 8 := q1uj F25 P19
def F26 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585523cc2ca1052410885971d35064110cd380 6 i.val)
theorem P25 : q1u6 1 M20 S20 G20 8 := q1uj F26 P19
def F27 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da65855348f34c11024a58708e18850315104b5c0 6 i.val)
theorem P26 : q1u6 1 M21 S21 G21 8 := q1uj F27 P19
def C12 : CB := (1,M7,S7,8,G7)
def C13 : CB := (1,M15,S15,8,G15)
def C14 : CB := (1,M16,S16,8,G16)
def C15 : CB := (1,M17,S17,8,G17)
def C16 : CB := (1,M18,S18,8,G18)
def C17 : CB := (1,M19,S19,8,G19)
def C18 : CB := (1,M20,S20,8,G20)
def C19 : CB := (1,M21,S21,8,G21)
def CA28 : Array CB := #[C12,C13,C14,C15,C16,C17,C18,C19]
abbrev CL28 : List CB := CA28.toList
def CH28 : CH := some ⟨[2,5,7,11,13,16,20,22,2,2,2,2,1,4,8,10,14,17,19,23,1,1,1,1],rfl⟩
def SM28 := (0x88581c160405802160885014140205002140b84026100404002100b834140d04034080d0982c1c0b0202c020b0b81c22070701c0807098141c050501410050b80826020880814020b85826160505808160b8502614070501014088401c1005040081009834220d07034020d0b82c220b0502c100b0981c14070401c02070b8142205020140205070081002020080202,64)
def W28 := q47 S5 []
def LK28 := q7x 0xb482d20b482d20b406ce1b306ca1b206c61b106c21b006be1af06ba1ae06b61ad06b21ac82b20ac82b20ac82b20ac82b20ac82b20ac82b20ac82b20ac82b20ac82b20ac82b20ac82b20ac82b20ac82b20ac82b20ac82b20ac82b20ab8aaa2a98aa60a88aa20a78a9e0a7829a2a58a960a582922a4828e2a28a8a0a18a822a0827e29e8a7a09d8a7609c8a6e29b826a2998a660988a5e297825a29682562948a52094064e1928a481918642290063e18f063828d863228c062e18a8a281890a22188061e1868a181850a12184060e1828a081810a0218005fc27e85f817d85f227c05ec27a85e817985e227805de17705d827585d227215be56d15aa5681596563158255e156e559155a554154654f153254b892a2498922247891a2458912243890a241890223f88fa23d88f223c80f203c80ee23a88e623888e203880e203788da23588d223480d203480ce23288c623088c203080c202f88ba22d88b222c80b202c80b2024c08a420907a41c907011b846c1191062118045e115905411484501121046111044210e903810d843410c84019 0x1c2010710071c8028718071c8010720071c8034718041c6028718cd1c4028710041c49347080a1c201c7098d1ba31c6c80a1bc31c6e00d1c0334698071be3346b00a1c0328690071c0940688041be31c6a80a1bec406a0071bc3286d80d1bc3406d00d1ba3346c00a1ba6406b80a1b83286d8071b83406d0071b63406d00a1b23346c0071b26406b8041b06406b80d1ac31c6a80d1acc406a00a1aac406a0041a63286900d1a69406880d1a4940688071a00286700a1a0636678ca99e340668d019c936668c79940286580d198010660ca99601d648041943296480799031c630c718e629640cd98ec406318d98a32962a50184028620cd1886356180a98601c610cd98202a60b1017c028600ca1809355f80797e0345f0cd97a02a5e99017831c5d8c79780365da501720105d00a1743355c80797031c5b8c79700365b8d016a0285b00716c6355a80496401c598071683345a18d56632a588d0164636588ca558628530d01443344b8101240345718d1543404f8ca1380404680a1606405598a1523404f0ca12c0345798d15a628528cd1423284d81016094c520cd13a31c4a80d11801c57993150340500ca1340404880a15cc4c5699314e3404a00d11601c563d315694c518cd1320404800a154c4c54a53150334538ca11401c533d314a64c520d014631c4780a144f4c509931403344c01011201c4fb1313c94c4e8d01260344700a138c4c4d9931343344c8c71300284bbd312c94c4a8d012832849807124f4c488cd12031c4780d11c01c46b13118340458ca1140404480a1109424300d10ec424180a10c640428cd90862a418d01046353e80a1023293f80d1006363f8040fc32a3e8070f86423d0ca0f69423c0c70f4c403c98a4f09403b8cd4ec6423900d0ea9413a0cd0e83283980d8e4c403880a8e06423600d0dec41370ca0dc3343680a8d89403580d8d2628350108d2940340c78ce32a328070cc6413280a0c6628320108c6640310ca8c231e2f80a0c09412f8070bc9422c8070ba6362d80a0b89412d8cd0b46352c8d00b12582bbd60acc582aa560a864c299900a46342898a0a034c278d009c334268ca09804c258100940342480a09094c2399308c0402280d088328218c70840402080d080f4c1fb1307c3281e8c7078f4c1d98d0743401c80d0700341b80a06cc401ab13068640198cd0640401880a06003417a5005cc4c1698a0583341580a054940148c705032813a5304c634128ca04803411990044328108c704064c0f99003c0340e80a0386340d9900340280c80d0300ff0b83f82c0fd0a83ec280f70983d8240f50883cc200ef0783b81c0ed0683ac180df058378140dd04836c100bf0382f80c0bd0282ec0807f0181dc0406f00817c0003f 14 5 13 8 1 5
def FO28 := qqk 8 21 0x34db19a6c24d354c69a4940a8620520d0284c813c3409b1a04c80a264c812c6409401a4a31024588120010904a04625022c03916636871a04324da1063d0832a8000ec00ca5f803cfc3367b6203d18d9e5280f06357500e3a0cd9cd880e49356f01a370cd9b4c80d80366a4a0348cd59803ccc036641a03198d580024c06355c1952e18d968652b494c553262a31314cc98a6f4c524a629313145298a23345119428bd3140c98a03405018e283d313cc989e3344f626272531386809cc4c4d326268cd1346389a0284d7a626253130680983284c00e263d312c6689631c4b01a2580712d898943404a1942501012805094942496212419011c66c8e62a461a02318d5146528863643008218ca90803884642414a1203100fcc527e9403e19a9f1908f5282783283b01b1db100e805474642366209a8cd0d0054689403301b198108bd2805c31e2e195169904b00505804228320138ca89c63c4c9412500e12a50884c6c409411f19a0f98d4786803d258197ac0cb160652b03264c193200c98d064c503234c191a00c8cd0646503204c190200c80d0640503294c183260c010060068303281718e0b81005c0682ef4c166260b0ca0586382cf4c1531a0a8d00540682a0341401409b10049898226401119a08810044050200340f4a007313034c501a3340d01406a50030638163280a4a60498d0246501203409320040ca01c6380c64c053200280d0140500a634043200180a008068020ff0007f0003f4001f6000f70007b0003d4001e6000ef000770003b4001d6000df0006f000374001b6000bf0005f0002f4001760007f0003b8001bc000be0003f00
def TG28 := qgx M5 64 (qj7 S5 0xff000000ff0000000000f0f00000f0f0f0f00000f0f000000f00000f0f00000f000f0f00000f0f0000ff000000ff00000000ff000000ff00000000ff000000ff 0xc8888ccc08888088880c0a8884c0c00605212130302422602242500342120c1150908444090911c800464202c6404824260031212036041311310010110133 64) 9 FO28
def ST28 := q1fo M5 S5 9 1 FO28
def SR28 : Array Nat := #[0x2252285582224444422557774472255605686446676,0x3303005003334440433575774073350568606400600,0x2003002083340320244332727740030322686400670,0x2323352253332240244373225544733262555446676,0x3203502503802805803400302400204040404070307020705070704706030602056005086006046076,0x1211122511122855811722555787071162256566676,0x1111200111220500100224540440411022250566400,0x1110122011801200500100224444410022255707440,0x2010501025018001028058014020205400408040170202050508700704701602020560050806046076,0x1311013001133050010033557057071063355666600,0x1111133511338558114334544840411633355666446,0x1111501335181338558114334444411733357577447,0x3010150010350801038058014030305040840040170303057005080704701603030505086006046076,0x1311120123211338228117332727871163632266676,0x1111123211338228114343224841163360322266446,0x1110120018130820010434322441003032270277400,0x3010120010320801038028014034003020208040170303027002080704701603600302020806046076,0x1130110120011300205100303225551003326255606,0x1111120011305200110332024541003032260255400,0x1111123215133522511433242441173370322255447,0x1300102010320501035025014030302400205040170370030202050504701603030260020505046076,0x1300101200103201010350250101038028058017070307020570050870070160603060206050606076,0x1010101032010103502501010380280580140403040205400408400401603600302600206050606046,0x1010101032015001035025018001038028058014040304020404040401703700302700207050707047,0x1300010120001000150001000001800010000000003400032400025400048400040003700032700025700058700070000036000326000256000586000600000,0x22228886222444442275777447,0x33033505333444043357577407,0x20284208732727760322686670,0x33333554373725533662555676,0x320350250030002050503400024020400400700702070070047,0x320003002038028080603403024000400400703070070070047,0x303035004038000405807007007007070600600560008606076,0x202000402500402805807007007050700600600560508600076,0x12111225111225551162256566,0x11112211122080411022260566,0x21501220442244470722255440,0x201000102001801028080014020040408001702000508700047,0x200500250101020050014020205404000401602005600006046,0x200010200180002808001702020005087070160200605080076,0x200500250040200540007070200500470006020205605046076,0x13110133113308071063365666,0x11111335113355411633355666,0x31881338443344477533377447,0x301015010350001030050014030050040401703005700007047,0x300101030080038080014030300040840401603000508600046,0x300150003500103005001703030570500070160300500606076,0x300800380040300840007050300800470005030308606046076,0x33181338772337876236366676,0x11111222118622811444322484,0x11101303181308871043434244,0x10120002008008002801404030200800170003027020807047,0x300101030080038080014034000020800160360300020806046,0x1012010200801080028017003027000800160603020080076,0x300800380002034030804070203008004700203600080046076,0x20151205703225556326255606,0x11111303113055511033402454,0x11111222151552251144324244,0x130000103005003505001403004020500170370300020505047,0x101020020050050025014003024000500160003026020505046,0x130100010300501035050017037000020500160300602050076,0x200500250003024020504070302005004700302600050046076,0x130101200032010035025010000300205050160603060060060,0x130001201032010003000201003802808070160600602060060,0x301000103500103805807007005705087000600600605060076,0x201001025000102805807007005700087070600600600606076,0x100100303010035005010103800060580140400400540008404,0x100100202010100050250100060280580140400400540408400,0x100101032010035025010003000205040160360002602060060,0x101010032010000300201003802808040160360302600060060,0x100100303015010350005018000380070580140400400404040,0x100100202015000050250180100070280580140400400400404,0x1001032050103502504004030400400700370302700070047,0x10001032080103802804004004020400700370002702070047,0x10000000000000000000000000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000000000,0x7000,0x500000,0x300000000000000000000000000,0x20000000000000000000000000,0x5000000,0x600,0x200000000000000000000000,0x30000000000000000000000000000,0x100000000000000000000000000000000000000,0x100000000000000000000000000000000000000000000000000,0x300000000000,0x20000000,0x4000000000000000000000000000000000,0x4000000000000000000000000000000000,0x202000025000000505070070070070,0x0,0x303000000380000806070070070070,0x0,0x0,0x0,0x200000200101020000140200404000,0x0,0x0,0x0,0x200002007070200000000200605076,0x0,0x300101030000030000140300000404,0x0,0x0,0x0,0x300003007050300000000300606076,0x0,0x0,0x8008000004030800702000080047,0x0,0x101000800800800160603000080,0x0,0x0,0x0,0x5005000004020500703000050047,0x0,0x101000000500500500160000602050,0x0,0x0,0x0,0x301000035000000505060060060060,0x0,0x201000000000280807060060060060,0x0,0x0,0x100100303010000000100380000804,0x0,0x100100202010000025010000000504,0x0,0x0,0x0,0x3030501035000040040040040,0x0,0x0,0x2020801000028040040040040,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def NF28 := q3f M5 G5 CH28 CA28 SR28 4 15 229 ST28 #[] LK28 SM28 TG28
def RF28 (t : Nat) : Bool := let s := qsk S5 9 1 t; !q5g W28 s.2.2.1 || q1iw M5 G5 CH28 (q2x CL28) s || q1td 229 ST28 #[] LK28 0 t s
set_option maxHeartbeats 0 in theorem RS28_0 : qs6 0 256 RF28 = true := by decide +kernel
theorem RA28 : qs6 0 256 RF28 = true := RS28_0
set_option maxHeartbeats 0 in theorem RC28 : qdy M5 G5 CH28 (q4c G5 CL28) W28 (q1td 229 ST28 #[] LK28 0) S5 9 1 = true := ql (fun _ => qb (by decide +kernel)) RA28
set_option maxHeartbeats 0 in theorem NS28_0 : qs6 0 16 NF28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS28_16 : qs6 16 16 NF28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS28_32 : qs6 32 16 NF28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS28_48 : qs6 48 16 NF28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS28_64 : qs6 64 16 NF28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS28_80 : qs6 80 16 NF28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS28_96 : qs6 96 16 NF28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS28_112 : qs6 112 16 NF28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS28_128 : qs6 128 16 NF28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS28_144 : qs6 144 16 NF28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS28_160 : qs6 160 16 NF28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS28_176 : qs6 176 16 NF28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS28_192 : qs6 192 16 NF28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS28_208 : qs6 208 16 NF28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS28_224 : qs6 224 5 NF28 = true := by decide +kernel
theorem NA28 : qs6 0 229 NF28 = true := (@q4n 0 112 117 NF28 (@q4n 0 48 64 NF28 (@q4n 0 16 32 NF28 NS28_0 (@q4n 16 16 16 NF28 NS28_16 NS28_32)) (@q4n 48 32 32 NF28 (@q4n 48 16 16 NF28 NS28_48 NS28_64) (@q4n 80 16 16 NF28 NS28_80 NS28_96))) (@q4n 112 64 53 NF28 (@q4n 112 32 32 NF28 (@q4n 112 16 16 NF28 NS28_112 NS28_128) (@q4n 144 16 16 NF28 NS28_144 NS28_160)) (@q4n 176 32 21 NF28 (@q4n 176 16 16 NF28 NS28_176 NS28_192) (@q4n 208 16 5 NF28 NS28_208 NS28_224))))
set_option maxHeartbeats 0 in theorem NC28 : qs6 0 229 (qfz M5 G5 CH28 (q4c G5 CL28) 229 ST28 #[] LK28 SM28 TG28) = true := q95 (q9 M5 G5 CH28 CA28 SR28 4 15 229 ST28 #[] LK28 SM28 TG28 (by decide +kernel)) NA28
theorem KN28 : q1tq CL28 := (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P26) P25) P24) P23) P22) P21) P20) P19)
set_option maxHeartbeats 0 in theorem P27 : q1u6 1 M5 S5 G5 10 := q1tx (qmp (m:=M5) (g:=G5) (w:=36)) P5 KN28 RC28 NC28
def F29 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8a075c6da6585944505d23d54ce8de3617cc2c62891c8140103042 6 i.val)
theorem P28 : q1u6 1 M22 S22 G22 10 := q1uj F29 P27
def F30 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6d85d655475c4da6524503ce34c2ca2481c61440c2040 6 i.val)
theorem P29 : q1u6 1 M23 S23 G23 10 := q1uj F30 P27
def F31 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8a075c6da6585d65544d240e2ca0452400c83511cc3c67e311e842 6 i.val)
theorem P30 : q1u6 1 M24 S24 G24 8 := q1uj F31 P19
def F32 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8df75c6da6585d65544d244d2ca39024c3c80841c00c682215e841 6 i.val)
theorem P31 : q1u6 1 M25 S25 G25 8 := q1uj F32 P19
def F33 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x85e75c6da6585d65544d23cc2ca0452440887e31e28063510d0380 6 i.val)
theorem P32 : q1u6 1 M26 S26 G26 8 := q1uj F33 P19
def F34 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e181d6da5d551140f38d30b24889c14a5847980c64827d90474c0 6 i.val)
theorem P33 : q1u6 1 M27 S27 G27 8 := q1uj F34 P19
def W35 := q47 S28 [1844224,795667]
theorem P34 : q1u6 0 M28 S28 G28 9 := q1qm W35 P2
def F36 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585954503ce2073462cc0812801495131125c3 6 i.val)
theorem P35 : q1u6 1 M29 S29 G29 8 := q1uj F36 P19
def F37 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d655140f39235350c2c0281089146107203 6 i.val)
theorem P36 : q1u6 1 M30 S30 G30 6 := q1uj F37 P17
def F38 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585954903cc28b2481c615110e3430970544c0 6 i.val)
theorem P37 : q1u6 1 M31 S31 G31 6 := q1uj F38 P17
def F39 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d655140f2d22935092001c108614c10d383 6 i.val)
theorem P38 : q1u6 1 M32 S32 G32 6 := q1uj F39 P17
def F40 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585955103ce28b2461c815110c3430970524c0 6 i.val)
theorem P39 : q1u6 1 M33 S33 G33 6 := q1uj F40 P17
def F41 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d655140f38d30b2891442061c30815124c0 6 i.val)
theorem P40 : q1u6 1 M34 S34 G34 4 := q1uj F41 P9
def C20 : CB := (0,M0,S0,7,G0)
def CA42 : Array CB := #[C20]
abbrev CL42 : List CB := CA42.toList
def CH42 : CH := some ⟨[2,7,3,13,15,2,2,2,2,2,2,2,1,0,8,6,9,14,12,1,1,1,1,1],rfl⟩
def SM42 := (0x0,0)
def W42 := q47 S35 [1049600,1032,1312256,265729,790022,1579521]
def LK42 := q7x 0x0 0x0 2 1 1 1 1 1
def FO42 : Nat → Nat × Nat := fun _ => (0,0)
def TG42 := qgx M35 0 (qj7 S35 0x0 0x0 0) 6 FO42
def ST42 := q1fo M35 S35 6 0 FO42
def RF42 (t : Nat) : Bool := let s := qsk S35 6 0 t; !q5g W42 s.2.2.1 || q1iw M35 G35 CH42 (q2x CL42) s || q1td 0 ST42 #[] LK42 0 t s
set_option maxHeartbeats 0 in theorem RS42_0 : qs6 0 128 RF42 = true := by decide +kernel
theorem RA42 : qs6 0 128 RF42 = true := RS42_0
set_option maxHeartbeats 0 in theorem RC42 : qdy M35 G35 CH42 (q4c G35 CL42) W42 (q1td 0 ST42 #[] LK42 0) S35 6 0 = true := ql (fun _ => qb (by decide +kernel)) RA42
theorem NC42 : qs6 0 0 (qfz M35 G35 CH42 (q4c G35 CL42) 0 ST42 #[] LK42 SM42 TG42) = true := rfl
theorem KN42 : q1tq CL42 := (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P0)
set_option maxHeartbeats 0 in theorem P41 : q1u6 0 M35 S35 G35 7 := q1tj (qmp (m:=M35) (g:=G35) (w:=36)) KN42 RC42 NC42
def CA43 : Array CB := #[]
abbrev CL43 : List CB := CA43.toList
def CH43 : CH := some ⟨[3,7,13,15,3,3,3,3,3,3,3,3,1,9,0,6,12,1,1,1,1,1,1,1],rfl⟩
def SM43 := (0x0,0)
def W43 := q47 S36 [1050112,1545,265729,790022,1317377]
def LK43 := q7x 0x0 0x0 2 1 1 1 1 1
def FO43 : Nat → Nat × Nat := fun _ => (0,0)
def TG43 := qgx M36 0 (qj7 S36 0x0 0x0 0) 4 FO43
def ST43 := q1fo M36 S36 4 0 FO43
def RF43 (t : Nat) : Bool := let s := qsk S36 4 0 t; !q5g W43 s.2.2.1 || q1iw M36 G36 CH43 (q4c G36 CL43) s || q1td 0 ST43 #[] LK43 0 t s
set_option maxHeartbeats 0 in theorem RS43_0 : qs6 0 64 RF43 = true := by decide +kernel
theorem RA43 : qs6 0 64 RF43 = true := RS43_0
theorem RC43 : qdy M36 G36 CH43 (q4c G36 CL43) W43 (q1td 0 ST43 #[] LK43 0) S36 4 0 = true := RA43
theorem NC43 : qs6 0 0 (qfz M36 G36 CH43 (q4c G36 CL43) 0 ST43 #[] LK43 SM43 TG43) = true := rfl
theorem KN43 : q1tq CL43 := (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxHeartbeats 0 in theorem P42 : q1u6 0 M36 S36 G36 5 := q1tj (qmp (m:=M36) (g:=G36) (w:=36)) KN43 RC43 NC43
def CA44 : Array CB := #[]
abbrev CL44 : List CB := CA44.toList
def CH44 : CH := some ⟨[3,7,13,15,3,3,3,3,3,3,3,3,1,9,12,0,6,1,1,1,1,1,1,1],rfl⟩
def SM44 := (0xc0f0003c120d03034000d0483c020d0481c0207,9)
def W44 := q47 S36 []
def LK44 := q7x 0x9 0x1b 2 1 5 1 1 1
def FO44 := qqk 1 6 0x36
def TG44 := qgx M36 9 (qj7 S36 0x3f9883b8000600 0x4a02ec2d495 9) 4 FO44
def ST44 := q1fo M36 S36 4 1 FO44
def SR44 : Array Nat := #[0x0]
def NF44 := q3f M36 G36 CH44 CA44 SR44 1 1 1 ST44 #[] LK44 SM44 TG44
def RF44 (t : Nat) : Bool := let s := qsk S36 4 1 t; !q5g W44 s.2.2.1 || q1iw M36 G36 CH44 (q4c G36 CL44) s || q1td 1 ST44 #[] LK44 0 t s
set_option maxHeartbeats 0 in theorem RS44_0 : qs6 0 64 RF44 = true := by decide +kernel
theorem RA44 : qs6 0 64 RF44 = true := RS44_0
theorem RC44 : qdy M36 G36 CH44 (q4c G36 CL44) W44 (q1td 1 ST44 #[] LK44 0) S36 4 1 = true := RA44
set_option maxHeartbeats 0 in theorem NS44_0 : qs6 0 1 NF44 = true := by decide +kernel
theorem NA44 : qs6 0 1 NF44 = true := NS44_0
set_option maxHeartbeats 0 in theorem NC44 : qs6 0 1 (qfz M36 G36 CH44 (q4c G36 CL44) 1 ST44 #[] LK44 SM44 TG44) = true := q95 (q9 M36 G36 CH44 CA44 SR44 1 1 1 ST44 #[] LK44 SM44 TG44 (by decide +kernel)) NA44
theorem KN44 : q1tq CL44 := (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxHeartbeats 0 in theorem P43 : q1u6 1 M36 S36 G36 5 := q1tx (qmp (m:=M36) (g:=G36) (w:=36)) P42 KN44 RC44 NC44
def C21 : CB := (1,M0,S0,6,G0)
def C22 : CB := (1,M36,S36,5,G36)
def CA45 : Array CB := #[C21,C22]
abbrev CL45 : List CB := CA45.toList
def CH45 : CH := some ⟨[2,7,3,13,15,2,2,2,2,2,2,2,1,9,14,0,8,12,6,1,1,1,1,1],rfl⟩
def SM45 := (0x403c0c0f0003c120d040340c0d000341c070601c00070700c18030300c1802048080c020703c180f0483c1c0d06034020d0481c0c070081c12030080c0003070081002008080002,32)
def W45 := q47 S35 []
def LK45 := q7x 0xe38e38e31884 0xd8d1594201d30f641e843c803b 6 3 11 3 1 3
def FO45 := qqk 3 14 0x31a265040e90f603d00f201d8
def TG45 := qgx M35 32 (qj7 S35 0xfe00fc00e038e0700007000f1fc01f800000000001c00380003f007f 0x1b4d808100222408920900c000004a266dd4911dc0b2344224004b3 32) 6 FO45
def ST45 := q1fo M35 S35 6 1 FO45
def SR45 : Array Nat := #[0x80,0x0,0x0,0x0,0x0,0x0,0x0]
def NF45 := q3f M35 G35 CH45 CA45 SR45 2 3 7 ST45 #[] LK45 SM45 TG45
def RF45 (t : Nat) : Bool := let s := qsk S35 6 1 t; !q5g W45 s.2.2.1 || q1iw M35 G35 CH45 (q2x CL45) s || q1td 7 ST45 #[] LK45 0 t s
set_option maxHeartbeats 0 in theorem RS45_0 : qs6 0 128 RF45 = true := by decide +kernel
theorem RA45 : qs6 0 128 RF45 = true := RS45_0
set_option maxHeartbeats 0 in theorem RC45 : qdy M35 G35 CH45 (q4c G35 CL45) W45 (q1td 7 ST45 #[] LK45 0) S35 6 1 = true := ql (fun _ => qb (by decide +kernel)) RA45
set_option maxHeartbeats 0 in theorem NS45_0 : qs6 0 7 NF45 = true := by decide +kernel
theorem NA45 : qs6 0 7 NF45 = true := NS45_0
set_option maxHeartbeats 0 in theorem NC45 : qs6 0 7 (qfz M35 G35 CH45 (q4c G35 CL45) 7 ST45 #[] LK45 SM45 TG45) = true := q95 (q9 M35 G35 CH45 CA45 SR45 2 3 7 ST45 #[] LK45 SM45 TG45 (by decide +kernel)) NA45
theorem KN45 : q1tq CL45 := (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P43) P12)
set_option maxHeartbeats 0 in theorem P44 : q1u6 1 M35 S35 G35 7 := q1tx (qmp (m:=M35) (g:=G35) (w:=36)) P41 KN45 RC45 NC45
def F46 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585954d03cd28908850e1c400648c0c114b5d1 6 i.val)
theorem P45 : q1u6 1 M37 S37 G37 7 := q1uj F46 P44
def F47 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544d240f2c81c628944e34c103142040 6 i.val)
theorem P46 : q1u6 1 M38 S38 G38 7 := q1uj F47 P44
def C23 : CB := (1,M29,S29,8,G29)
def C24 : CB := (1,M30,S30,6,G30)
def C25 : CB := (1,M31,S31,6,G31)
def C26 : CB := (1,M32,S32,6,G32)
def C27 : CB := (1,M33,S33,6,G33)
def C28 : CB := (1,M34,S34,4,G34)
def C29 : CB := (1,M37,S37,7,G37)
def C30 : CB := (1,M38,S38,7,G38)
def CA48 : Array CB := #[C23,C13,C24,C25,C26,C27,C5,C28,C29,C30]
abbrev CL48 : List CB := CA48.toList
def CH48 : CH := some ⟨[13,18,2,5,7,11,20,13,13,13,13,13,1,8,19,23,0,6,14,17,12,1,1,1],rfl⟩
def SM48 := (0x30502212070482e0d040340c0d000341c0b0701c0c020b85026140705010140b848261206048001209834220d06034020d0882c0c0b0301c0207088140005070080002,30)
def W48 := q47 S28 []
def LK48 := q7x 0x119 0x7280f3 3 1 10 1 1 1
def FO48 := qqk 2 12 0xca13cc
def TG48 := qgx M28 30 (qj7 S28 0xe03fc00004000cc807c000c7a00f306003c0007800f00018003c0010000f 0x103320014088488298c000800449108640c995862268a8c4401800801115 30) 8 FO48
def ST48 := q1fo M28 S28 8 1 FO48
def SR48 : Array Nat := #[0x500a0056000590690a5003065000900a600004060056,0x5008000000590700a60000060]
def NF48 := q3f M28 G28 CH48 CA48 SR48 4 15 2 ST48 #[] LK48 SM48 TG48
def RF48 (t : Nat) : Bool := let s := qsk S28 8 1 t; !q5g W48 s.2.2.1 || q1iw M28 G28 CH48 (q2x CL48) s || q1td 2 ST48 #[] LK48 0 t s
set_option maxHeartbeats 0 in theorem RS48_0 : qs6 0 256 RF48 = true := by decide +kernel
theorem RA48 : qs6 0 256 RF48 = true := RS48_0
set_option maxHeartbeats 0 in theorem RC48 : qdy M28 G28 CH48 (q4c G28 CL48) W48 (q1td 2 ST48 #[] LK48 0) S28 8 1 = true := ql (fun _ => qb (by decide +kernel)) RA48
set_option maxHeartbeats 0 in theorem NS48_0 : qs6 0 2 NF48 = true := by decide +kernel
theorem NA48 : qs6 0 2 NF48 = true := NS48_0
set_option maxHeartbeats 0 in theorem NC48 : qs6 0 2 (qfz M28 G28 CH48 (q4c G28 CL48) 2 ST48 #[] LK48 SM48 TG48) = true := q95 (q9 M28 G28 CH48 CA48 SR48 4 15 2 ST48 #[] LK48 SM48 TG48 (by decide +kernel)) NA48
theorem KN48 : q1tq CL48 := (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P46) P45) P40) P16) P39) P38) P37) P36) P20) P35)
set_option maxHeartbeats 0 in theorem P47 : q1u6 1 M28 S28 G28 9 := q1tx (qmp (m:=M28) (g:=G28) (w:=36)) P34 KN48 RC48 NC48
def F49 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x81e6985d65544d245074f39b65c8cd3217e22c81891ca142003044 6 i.val)
theorem P48 : q1u6 1 M39 S39 G39 9 := q1uj F49 P47
def F50 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8a071a5d65544d24508cf39f85e74d3196d814a2010c02c4087246 6 i.val)
theorem P49 : q1u6 1 M40 S40 G40 9 := q1uj F50 P47
def W51 := q47 S41 [1050113,1575425]
theorem P50 : q1u6 0 M41 S41 G41 9 := q1qm W51 P1
def F52 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65524503cc2ca2481c64c1345103502380 6 i.val)
theorem P51 : q1u6 1 M42 S42 G42 4 := q1uj F52 P9
def F53 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585544d23ce34c2ca2481c65d1143081590100 6 i.val)
theorem P52 : q1u6 1 M43 S43 G43 4 := q1uj F53 P9
def F54 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d655140f2d22935092001c108614c10d383 6 i.val)
theorem P53 : q1u6 0 M32 S32 G32 6 := q1uj F54 P15
def W55 := q47 S44 [1312256]
theorem P54 : q1u6 0 M44 S44 G44 7 := q1qm W55 P53
def CA56 : Array CB := #[C26]
abbrev CL56 : List CB := CA56.toList
def CH56 : CH := some ⟨[13,2,18,3,15,20,21,13,13,13,13,13,14,19,0,1,12,14,14,14,14,14,14,14],rfl⟩
def SM56 := (0x1c15060540215000540214000501c120983c020f0003c26030700c1803098082615098501c14098481812000481c0f0603c260d07034020d0080c0003070080002,29)
def W56 := q47 S44 []
def LK56 := q7x 0x4080e5c3854a1084 0x701c693450254034305f205e105d001f 7 3 12 3 1 3
def FO56 := qqk 4 16 0x1c693430253034105f005e005d001f0
def TG56 := qgx M44 29 (qj7 S44 0x7f01f803c7e8318180b00300000380100380007003e0007800f 0x93a1000000001042112229a742c2a241a170862b44798021d 29) 6 FO56
def ST56 := q1fo M44 S44 6 1 FO56
def SR56 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def NF56 := q3f M44 G44 CH56 CA56 SR56 1 1 8 ST56 #[] LK56 SM56 TG56
def RF56 (t : Nat) : Bool := let s := qsk S44 6 1 t; !q5g W56 s.2.2.1 || q1iw M44 G44 CH56 (q2x CL56) s || q1td 8 ST56 #[] LK56 0 t s
set_option maxHeartbeats 0 in theorem RS56_0 : qs6 0 128 RF56 = true := by decide +kernel
theorem RA56 : qs6 0 128 RF56 = true := RS56_0
set_option maxHeartbeats 0 in theorem RC56 : qdy M44 G44 CH56 (q4c G44 CL56) W56 (q1td 8 ST56 #[] LK56 0) S44 6 1 = true := ql (fun _ => qb (by decide +kernel)) RA56
set_option maxHeartbeats 0 in theorem NS56_0 : qs6 0 8 NF56 = true := by decide +kernel
theorem NA56 : qs6 0 8 NF56 = true := NS56_0
set_option maxHeartbeats 0 in theorem NC56 : qs6 0 8 (qfz M44 G44 CH56 (q4c G44 CL56) 8 ST56 #[] LK56 SM56 TG56) = true := q95 (q9 M44 G44 CH56 CA56 SR56 1 1 8 ST56 #[] LK56 SM56 TG56 (by decide +kernel)) NA56
theorem KN56 : q1tq CL56 := (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P38)
set_option maxHeartbeats 0 in theorem P55 : q1u6 1 M44 S44 G44 7 := q1tx (qmp (m:=M44) (g:=G44) (w:=36)) P54 KN56 RC56 NC56
def F57 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585123d044d38c0c41412ca2481c60805565d3 6 i.val)
theorem P56 : q1u6 1 M45 S45 G45 7 := q1uj F57 P55
def F58 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585920c204540c3ce3512ca2481c61005544d7 6 i.val)
theorem P57 : q1u6 1 M46 S46 G46 7 := q1uj F58 P55
def W59 := q47 S47 [1050113]
theorem P58 : q1u6 0 M47 S47 G47 8 := q1qm W59 P1
def F60 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d54913cc2ca59350920710108614340d380 6 i.val)
theorem P59 : q1u6 1 M1 S1 G1 6 := q1uj F60 P12
def W61 := q47 S48 [787457,1038,1050113,268801,530958,1320974]
theorem P60 : q1u6 0 M48 S48 G48 5 := q1qk W61
def C31 : CB := (1,M42,S42,4,G42)
def CA62 : Array CB := #[C31]
abbrev CL62 : List CB := CA62.toList
def CH62 : CH := some ⟨[13,2,20,3,15,21,13,13,13,13,13,13,14,1,19,14,14,14,14,14,14,14,14,14],rfl⟩
def SM62 := (0x7054021500850260f070501c0f098341c0d,8)
def W62 := q47 S48 []
def LK62 := q7x 0x119 0x1c8e 3 1 5 1 1 1
def FO62 := qqk 2 7 0x32b8
def TG62 := qgx M48 8 (qj7 S48 0xe8d428031700 0x12008d728d60 8) 4 FO62
def ST62 := q1fo M48 S48 4 1 FO62
def SR62 : Array Nat := #[0x0,0x0]
def NF62 := q3f M48 G48 CH62 CA62 SR62 1 1 2 ST62 #[] LK62 SM62 TG62
def RF62 (t : Nat) : Bool := let s := qsk S48 4 1 t; !q5g W62 s.2.2.1 || q1iw M48 G48 CH62 (q2x CL62) s || q1td 2 ST62 #[] LK62 0 t s
set_option maxHeartbeats 0 in theorem RS62_0 : qs6 0 64 RF62 = true := by decide +kernel
theorem RA62 : qs6 0 64 RF62 = true := RS62_0
set_option maxHeartbeats 0 in theorem RC62 : qdy M48 G48 CH62 (q4c G48 CL62) W62 (q1td 2 ST62 #[] LK62 0) S48 4 1 = true := ql (fun _ => qb (by decide +kernel)) RA62
set_option maxHeartbeats 0 in theorem NS62_0 : qs6 0 2 NF62 = true := by decide +kernel
theorem NA62 : qs6 0 2 NF62 = true := NS62_0
set_option maxHeartbeats 0 in theorem NC62 : qs6 0 2 (qfz M48 G48 CH62 (q4c G48 CL62) 2 ST62 #[] LK62 SM62 TG62) = true := q95 (q9 M48 G48 CH62 CA62 SR62 1 1 2 ST62 #[] LK62 SM62 TG62 (by decide +kernel)) NA62
theorem KN62 : q1tq CL62 := (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P51)
set_option maxHeartbeats 0 in theorem P61 : q1u6 1 M48 S48 G48 5 := q1tx (qmp (m:=M48) (g:=G48) (w:=36)) P60 KN62 RC62 NC62
def C32 : CB := (1,M1,S1,6,G1)
def C33 : CB := (1,M48,S48,5,G48)
def CA63 : Array CB := #[C32,C33]
abbrev CL63 : List CB := CA63.toList
def CH63 : CH := some ⟨[2,13,3,16,20,22,15,21,2,2,2,2,14,4,19,1,14,14,14,14,14,14,14,14],rfl⟩
def SM63 := (0x1c16008581c1502054021502050021409840260f0203c020f0203426030700c2602098580816098542614070501c10020401c0f098341c0d0083408030080c1c02,29)
def W63 := q47 S47 []
def LK63 := q7x 0x888881797878787169685a584a412404 0xe624698d300a16038c0295814298d120328934399a98cd0a64a40281837881b820da002f 8 3 12 4 1 3
def FO63 := qqk 4 16 0x624d31ac02950285634301939342335133413251028106f006e006d002f0
def TG63 := qgx M47 29 (qj7 S47 0x7f00f803040630071d88460602300800800e007c03f0001c007 0xc5b08051421080000000a0041a8a5d5b0aa80106a2bce108e 29) 6 FO63
def ST63 := q1fo M47 S47 6 1 FO63
def SR63 : Array Nat := #[0x2000,0x0,0x0,0x0,0x0,0x8,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def NF63 := q3f M47 G47 CH63 CA63 SR63 2 3 15 ST63 #[] LK63 SM63 TG63
def RF63 (t : Nat) : Bool := let s := qsk S47 6 1 t; !q5g W63 s.2.2.1 || q1iw M47 G47 CH63 (q2x CL63) s || q1td 15 ST63 #[] LK63 0 t s
set_option maxHeartbeats 0 in theorem RS63_0 : qs6 0 128 RF63 = true := by decide +kernel
theorem RA63 : qs6 0 128 RF63 = true := RS63_0
set_option maxHeartbeats 0 in theorem RC63 : qdy M47 G47 CH63 (q4c G47 CL63) W63 (q1td 15 ST63 #[] LK63 0) S47 6 1 = true := ql (fun _ => qb (by decide +kernel)) RA63
set_option maxHeartbeats 0 in theorem NS63_0 : qs6 0 15 NF63 = true := by decide +kernel
theorem NA63 : qs6 0 15 NF63 = true := NS63_0
set_option maxHeartbeats 0 in theorem NC63 : qs6 0 15 (qfz M47 G47 CH63 (q4c G47 CL63) 15 ST63 #[] LK63 SM63 TG63) = true := q95 (q9 M47 G47 CH63 CA63 SR63 2 3 15 ST63 #[] LK63 SM63 TG63 (by decide +kernel)) NA63
theorem KN63 : q1tq CL63 := (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P61) P59)
set_option maxHeartbeats 0 in theorem P62 : q1u6 1 M47 S47 G47 7 := q1tx (qmp (m:=M47) (g:=G47) (w:=36)) P58 KN63 RC63 NC63
def F64 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6584d45565d23420c414c2ca2481c604e3d0440 6 i.val)
theorem P63 : q1u6 1 M49 S49 G49 7 := q1uj F64 P62
def C34 : CB := (1,M43,S43,4,G43)
def C35 : CB := (1,M45,S45,7,G45)
def C36 : CB := (1,M46,S46,7,G46)
def C37 : CB := (1,M47,S47,7,G47)
def C38 : CB := (1,M49,S49,7,G49)
def CA65 : Array CB := #[C18,C31,C34,C35,C36,C37,C38]
abbrev CL65 : List CB := CA65.toList
def CH65 : CH := some ⟨[5,13,2,16,20,22,3,15,21,5,5,5,4,14,1,17,19,23,4,4,4,4,4,4],rfl⟩
def SM65 := (0x88581c16008582215070540815008540814008502e100984002100b83c260f0203c020f020342605070142e030980c22030700c2e020980822020b8582616020582e15098542e14098501c14088401c1002040220f0703c260d088341c0d008342e050881408050081408030080c1c02,50)
def W65 := q47 S41 []
def LK65 := q7x 0xd4350d4350d4350d4350d4350d0731c8711c4301c02f1bc2d2b42a3a82739c252942509425094250942508ca127c9d27411c3509411404 0x2a93052c4ca1895398da50344c638900d1100e2664046068840712ca02402846020880a10808200293c0507c074e80e203353e668780a4e8141cc4e378986a538cca6183352e66858c74a98e1404126080480a48814106421ec803810c68208c942172802810c4820883350e668180a4281404013061de083b808768006f 10 4 12 6 1 4
def FO65 := qqk 6 18 0x24c2162681895f31b799016940500a14010500a1201048cd473341c0a460281b1384c4c12538494c10cd4433410c74431c101044040100a440281190836400c10c30410e50829400810c204108cd41334040a410280404c10ef003b800ed001bc0
def TG65 := qgx M41 50 (qj7 S41 0xff80003fc0000000180000078e070003838000783c78181806018001c1c0004000200000780007f80003fe000001ff00007f 0x6c59b781102412055949260050280080805000000000000048002200524048ad5224a048ad800264076c849e4e0020209e 50) 8 FO65
def ST65 := q1fo M41 S41 8 1 FO65
def SR65 : Array Nat := #[0xc0602c0001c0e30140004000000a20007000,0xc00a00c00004020030178800000028000,0x281001a0a070071401c0000000800,0x30000000030038007000c00020900000000a2d000e00,0x0,0x30000140007080c05000000,0x5000,0x18180100000038000100038,0x4000000000,0x0,0x0,0x18000100180800000000,0x0,0x0,0x0,0xa10038a00000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x5000,0x0,0x20000000000,0x0,0x600000000010,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def NF65 := q3f M41 G41 CH65 CA65 SR65 3 7 43 ST65 #[] LK65 SM65 TG65
def RF65 (t : Nat) : Bool := let s := qsk S41 8 1 t; !q5g W65 s.2.2.1 || q1iw M41 G41 CH65 (q2x CL65) s || q1td 43 ST65 #[] LK65 0 t s
set_option maxHeartbeats 0 in theorem RS65_0 : qs6 0 256 RF65 = true := by decide +kernel
theorem RA65 : qs6 0 256 RF65 = true := RS65_0
set_option maxHeartbeats 0 in theorem RC65 : qdy M41 G41 CH65 (q4c G41 CL65) W65 (q1td 43 ST65 #[] LK65 0) S41 8 1 = true := ql (fun _ => qb (by decide +kernel)) RA65
set_option maxHeartbeats 0 in theorem NS65_0 : qs6 0 16 NF65 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS65_16 : qs6 16 16 NF65 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS65_32 : qs6 32 11 NF65 = true := by decide +kernel
theorem NA65 : qs6 0 43 NF65 = true := (@q4n 0 16 27 NF65 NS65_0 (@q4n 16 16 11 NF65 NS65_16 NS65_32))
set_option maxHeartbeats 0 in theorem NC65 : qs6 0 43 (qfz M41 G41 CH65 (q4c G41 CL65) 43 ST65 #[] LK65 SM65 TG65) = true := q95 (q9 M41 G41 CH65 CA65 SR65 3 7 43 ST65 #[] LK65 SM65 TG65 (by decide +kernel)) NA65
theorem KN65 : q1tq CL65 := (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P63) P62) P57) P56) P52) P51) P25)
set_option maxHeartbeats 0 in theorem P64 : q1u6 1 M41 S41 G41 9 := q1tx (qmp (m:=M41) (g:=G41) (w:=36)) P50 KN65 RC65 NC65
def F66 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de61759551375c6da6524503ce34c2ca2481c61440c2040 6 i.val)
theorem P65 : q1u6 1 M50 S50 G50 9 := q1uj F66 P64
def F67 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x89d71b6996164503ce5d25154cd8de8217cc2ca2481c6140083044 6 i.val)
theorem P66 : q1u6 1 M51 S51 G51 9 := q1uj F67 P64
def F68 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d55113ce2c940c3481442861c30815924c0 6 i.val)
theorem P67 : q1u6 0 M52 S52 G52 7 := q1uj F68 P0
def W69 := q47 S53 [1311744,1032]
theorem P68 : q1u6 0 M53 S53 G53 9 := q1qm W69 P67
def F70 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d55113ce2c940c3481442861c30815924c0 6 i.val)
theorem P69 : q1u6 1 M52 S52 G52 6 := q1uj F70 P12
def F71 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d55113ce2c940a5842053064800c23474c1 6 i.val)
theorem P70 : q1u6 1 M54 S54 G54 7 := q1uj F71 P44
def F72 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d551140f38d30b2481442861c30815924c0 6 i.val)
theorem P71 : q1u6 1 M55 S55 G55 4 := q1uj F72 P9
def F73 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d655140f2ca2481c614438c3430815124c0 6 i.val)
theorem P72 : q1u6 1 M56 S56 G56 4 := q1uj F73 P9
def C39 : CB := (1,M52,S52,6,G52)
def C40 : CB := (1,M54,S54,7,G54)
def C41 : CB := (1,M55,S55,4,G55)
def C42 : CB := (1,M56,S56,4,G56)
def CA74 : Array CB := #[C14,C24,C26,C39,C40,C28,C31,C5,C41,C42]
abbrev CL74 : List CB := CA74.toList
def CH74 : CH := some ⟨[2,7,13,16,18,20,22,2,2,2,2,2,19,14,1,4,8,10,12,0,6,19,19,19],rfl⟩
def SM74 := (0x70581816040580c16008580016060501414030500814008500014070481412040480812008482610040400c1000840001005034100d03034080d000341c070601c08070001c2602060081402030082616050580816098501c14040502612060480012070401810050400810098341c0d06034020d0981c14070401c0c070081c1c02040080802008080002,62)
def W74 := q47 S53 []
def LK74 := q7x 0xb00b00b00b00af1ae1ad1ac1ac0ab1ab0ab0ab0ab0ab0aa1aa0aa0a91a81a80a80a80a80a80a80a80a80a80a80a80a71a70a61a33a129f29f09d29c19c09c09a29919639519239119019008f18d28d08d08d08d08d08d08d08d08d08d08d08d08d08d08b28a18918638608608518508328037e27c27a27917727527237116d46946546236025d35765345124c54574324033e23c23a23913543413133012f12e124a1b911a089053005 0x6f01c6f31c6e01c6e0106e31c6d01c6d3286d93465034640286c3286931c680286c628670286b62a6a02a6962a6602a630346562868018646286862867028660106363465628640286301c6562862010646286362a6201e606345d0285f0346102860c405e0345c01c5b01c5f9405e3285dc405c3285b0285a934563345a93454028599365862953034589405762857634520345693455034510285503454636533355231d51036509344e3344832841040509344d32445034400284f628473284631c4f6343e0344e934440343d0284d9364c3364b3344a31e4931c430364893647329420363c028463343b034419404563444034430244201c41936406363f32a3e31d3d0363c01c3b01239934363283a936386293331e3993432034376283432838c4037634310343693635629343293003633c4032634310343001c2f0282f6402e6352df4c2cc4c2b9492a6342962a28340273342632a250402402823c422294221940206411f6351e6291d3421c0421b0341ac421994218635176291634215330143281331e120421103410c420fc400e9420d6350c6290b3420a3280931e08042079410602a05028040f7030f6020f5010f300077 12 4 12 7 1 4
def FO74 := qqk 7 19 0x31cd66399e4d2eb144d62a98055318aa53144402888021118a20b143e62a7a03cf40a166202b9404c6509b1012994250284b2688e4d914a0206343f268780d0eb1b1c3353863a700d8e49a1a634312685e4d8b19b163342c63c58c70b49b153292a668518d0981a13024260384e4d8931b1232a2463a480d8900e120122526c424d07e200d6341b26c2d8a459948bc4014c68240d0480e096400ec6a1bd302e26059490ac68158a829a0053340a65414100281405c42092841250023208463508c5210d08202104034098840e5081b1a83629066840ccc019940331e060840c0d01e2102c4005284098d41314823420465008c7810210294102054040a0087b800f6001ea003cc003b80
def TG74 := qgx M53 62 (qj7 S53 0xffff80001ff00003f001f000703c00003f00001e380007c00000ff80003fe0000f8000007000000001ff80003fc000000001e00000f8000000007800001f 0x40011240880005140911300c104a00a211001884260208320044902622569014aaa03421070820006204b1810318633806882072031c631981044427 62) 8 FO74
def ST74 := q1fo M53 S53 8 1 FO74
def SR74 : Array Nat := #[0x20200003003000020040000400400000000,0x30000003400030040003030204300000004040004040034,0x2400020040002002200420000000402400004040024,0x500025000020050002002020000030230003000023,0x300000000000000000000000000000500000000,0x400020200003003000020,0x0,0x0,0x0,0x800000000000,0x300600000003008000404000040,0x60000000000000000,0x80000000,0x0,0x60000000000000,0x4003020430000040004040034,0x0,0x40000004000200204200000,0x0,0x200800000000000000,0xa0002000200800040240000040,0x4800200420020004004040024,0x200000a000000000000000000,0x800800000000400,0x20000000000000,0xa0000000000000000,0x20000000000000000,0x900050030000000500020002000,0x90000000000000000,0x0,0x70000000000000000000,0x0,0x7000000000000000000,0x7002002000200030023000023,0x0,0x900000,0x0,0x0,0x0,0x30000000000000000,0x200000000000500000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x600000,0x600000000,0x600000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x8000,0xa000600000080,0xa000000,0x80,0x0,0xa0000,0x0,0xa00000,0x0,0xa00000000,0xa000000,0x200800000,0x80000,0xa000000000,0x48004004040,0x8000000,0x48004004040,0x0,0x0,0x200a00000000000,0x800000,0xa0000000,0x900000,0x0,0x0,0x0,0x900000000,0x90,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa00,0xa0000,0xa0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def NF74 := q3f M53 G53 CH74 CA74 SR74 4 15 112 ST74 #[] LK74 SM74 TG74
def RF74 (t : Nat) : Bool := let s := qsk S53 8 1 t; !q5g W74 s.2.2.1 || q1iw M53 G53 CH74 (q2x CL74) s || q1td 112 ST74 #[] LK74 0 t s
set_option maxHeartbeats 0 in theorem RS74_0 : qs6 0 256 RF74 = true := by decide +kernel
theorem RA74 : qs6 0 256 RF74 = true := RS74_0
set_option maxHeartbeats 0 in theorem RC74 : qdy M53 G53 CH74 (q4c G53 CL74) W74 (q1td 112 ST74 #[] LK74 0) S53 8 1 = true := ql (fun _ => qb (by decide +kernel)) RA74
set_option maxHeartbeats 0 in theorem NS74_0 : qs6 0 16 NF74 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS74_16 : qs6 16 16 NF74 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS74_32 : qs6 32 16 NF74 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS74_48 : qs6 48 16 NF74 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS74_64 : qs6 64 16 NF74 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS74_80 : qs6 80 16 NF74 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS74_96 : qs6 96 16 NF74 = true := by decide +kernel
theorem NA74 : qs6 0 112 NF74 = true := (@q4n 0 48 64 NF74 (@q4n 0 16 32 NF74 NS74_0 (@q4n 16 16 16 NF74 NS74_16 NS74_32)) (@q4n 48 32 32 NF74 (@q4n 48 16 16 NF74 NS74_48 NS74_64) (@q4n 80 16 16 NF74 NS74_80 NS74_96)))
set_option maxHeartbeats 0 in theorem NC74 : qs6 0 112 (qfz M53 G53 CH74 (q4c G53 CL74) 112 ST74 #[] LK74 SM74 TG74) = true := q95 (q9 M53 G53 CH74 CA74 SR74 4 15 112 ST74 #[] LK74 SM74 TG74 (by decide +kernel)) NA74
theorem KN74 : q1tq CL74 := (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P72) P71) P16) P51) P40) P70) P69) P38) P36) P21)
set_option maxHeartbeats 0 in theorem P73 : q1u6 1 M53 S53 G53 9 := q1tx (qmp (m:=M53) (g:=G53) (w:=36)) P68 KN74 RC74 NC74
def F75 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x81f75c6da6585134503d53925d63433001442091c62ca0a105e8e2 6 i.val)
theorem P74 : q1u6 1 M57 S57 G57 9 := q1uj F75 P73
def F76 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585544d65d23c23441402481ca2c60ce05044c 6 i.val)
theorem P75 : q1u6 1 M58 S58 G58 9 := q1uj F76 P73
def F77 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8a071a5944503ce34c2d528385b2522007981d31817d91170858dd 6 i.val)
theorem P76 : q1u6 1 M59 S59 G59 9 := q1uj F77 P73
def W78 := q47 S60 [1844224,795667]
theorem P77 : q1u6 0 M60 S60 G60 9 := q1qm W78 P0
def F79 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d649140c2ca3ce3461442481c30815544c0 6 i.val)
theorem P78 : q1u6 1 M61 S61 G61 6 := q1uj F79 P12
def F80 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d651140f39235354c2c02810c8146107242 6 i.val)
theorem P79 : q1u6 1 M62 S62 G62 6 := q1uj F80 P17
def F81 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d651140e2ca3cc3481442461c30815524c0 6 i.val)
theorem P80 : q1u6 1 M63 S63 G63 6 := q1uj F81 P12
def F82 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65124503ce34c2ca2064c11c5102543240 6 i.val)
theorem P81 : q1u6 1 M64 S64 G64 4 := q1uj F82 P9
def F83 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c6da6585d65544503ce2ca2481443064830813474c0 6 i.val)
theorem P82 : q1u6 1 M65 S65 G65 4 := q1uj F83 P9
def C43 : CB := (1,M35,S35,7,G35)
def C44 : CB := (1,M44,S44,7,G44)
def C45 : CB := (1,M61,S61,6,G61)
def C46 : CB := (1,M62,S62,6,G62)
def C47 : CB := (1,M63,S63,6,G63)
def C48 : CB := (1,M64,S64,4,G64)
def C49 : CB := (1,M65,S65,4,G65)
def CA84 : Array CB := #[C24,C21,C43,C26,C44,C45,C46,C47,C42,C31,C5,C4,C48,C49]
abbrev CL84 : List CB := CA84.toList
def CH84 : CH := some ⟨[7,2,13,18,3,15,20,21,7,7,7,7,19,1,9,14,0,8,12,6,19,19,19,19],rfl⟩
def SM84 := (0x70541815040540c15008540015060501214030500214000501c1204848101200848260f0403c0c0f0083c000f04834100d03034000d0701c18070001c26030700c18030400c0c03098081802048080c02098541215098501c14040502612060480c12000481c0f0603c120f098341c0d06034020d0981c12070401c0c070081c12030080c0003070081002008080002,64)
def W84 := q47 S60 []
def LK84 := q7x 0x22c08b022c08b022c08b022c08b022a18a822a08a0626189822418902240888620188022008802200880220088022008802200880220088021e187061c087021c087021c087021c086861a086821818602180860218086021808586160858216085821608582160858216085821608506140850212184821208482120848212084060e183820e083820e083820e083820e083060c083020c083020c083020a182820438009fc27e09f807d85f607d05f027c01ea37a05e427809de17781da27681d817585d60740dca37189c607089be26e0db616d05b216a91a6268899e267059c067019c067019c066859a06605980658594164858e262898245f897835d856e45b0568258115c2558d522529142450054004f853834e013614c893204c813014b8526449052214881220480520047851e047811c147011c047011a1450d121440508441850033f84fc13e08ec63910d863220be52d90ac52a08a612904a2125988c5209476619a05e41590522129046211043a50c90019 0x6a8041aa0286a8cd1a80106a0071a89346980a1a6628690049a49346880a5a00106818a59e0106780a19c012660c719a334658c719401c6699019201066310196640651901920346400419001c638ca18801c63b1018c0346180418a0346300718a0106231018601c6118d184c406080718001c5f8071823286000d17e0285f24d9746295e8cd9789365d98a5769405c98a174c405c98d1706285b8ca16c31c5c18d16e3295b0cd16a9365998a55e31e5a00d964628580ca166c405918d162629580ca55ec405718a15cc405680d15a01c560c715631c5400715431c538071589345598d554629548049506355398a54c628508ca14031c5318d14a334520ca946328510041426345018a53e0124f18d93862a4d0ca93a0364d98a13231c4e3101366344a80d134c404a00d1326294c0ca5260284b80492c9354a8c792801e498041246344898a124c40489901200344780d1203284780711c01c4680711c6354698a518329458049146284518d11232a4400a11034043a4d10e9404301010a0284318a90a6284200a906028410071020104024d1009403f8100fc0283f98a8fc6283ec960f83283dbd30f4c4c3ca530f03403b8c70ec01c3a8cd0e8328398c70e401c38bd30e0334378ca0dc31c368100d801c35bd30d4c4c3498d0d062a338d00cc334328ca8c802831b100c4940309904c06352f98a4bc6352e98a4b83282d8c78b4c402c98d4b06292b8ca0ac31e2a9900a8028298cd0a401c288070a0f4c27a5309c628268d009832825810094c4024a50490935238c708c01c22a4d48862a218cc08432a208c7080c401fa4d47c62a1e8ca87831c1d80d074f4c1cb1347094c1b98d06c3401a8ca0680401980d864c4018a504609351780705c9351698a85832a158ca054334148c705064c1381304c0401280d04802a1180a04464010b104409360f81003c0360e809038c410da4d8340400c80d8300ff0b83f82c0fd0a83ec280f70983d8240f50883cc200ef0783b81c0ed0683ac180df058378140dd04836c100bf0382f80c0bd0282ec0807f0181dc0406f00817c0003f 14 5 13 8 1 5
def FO84 := qqk 8 21 0x66994934c43145aa4d2a8053466299401446004a0cc80f2c40783203c1901dc068ee01c73620380071b8020dcc406d00e36b101a8650ca0346501432a4d99066cc8936634a030b10180c68c06345e194ae8cd17126cb60365b6202c98d164c52b0329586202bb1013c038989344831aa418a5200249063547314a398d1146688832a4419422004110c6886629420092118d90406c82c403f31a1fb100f8c527a3293d0091ea4d4f063c7801e3c0081e3100e0c80703283500e1a98d4c0c5260329300091818d0b865456340264a01098a880c503e02a1e0140f0070780203c9401c3150d98a06a4b032328197a60c313061298303401818e0c0070606682e3281718e0b80705de982c334161940b0c70580802c01c167a60ab13054c682a62a151a00a8cd0546542a028156200a250050c8228635143148a18d44cc52263281318f09b10048c6a2462912194090c7848c80220281119a0800703c0381cf4c0d4a60698a0346801a3280d02006b10031282189350c18e0600703126a1662a0b198058ca82c63816c400a49a8518a8286541431c0a01a053d302589a1294c0931a048d0024650120400901b04b10021282109350800e0424d41cc540e32a07194038cd0186380c64c05026028100140680a02a040140219000d88204936020200100d80804804c410149b0081000406c020ff0007f0003f4001f6000f70007b0003d4001e6000ef000770003b4001d6000df0006f000374001b6000bf0005f0002f4001760007f0003b8001bc000be0003f00
def TG84 := qgx M60 64 (qj7 S60 0xfffe00000ff80000fc01f01f0c07007003e00000f380000f00000fe00000ff80001e0000007800000001ff000007f000000000e000000f800000001ff000007f 0x100108a4088000108080024010440a014848a0184420c084320108a4098a256a05365503a2111c21000cc41266008318cce03349107440c623120000810b3 64) 8 FO84
def ST84 := q1fo M60 S60 8 1 FO84
def SR84 : Array Nat := #[0x76000001000000500005000507600000002070050,0x10000000100010040000400100160000000260010040,0x170160760110000000000000140100700602016046,0x100000000000100004004000010000000600800000000,0x80000,0x80000000085000000250002000000020000,0x200007002007200202707010070002002606000020076,0x270000000000020020000000010000200000500002500005,0x80000000000000500000000000000000000,0x24000004002004200202404010000240002604600000202046,0x20000100200120020210011000002100026060000202016,0x21000000000002000000000000100021000000400002400010,0x4000000000000000000000000000000020000,0x8000000800200010800200200000002600006,0x10000100700200001070020020000002600006,0x1007001700201207202101100000200240000020014,0x0,0x340003004800040080034040108400000038040006080048,0x30030017000100700310010710000003800006080018,0x3100037000170000100700310100100003404004000014,0x3000000000000000000000000000000000000700000000,0x50000000000000000000000000000,0x700000000000000000000000000,0x30000000000000000000000000000000000,0x0,0xa00000000000000000,0xa000000000000005000050005,0x0,0xa000000,0xd00010004000010002002001200420,0xd000000200000000000000,0xd00060000000001004000040010,0x60000000,0xd000d0000,0x760000000100700602046,0x1000000060000100004004000010,0x0,0x0,0x2000000000000000,0x0,0x0,0x80000002000000000,0x2000000000,0x2000070102007202002606000020,0x0,0x0,0x0,0x200000000000200000000001000000,0xa0000000000001000000000,0xa00000000000000000000,0xa000000000000020000000200005,0x0,0x0,0x800000000000000000,0x0,0x0,0x0,0x0,0x0,0x20000000200202002024040100002400,0x240000400200000e00260460000000,0xe00000000000,0xe0000000000,0x0,0x2040100002400060000202046,0x20000100200010e002606000000,0x1000000000e000000000,0x200e2021000100210260002020160,0xe00e00000000,0x10000000000000,0x2000000000002000000000001000010,0x21000000000002000100000000000000,0xd00000000000000000000000,0xd00000000000000000000000,0xd00000000000002100000000200010,0x0,0x4000000000000000000,0x1000000000000,0x0,0x20000000,0x20000,0x80000000020001080060,0x100000000200001070060,0x10070000020200720240000020,0x0,0x0,0xb00000000000,0x340030000000400b003804000080,0xb000000600,0x0,0x8004010840000000006080048,0xb00000000000,0x3003000000100b00380000080,0xb000000,0x0,0xa00000000000000000,0xd0000000000000000000,0xd00a0000000000000000,0x100a00100100100004004000014,0x700d00700000100004004000014,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x70000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xa000000,0xa0000,0xa00000,0xd00010009000010,0xd00010004000000,0xd00010004000010,0xd00000000000,0xd0020000000,0xd000000,0xd00000,0x0,0x0,0x0,0x0,0x0,0x10,0x0,0x0,0x0,0x0,0x0,0x20000000200c090e0,0xe00,0xe0,0x20000000000,0xc00,0xc0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xe0000,0x100000e00000,0x200e2020000202,0x200e2026000202,0xe0000000,0xb00e20b6000202,0xe00000,0x0,0x0,0x10,0xd0000000000,0xd00000000000,0xd0000a00000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x600,0x0,0x0,0xb000,0xb00,0xb0000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10,0x0,0x90,0x2,0xa0,0x0,0x0,0x0]
def NF84 := q3f M60 G60 CH84 CA84 SR84 4 15 214 ST84 #[] LK84 SM84 TG84
def RF84 (t : Nat) : Bool := let s := qsk S60 8 1 t; !q5g W84 s.2.2.1 || q1iw M60 G60 CH84 (q2x CL84) s || q1td 214 ST84 #[] LK84 0 t s
set_option maxHeartbeats 0 in theorem RS84_0 : qs6 0 256 RF84 = true := by decide +kernel
theorem RA84 : qs6 0 256 RF84 = true := RS84_0
set_option maxHeartbeats 0 in theorem RC84 : qdy M60 G60 CH84 (q4c G60 CL84) W84 (q1td 214 ST84 #[] LK84 0) S60 8 1 = true := ql (fun _ => qb (by decide +kernel)) RA84
set_option maxHeartbeats 0 in theorem NS84_0 : qs6 0 16 NF84 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS84_16 : qs6 16 16 NF84 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS84_32 : qs6 32 16 NF84 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS84_48 : qs6 48 16 NF84 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS84_64 : qs6 64 16 NF84 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS84_80 : qs6 80 16 NF84 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS84_96 : qs6 96 16 NF84 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS84_112 : qs6 112 16 NF84 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS84_128 : qs6 128 16 NF84 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS84_144 : qs6 144 16 NF84 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS84_160 : qs6 160 16 NF84 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS84_176 : qs6 176 16 NF84 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS84_192 : qs6 192 16 NF84 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS84_208 : qs6 208 6 NF84 = true := by decide +kernel
theorem NA84 : qs6 0 214 NF84 = true := (@q4n 0 112 102 NF84 (@q4n 0 48 64 NF84 (@q4n 0 16 32 NF84 NS84_0 (@q4n 16 16 16 NF84 NS84_16 NS84_32)) (@q4n 48 32 32 NF84 (@q4n 48 16 16 NF84 NS84_48 NS84_64) (@q4n 80 16 16 NF84 NS84_80 NS84_96))) (@q4n 112 48 54 NF84 (@q4n 112 16 32 NF84 NS84_112 (@q4n 128 16 16 NF84 NS84_128 NS84_144)) (@q4n 160 32 22 NF84 (@q4n 160 16 16 NF84 NS84_160 NS84_176) (@q4n 192 16 6 NF84 NS84_192 NS84_208))))
set_option maxHeartbeats 0 in theorem NC84 : qs6 0 214 (qfz M60 G60 CH84 (q4c G60 CL84) 214 ST84 #[] LK84 SM84 TG84) = true := q95 (q9 M60 G60 CH84 CA84 SR84 4 15 214 ST84 #[] LK84 SM84 TG84 (by decide +kernel)) NA84
theorem KN84 : q1tq CL84 := (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P82) P81) P9) P16) P51) P72) P80) P79) P78) P55) P38) P44) P12) P36)
set_option maxHeartbeats 0 in theorem P83 : q1u6 1 M60 S60 G60 9 := q1tx (qmp (m:=M60) (g:=G60) (w:=36)) P77 KN84 RC84 NC84
def F85 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8de75c6da6585d24503ce5154d634c8217e22c62091ca140083044 6 i.val)
theorem P84 : q1u6 1 M66 S66 G66 9 := q1uj F85 P83
def F86 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de75c5d64502ca5544d21443ce34c0c22481c60406da658 6 i.val)
theorem P85 : q1u6 1 M67 S67 G67 9 := q1uj F86 P83
def F87 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1u3 0x8e28607de6995134503ce5565d234c0c414020724a2c60816dc758 6 i.val)
theorem P86 : q1u6 1 M68 S68 G68 9 := q1uj F87 P83
def C50 : CB := (1,M5,S5,10,G5)
def C51 : CB := (1,M22,S22,10,G22)
def C52 : CB := (1,M23,S23,10,G23)
def C53 : CB := (1,M24,S24,8,G24)
def C54 : CB := (1,M25,S25,8,G25)
def C55 : CB := (1,M26,S26,8,G26)
def C56 : CB := (1,M27,S27,8,G27)
def C57 : CB := (1,M39,S39,9,G39)
def C58 : CB := (1,M40,S40,9,G40)
def C59 : CB := (1,M50,S50,9,G50)
def C60 : CB := (1,M51,S51,9,G51)
def C61 : CB := (1,M57,S57,9,G57)
def C62 : CB := (1,M58,S58,9,G58)
def C63 : CB := (1,M59,S59,9,G59)
def C64 : CB := (1,M66,S66,9,G66)
def C65 : CB := (1,M67,S67,9,G67)
def C66 : CB := (1,M68,S68,9,G68)
def CA88 : Array CB := #[C50,C51,C52,C53,C54,C55,C56,C57,C58,C59,C60,C61,C62,C63,C64,C65,C66]
abbrev CL88 : List CB := CA88.toList
def CH88 : CH := some ⟨[11,5,7,30,13,16,18,28,31,2,3,15,14,19,33,1,4,8,9,23,25,34,0,10],rfl⟩
def SM88 := (0x1180c3a030c80c30030b80c26030880c1c030600c14030400c0c03118084402108083a020c80830020b80826020500812020300846201108042200708010201187c441f1087c321f0987c021f11878441e10878301e060780c1e00078441c0e870321c0c070141c02070421b0e86c321b0c06c121b0e868321a0c0681c1a0406844160b8582616050580816108542e150985412150b85026140705030120b8482612060484410088401c1006040141002040420f0883c1c0f0603c120f0c834260d088341c0d06034020d1182c3a0b0882c140b0482c100b0302c32070501c12070401c0c070081c46050e8142e050881408050081400051080c08030080c0003070080802008080002,118)
def W88 := q47 S6 []
def LK88 := q7x 0xa714e29c531a53486895099f53c674ce89d134e614ab9352624547a8c712e244418730c614c218410820cc11813021f9bcd782e75c1b796f0de1b8b696d0d69a533a654c6985308610c2184308610c21762da5a2b255d2aa542a814ca834ba8f115221432828f61e13c072cd999b3225ecb89692c2564a89342524146b0ad0fc1701a806 0x2f0d3174698b834c5e19b2e0c7978cb0ba6355c19aaea561712b0b6642593152c0d316d2c8ae3585a4a0ac990558698b4c64551ac2cb191506b0b06355618f2c25615c684a831e564ac2a990550682a60345300e2981014de98a4328523262919612c050a29414f315258d31458c8a064e4d3262618a9286b09a6414f632272535352989864d491ac25a56128c829231e48194241931224b08e32846020238d31140808f2584401a230d31140508d2584400e22c96110080869584232620990100668869643f19a212591052c8809643f32c1f1960f0068740283d32c1f3190f4c68700283c6321da534e8c987262a381ac1ba560d8cb06a34c3419a1bd590cc6506d56435ab21a5590ccc98649583132c180cd0b80986556431ab2178ca0b4080615642f1a6160100baac85a34c2c014159990acc6854358291a6150d90a46c85064027320131900a12984e64c2631a128d609468048c70234b211196084c98403401f7b80f256075298389401b3320d00d0670e0309581732c0b0d305466829870134ac09253044cb0203340f02607250034ce0183640b1ac053160252b01094007326030d9015fb608fcf0377d813bbc04efe005ff 11 3 13 7 1 3
def FO88 := qqk 7 20 0x32c584ac564ac554b2516324f6324d4ac4b1a14b4ac4a320ca1a0ca7a64532c406323c3273c6323a4a6ba4a63a326ba4ac39320b918f3992c3492c3092c2e92c2d0202d4b2244b2234b2224b22132c216321c31a1c6321b4a69b3261b3151b1ac1bab219ab218ab217ab21632616ab214ab212ab2111a611ab2101a6100141031a0e1b20d1b20c4a6083260831a081a007638064b20632c06326061a0067b8054ac054a6054a0053320501a05c38044ac0432c041a60419a04c38034ac034a60332c0319a03026034a002338021b2021ac0262c014ac014a001326011b2017ed807e78077d80777803bf802ff80
def TG88 := qgx M6 118 (qj7 S6 0x1ffff800000000000000000000000000000000000000000fe07f0000000000007e007c007e0000000003ffc000000007c00f0007c000000f0000ffff000000f803800000000003c0000003f0000000000003f01f8000000000003f800000078000000000000000000001fffe000000000000000000000000000007fff800000000000000000000000000001ffff000000000000000000000000000003ffe0003fffff800000000000000000007fff 0x800e01ce38410042004100200102032824842080822084888208e007800004408841046004c004600042011100008110820044009000440084008001200030000001800810410108002090024007004110424400310108222109042000788220004882080840445c007000410e3b80010002041020000c00300080000031b30004000040000e0000800800040022e38e200080800700e100104108840041007bc000000000001020800100008010008777 118) 13 FO88
def ST88 := q1fo M6 S6 13 1 FO88
def SR88 : Array Nat := #[0x25088a20844529421288450942108422084a10942108422080210842328c23088430086308460084231144110442114401042108843114810940111445290250842518ca2114a508422108a7284e1084e319c42394a7,0x80008001004a00080008001280220042009401284200840108421194620082008c6108c01084622880210821100411042010802290422804109401280812842000c0010005014421040129421080030004001400,0xc700044308a00100220004010c2500040888110846000803100630006300e0310860108430087118c01088601404210802108401086110003000a412842508a418d4008c0010143000e02884210a001422518c230004002940,0x42500421088a0084400080208025000402880008420004010880100021004a1088200840108421084201946210c02100431840108061000841104211002200810900108003000200140510842008a5084210406001000,0x33844111c4108ce3108621880111c421084310c6129e22144638885118c6338c421804318c011086010e2310c423880210842184421084218863714827086e089c2290637084e18ce7288e218c22108f1380a319c4239dc7,0x2508422288210942110421088a21084108821280252944228425108a1084250802110421084210842118ca310860104230044310c6108c21210822082408844008852042418c810c0a514041084422c0a10c06381090,0x29045108c2294a529042284a10982110425084a10842110401084211946318442180431842300421188a210822108a20082108442188a530442114e509c2109c6338847,0x12844510422294416044209421084220842128421084410042108465184611086010c6108c01084652042500445115840942109463294a10844211ce509c2109c63394a7,0x942228821114a5084a211465184611086218c25084210882008421088a208822108a200841084452042500445114a41942109442294a108442114e519c2109c42394a7,0x4a129461404a52842528c25084210a02109421284210850108421088a208822108a200821084452042500485114a40942109442294a1084e8114e509c2109c42394a7,0x942228422094a5084a2084a108421084a119461184421886308460088a208822108a20082110c452042500445114a40942319442294a108442114e509c2319c42394a7,0x2000a4100c228002000a0204a00880130425004a108021004210846518802180231840300421188a200842104401044108042008a02880230025284210006000800,0x520400080212800501020004a00ac2108025004a108021004210846518c02080231840300421188a200842084401044108042008a02ac0208025284210006000800,0x420842009402100010002f08440084012802f08401080210842378c401040118c211802108ca4108a010425004a0204a108003000e02884208025284210006001400,0x4000400080250004000400194620082008c6128420084010842111440108410880210821008a41080010420004a020c0108002000a0288420802528c210004001400,0x31c00110c228006009c05108430940010231894211800200c6308c0018c0380c42180430004388c600844300a021084010842008430880018005209425284520c6a004600080a,0x638002218450008011000200861280020444088c2a209421284a20c601c06200c021006010e231802110c02808421004210802128220006001c051084214002844aa5046000800,0x18e0008861140420044000843094001004204421180021844018c0018c0380c40008421804388c6008460014825084a114831a80118003000e02884214002844a31846002940,0xc600044308a001802800c40408612800204511184230004018c011800218050108420084210042184600148250880114831800110143000e02884240002844a31844002940,0x638002318530188011000200843094004c46204421180030044018c0010c0280840008421004218460014840084a114831800110143000e02a44214002844a31844002940,0x500880110050088111022308803100630007018843008420004388c600845010842008421004218440028825084a114831a8011800202a002884210a001422518c230004002940,0x1094010842228021100020082009400100a2000212904a1084011404084012842208021004210802108065188030084010c630042018400280a210840114aa0042080c00,0x10940108422280212104410401280020148020421000200848008400084012842008021004210802108065188030086010c610042018400280a210880114a10042080c00,0x84a008421214610880010041004a0010620002108001004220040008401284240042008421084200108400842000440102100021000200140520840114a10842081000,0x84a008421114210880010021004a000822000210800108422004000840328c401884010c61004200108200842000440102120023000200140510840114a10846001000,0x5008822008a0088051000108401088010003008441004200842108470188430084010c61004201908220842200440102120021000600400510842008a5084210406001000,0x67088223882119c6210c4310022388421086218c272880218c221086318ce31086010c630884310c0310c423880210842184421084218863714827086e089c2710637084e,0x19c2208842084630884310c40088e2108421886309c42144638885118c6338c421804318c011086010e2318dc7209c21b822708a418dc319ce511c431844211e270146339dc7,0x19c22088e2084671884318d2139c62124431a423184a78885118e2988c43108e200842108611084210c6e2904e10dc1238452084e18ce7288e218c27488f13944239dc7,0x33844111c4308ce31086210c40088e21084218843184a7888511c46214443108e200842108611084210c6e2904e10dc1138452084e18ce7288e218c22108f13944239dc7,0x6708c2738c2119c6348c221880111c424884218863094f14c4631c4428886211c401092210c221084218dc5211c21b822708a4109c319ce539c431844211e270144239dc7,0x1ce11044710c2338c421c62129e221446388e2310ce31086010c63004711884211c401084210c221086273845209c21b82520c6e109c7888e511c43184f1380a319c4239dc7,0x12842111441084a10882108484110412042128025294422842521481084250802110421084210842118ca310860104230046310c6108c21814a280821090458142180c70,0x9421088a2084651884310421114421084310425004a52884518c4228421094200844108c2108421084842088219022110022148109021814a280863088458142181090,0x9421090a3084250848108421114422082110425004a529061094422842109420084810842108421084842108209022110022148109021814a480821088458142181090,0x128421108210842108821084411084108821280252844228425108a108c6518843008211802218863084842088209022110022148319021814a280821088458146381090,0x52844111441084a1088226844510842084410842508021104210842318ca3108601042300443104232348420882090221100208483191b0294a280821088410c06381090,0xa411442308a51198610825084c108821084a10842110401084211946318442180431842300421194a60884239ca13842138c67,0x4a111441088a51058110865184611086218c250842108820084210948109401114456106508425294210884239ca338421394a7,0x25094a30a0252882c0a08128421085010842128421085010842109481094012144561025084252942109d0239ca138421394a7,0x4a111421104a510581108250842108421194611844218863084600948109401114456102508c65294210884239ca138463394a7,0x108c6100c228042000a0205e10880130425005e108021004210846f1880218023184030042119c0510046004a50842000c00,0x59021080212804501020005e10ac2108025005e108021004210846f18c0208023184030042119c0558041004a50842000c00,0x108210802500840004001bc620082008c61784200840108421290420004108001280830042001c0510841004a51842001400,0xc700044308a00180270144210c25000408c625185441284a51d4418c0380c40180430004388c600844300a0210840108420084a08800,0x63800221845010c01380a210c250004014625084600086118c230006300e0310002180021c46300423000a41284a508a418d4008c00,0xa01800e210a011023189461100631846000e031086010c0010e2318021140421080210840108611000a209425284520c6a004600080a,0x638002218450108011000210c25000401081118544128425094418c0380c40008401804388c600846001c0510842800508954a08c00,0x2804400880280440888115284a109425107018803008400004388c600845010842008421004250440040051084214002844aa5046000800,0x501080110a01100420446110c2200c6000e03100021080010e23180215104a109422906350023002002884214002844a31846002940,0x4c0620044010a014c462044611802200c6000a021000210840108615108010942290630002202a002a44214002844a31844002940,0x1094010842228421100020042009400104400042520802108022808108065188031080218c6008400280a2108022954008c00,0x14022088022802201440028c250842008a02060108820084010842008e03100601080218c6008403800a210840114aa0042080c00,0x140242088228022014802042100424004200060108020084010842008e031006010c0218c2008403800a210880114a10042080c00,0x9018822008a0090620002108021100200060109001080210842121080108400088020420004200400520840114a10842081000,0x5008822004a00882200021084211002000e0310062100431840121040108400088020424004600400510840114a10846001000,0x3384411084108c61108621880111c421084310c613944010c611084318c671884300863184421886018c6e3904e10dc11384e20c6e,0xe0000070000038c0018062000071000200c401800700040000030004000c000000000c0010003100e2000000006000800100020006e0000e001c0038007000e0004e,0x19c2309ce30846718d230886200447109221086218c272a40418c2210843108e200849108611084210c6e2908e10dc11384e2084e,0xe0000070000038c0300062000071004000c40000e000c0010003000e00006000060000400000000c403880000003000400080000803700007000e001c0000007004e,0x39c22088e218467188438c5872880218c2388c4338c421804318c2300c42108e2008421086110843139c22904e10dc1710637084e,0x67088221082118c2210c63484e72084910c6908c613884288c714c4631b8e4138437048e1148319ce511c43184e911e2729dc7,0x739c411084308c6110871884e210a231c4711886718843008631802388dce11c827086e094831b8f111ca23886309e270146339dc7,0x9421088410842108441084242088209021094012942211421290a40846328c421804108c0118c43184302945010421208b028c70,0x14a1104451042128422091a421044104810842128401088210842118c65188430082118023188211b60529450104212082180c70,0x14a11044510c6328c421884d088a21084218821084a100422084610848d21082208640884400821236052945010c611082181090,0x14a120c8518421284240844d088a21104108821084a100424084210848d210842082408844008212360529490104211082181090,0x14a1104420842108422089a1104421042218c651884300821180221888d210822082408844008632360529450104211086381090,0xc700044308a021802701442184a0008028c4a30a8825094a3a883180701880010c0010e2318021,0x28060038842804408c6255284a129475107018803008600087118c0108a0210840108420084a08800,0xa02800e21402200a3128c221846308c001c062000430004388c60085441284a508a418d4008c00,0x140420044280440108115284a109425107018800108000087118c010c00510842800508954a08c00,0xa01104400940110440028c200842008a020e03100621004318c01800a2108022954008c00,0x380000000000060000601880001c00008031006001c001000000c001000300000000030004000dc0001c0038007000e001c0,0x380000000000c001800310000380020006200007000600080018007000030000300002000000006e0000e001c0038000000e,0xe7388221086118c2210e3161ca20086308e2310ce31086010c6308c0373847209c21b82e20c6e,0x2000000000000000000000000000000,0x7000003800001c60180031000038802000620000000c0010003100e20000000c00100020006e0000e001c0038000004e,0x0,0x3800001c00000e300060580070004000003002200000000060008003880000000180020004003800001c0038007000e0004e,0x0,0x3800001c00000e300c00000e000c008800038000180001800000002000e20000000c0010000101c00000e001c0000007004e,0x5284411082108421088246908411041204631946210c020846008c626c0a528a020842410c70,0x1405001c4280440146255284a12947510701880010c0010e2318021,0x0,0x0,0x7000000000000c0000c0b000e00080000060044000000000c0070000038007000e001c0,0x0,0x7000000000018003000003800300220000e000060000600000003800001c0038000000e,0x0,0x0,0x0,0x0,0x0,0x0]
def NF88 := q3f M6 G6 CH88 CA88 SR88 5 31 95 ST88 #[] LK88 SM88 TG88
def RF88 (t : Nat) : Bool := let s := qsk S6 13 1 t; !q5g W88 s.2.2.1 || q1iw M6 G6 CH88 (q2x CL88) s || q1td 95 ST88 #[] LK88 0 t s
set_option maxHeartbeats 0 in theorem RS88_0 : qs6 0 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_256 : qs6 256 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_512 : qs6 512 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_768 : qs6 768 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_1024 : qs6 1024 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_1280 : qs6 1280 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_1536 : qs6 1536 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_1792 : qs6 1792 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_2048 : qs6 2048 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_2304 : qs6 2304 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_2560 : qs6 2560 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_2816 : qs6 2816 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_3072 : qs6 3072 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_3328 : qs6 3328 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_3584 : qs6 3584 256 RF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem RS88_3840 : qs6 3840 256 RF88 = true := by decide +kernel
theorem RA88 : qs6 0 4096 RF88 = true := (@q4n 0 2048 2048 RF88 (@q4n 0 1024 1024 RF88 (@q4n 0 512 512 RF88 (@q4n 0 256 256 RF88 RS88_0 RS88_256) (@q4n 512 256 256 RF88 RS88_512 RS88_768)) (@q4n 1024 512 512 RF88 (@q4n 1024 256 256 RF88 RS88_1024 RS88_1280) (@q4n 1536 256 256 RF88 RS88_1536 RS88_1792))) (@q4n 2048 1024 1024 RF88 (@q4n 2048 512 512 RF88 (@q4n 2048 256 256 RF88 RS88_2048 RS88_2304) (@q4n 2560 256 256 RF88 RS88_2560 RS88_2816)) (@q4n 3072 512 512 RF88 (@q4n 3072 256 256 RF88 RS88_3072 RS88_3328) (@q4n 3584 256 256 RF88 RS88_3584 RS88_3840))))
set_option maxHeartbeats 0 in theorem RC88 : qdy M6 G6 CH88 (q4c G6 CL88) W88 (q1td 95 ST88 #[] LK88 0) S6 13 1 = true := ql (fun _ => qb (by decide +kernel)) RA88
set_option maxHeartbeats 0 in theorem NS88_0 : qs6 0 16 NF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS88_16 : qs6 16 16 NF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS88_32 : qs6 32 16 NF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS88_48 : qs6 48 16 NF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS88_64 : qs6 64 16 NF88 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem NS88_80 : qs6 80 15 NF88 = true := by decide +kernel
theorem NA88 : qs6 0 95 NF88 = true := (@q4n 0 48 47 NF88 (@q4n 0 16 32 NF88 NS88_0 (@q4n 16 16 16 NF88 NS88_16 NS88_32)) (@q4n 48 16 31 NF88 NS88_48 (@q4n 64 16 15 NF88 NS88_64 NS88_80)))
set_option maxHeartbeats 0 in theorem NC88 : qs6 0 95 (qfz M6 G6 CH88 (q4c G6 CL88) 95 ST88 #[] LK88 SM88 TG88) = true := q95 (q9 M6 G6 CH88 CA88 SR88 5 31 95 ST88 #[] LK88 SM88 TG88 (by decide +kernel)) NA88
theorem KN88 : q1tq CL88 := (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (qh4 (show q1tq [] from fun _ h => False.elim (List.not_mem_nil h)) P86) P85) P84) P76) P75) P74) P66) P65) P49) P48) P33) P32) P31) P30) P29) P28) P27)
set_option maxHeartbeats 0 in theorem P87 : q1u6 1 M6 S6 G6 14 := q1tx (qmp (m:=M6) (g:=G6) (w:=36)) P6 KN88 RC88 NC88
def witC : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 10]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [13, 18]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [3, 20]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [19, 21]⟩, ⟨.not, [22]⟩, ⟨.or, [23, 24]⟩], 25⟩
theorem witFan : PEqualNP.MetaComplexity.FanInTwo witC := by
  intro g hg
  simp only [witC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem witRB : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witC := by
  have h : ∀ j : Fin witC.gates.length, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witC j.val).inputs, i < 12 + j.val := by decide
  intro j hj; exact h ⟨j, hj⟩
end PEqualNP.Outside.V_meta_124851__k14_aux
open PEqualNP.Outside.V_meta_124851__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124851__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7993665708 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7993665708 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  constructor
  · refine ⟨witC, witFan, witRB, by decide, by decide, ?_⟩
    decide +kernel
  · intro C hfan _ hnot hrep
    by_contra hlt
    have hle : C.size ≤ 13 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
    let raw : List (BitVec (6 * 6)) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
    let target : BitVec (6 * 6) := 0x1dc75a8ac
    let stock : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820, 0xfc0000000]
    have checked : q1u6 1 (q1cm (6 * 6)) stock target.toNat 14 :=
      ql5 (by decide +kernel) (by decide +kernel) (by decide +kernel) P87
    have root := qs (raw := raw.map BitVec.toNat) (by decide +kernel) checked
    exact qan raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
      ⟨C, hfan, hnot, hle, hrep⟩
