import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124985__k13_aux
def q18u (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def qih (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := q18u packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)
def ql8 (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem qfc {start count i : Nat} {check : Nat → Bool}
    (h : ql8 start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && ql8 (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem q66 {start left right : Nat} {check : Nat → Bool}
    (a : ql8 start left check = true)
    (b : ql8 (start + left) right check = true) :
    ql8 start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && ql8 (start + 1) (left + right) check) = true
    change (check start && ql8 (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
def ql1 (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def qpa (base : List Nat) (fuel remNot token : Nat) :
    (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, remNot, ql1 base token, [])
def qjg (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def qkf (mask token : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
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
      some (fuel - 1, nextRem, qjg w rest, (w, x, y) :: history)
def qpw (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep
def qnn (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed
def qgr (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (qnn mask stock seen word)) words) []
def qcc (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then qnn mask stock (qnn mask stock seen a) b else seen))
    history start
def qdc (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  qcc mask stock history (qgr mask stock words)
def qv1 (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def qob (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if qv1 mask word then count + 1 else count) words
def qig (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w
def q7o (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  qig mask bank a && qig mask bank b && (w == a &&& b || w == a ||| b)
def qb3 (mask : Nat) (bank : List Nat) (w a : Nat) : Bool :=
  qig mask bank a && (w == mask ^^^ a)
def q7p (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : (List Nat × Nat) :=
  List.rec (motive := fun _ => List Nat → (List Nat × Nat)) (fun _ => ([], 0))
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !qig mask bank v then
        if q7o mask bank v (a &&& mask) (b &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2)
        else if qb3 mask bank v (a &&& mask) then
          let r := next (v :: bank)
          (v :: r.1, r.2 + 1)
        else next bank
      else next bank) recipes bank
def qg0 (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - qob mask ws
     if remaining < lower then
       let start := qgr mask stock ws
       if start.length + remaining < lower then
         let needed := qcc mask stock history start
         if needed.length + remaining < lower then
           let r := q7p mask needed history.reverse stock
           (r.2 + remNot ≤ boundNb) && (r.1.length + remaining < lower) &&
             ws.all (fun w => qig mask (r.1 ++ stock) (w &&& mask))
         else false
       else false
     else false)
def qf8 (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => qg0 target state bound || later) bounds
def qac (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def qfr (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a b, qac mask bank a ∧ qac mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)
def qhd (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a, qac mask bank a ∧ out = mask ^^^ a
def qqj (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  qhd mask bank out ∨ qfr mask bank out
def qga (mask : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | _, [] => True
  | 0, w :: ws => qfr mask roots w ∧ qga mask (w :: roots) 0 ws
  | nb + 1, w :: ws =>
      (qfr mask roots w ∧ qga mask (w :: roots) (nb + 1) ws) ∨
      (qhd mask roots w ∧ qga mask (w :: roots) nb ws)
def q19d (nb mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, qga mask roots nb values →
    qac mask (values ++ roots) target → minimum ≤ values.length
def q19l (bounds : List (Nat × Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, q19d bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1
theorem qew (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem q6w {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, qac mask big x)
    (av : qac mask small w) : qac mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
theorem q6a {mask : Nat} {roots values : List Nat} {nb1 nb2 : Nat}
    (hle : nb1 ≤ nb2) (h : qga mask roots nb1 values) :
    qga mask roots nb2 values := by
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
theorem q69 {nb mask : Nat} {roots : List Nat} {target m1 m2 : Nat}
    (hle : m1 ≤ m2) (h : q19d nb mask roots target m2) :
    q19d nb mask roots target m1 :=
  fun values build hit => Nat.le_trans hle (h values build hit)
theorem qds {bound : (Nat × Nat × List Nat × Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    (old : q19l bounds)
    (new : q19d bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1) :
    q19l (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def qy4 (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j
theorem qii {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, qac n bank (f v))
    {values : List Nat} (h : qga m roots nb values) :
    qga n bank nb (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, qac n bank (f v))
      (h : qac m roots v) : qac n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  have stepSup {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qac n bank (f u)) :
      ∀ w ∈ v :: roots, qac n (f v :: bank) (f w) := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact q6w (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (src _ hw)
  have mapMono {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qac n bank (f u))
      (gm : qfr m roots v) : qfr n bank (f v) := by
    rcases gm with ⟨a, b, ha, hb, eq | eq⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inl (eq ▸ meet a b)⟩
    · exact ⟨f a, f b, av src ha, av src hb, Or.inr (eq ▸ join a b)⟩
  have mapNot {bank roots : List Nat} {v : Nat}
      (src : ∀ u ∈ roots, qac n bank (f u))
      (gn : qhd m roots v) : qhd n bank (f v) := by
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
theorem ql9 {m n nb : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, qac n bank (f v))
    (bound : q19d nb n bank (f goal) minimum) :
    q19d nb m roots goal minimum := by
  intro values build hit
  suffices qac n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (qii f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact q6w (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)
theorem qaz {mask nb : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, qac mask big w) (build : qga mask small nb values) :
    qga mask big nb values := by
  simpa using qii id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply build
theorem qex {nb mask goal minimum : Nat} {old new : List Nat}
    (lower : q19d nb mask old goal minimum) (supply : ∀ w ∈ new, qac mask old w) :
    q19d nb mask new goal minimum := by
  apply ql9 id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower
def qkh (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask
def qzl (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b
theorem qg7 (d : Bool) (a b : Nat) : qzl d a b = qzl d b a := by
  cases d <;> simp [qzl, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Nat}
def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ qkh mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ qkh mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ qkh mask a ∧ qkh mask b ∧ a ≠ b ∧
      qzl d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (qzl d a b) U))
theorem LiveWord.stop {target : Nat} (hp : qkh mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qkh mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : qkh mask a) (hb : qkh mask b) (hab : a ≠ b)
    (hfresh : qzl d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (qzl d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : qkh mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qkh mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : qkh mask a) (hb : qkh mask b) (hab : a ≠ b)
      (hfresh : qzl d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (qzl d a b) U)),
      motive k t (insert (qzl d a b) U) tail →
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
theorem q7q {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, qkh mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem qg5 {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : qzl d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def q15f (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬qkh mask w
def qfl (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  ∃ a ∈ ws, qkh mask a ∧ w = mask ^^^ a
def qa5 (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ qkh mask a ∧ qkh mask b ∧
    a ≠ b ∧ out = qzl d a b
theorem qer {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q15f mask w z ∨ qa5 mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ LiveWord mask target k' t S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := q7q h z hm
      rcases hz with hr | ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (qzl d a b)
        have ht : LiveWord mask target k t (insert (qzl d a b) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : qzl d a b ∉ insert a (insert b U) := by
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
theorem qgt {w : List Nat} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q15f mask w z ∨ qfl mask w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ t' ≤ t + 1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := q7q h z hm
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
def q19b (mask word : Nat) : Prop := word &&& mask = word
theorem q6o {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, q19b mask w) (aw : qac mask bank word) :
    q19b mask word := by
  rcases aw with rfl | rfl | hw
  · simp [q19b]
  · simp [q19b]
  · exact all _ hw
theorem qio {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q19b mask w) (g : qqj mask bank out) :
    q19b mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have ma := q6o all ha
    unfold q19b at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := q6o all ha
    have mb := q6o all hb
    simp only [q19b] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := q6o all ha
    have mb := q6o all hb
    unfold q19b at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
theorem q8e {bank : List Nat}
    (all : ∀ w ∈ bank, q19b mask w) (d : Bool) {a b : Nat}
    (ha : qac mask bank a) (hb : qac mask bank b) :
    q15f mask bank (qzl d a b) ∨ qa5 mask bank (qzl d a b) := by
  have c0 : q15f mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q15f mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : qac mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ qkh mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := q6o all ha
  have mb : b &&& mask = b := q6o all hb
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
  · rw [qg7]
    cases d
    · exact Or.inl (by simpa [qzl] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [qzl, hz] using c0)
      · exact Or.inl (by simpa [qzl, hm] using cm)
      · exact Or.inl (by simpa [qzl, q15f] using (Or.inl hv : q15f mask bank b))
  · rw [hma, qg7]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [qzl, hz] using c0)
      · exact Or.inl (by simpa [qzl, hm] using cm)
      · exact Or.inl (by simpa [qzl, mb, q15f] using (Or.inl hv : q15f mask bank b))
    · exact Or.inl (by simpa [qzl, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [qzl] using c0)
    · exact Or.inl (by simpa [qzl, q15f] using (Or.inl ha' : q15f mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [qzl, ma, q15f] using (Or.inl ha' : q15f mask bank a))
    · exact Or.inl (by simpa [qzl, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [qzl, q15f] using (Or.inl ha' : q15f mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem q4o {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q19b mask w) (gate : qfr mask bank out) :
    q15f mask bank out ∨ qa5 mask bank out := by
  rcases gate with ⟨a, b, ha, hb, h | h⟩
  · subst out; exact q8e all false ha hb
  · subst out; exact q8e all true ha hb
theorem q6q {bank : List Nat} {out : Nat}
    (gate : qhd mask bank out) :
    q15f mask bank out ∨ qfl mask bank out := by
  have c0 : q15f mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q15f mask bank mask := Or.inr fun h => h.2 rfl
  rcases gate with ⟨a, ha, rfl⟩
  by_cases zh : a = 0
  · subst zh; exact Or.inl (by simpa using cm)
  by_cases mh : a = mask
  · subst mh; exact Or.inl (by simpa using c0)
  exact Or.inr ⟨a, (ha.resolve_left zh).resolve_left mh, ⟨zh, mh⟩, rfl⟩
theorem q5c {roots values : List Nat} {nb : Nat}
    (all : ∀ w ∈ roots, q19b mask w) (builds : qga mask roots nb values)
    (hit : qac mask (values ++ roots) target) (p : qkh mask target) :
    ∃ k t S, k ≤ values.length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots nb with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have ht : qac mask (ws ++ w :: roots) target :=
      Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    have stepMono {nb' : Nat} (gm : qfr mask roots w)
        (tl : qga mask (w :: roots) nb' ws) (hle : nb' ≤ nb) :
        ∃ k t S, k ≤ (w :: ws).length ∧ t ≤ nb ∧ LiveWord mask target k t S ∧ ∀ u ∈ S, u ∈ roots := by
      have next : ∀ v ∈ w :: roots, q19b mask v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact qio all (Or.inr gm)
        · exact all _ hv
      obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
      have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
      obtain ⟨k', S', hk', hl, hsub⟩ := qer live (q4o all gm) available
      exact ⟨k', t, S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
    cases nb with
    | zero =>
      exact stepMono builds.1 builds.2 (Nat.le_refl 0)
    | succ nb =>
      rcases builds with ⟨gm, tl⟩ | ⟨gn, tl⟩
      · exact stepMono gm tl (Nat.le_refl _)
      · have next : ∀ v ∈ w :: roots, q19b mask v := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact qio all (Or.inl gn)
          · exact all _ hv
        obtain ⟨k, t, S, hk, ht', live, sub⟩ := ih next tl ht ((ht.resolve_left p.1).resolve_left p.2)
        have available : ∀ v ∈ S, v ∈ roots ++ [w] := fun v h => by simpa [or_comm] using sub v h
        obtain ⟨k', t', S', hk', htn, hl, hsub⟩ := qgt live (q6q gn) available
        exact ⟨k', t', S', by simp only [List.length_cons]; omega, by omega, hl, hsub⟩
theorem q9e {x w : Nat} {ws : List Nat} :
    x ∈ qjg w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [qjg]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: qjg w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem q6s {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (qjg w ws).Nodup := by
  induction ws with
  | nil => simp [qjg]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: qjg w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [q9e, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem qbr (w : Nat) (ws : List Nat) :
    (qjg w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [q9e]
theorem qfb {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
theorem q70 {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    qpw a b op keep % 4 = keep ∧
    qpw a b op keep / 4 % 3 = op ∧
    qpw a b op keep / (4 * 3 * 64) = a ∧
    qpw a b op keep / (4 * 3) % 64 = b := by
  unfold qpw
  omega
def qrv (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w
theorem ql6 {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (qrv save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem qhy (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ qrv save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem q13r {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (qrv (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [qrv, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [qrv, hw, qfb nd, eq]
theorem qgh {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (qrv (decide (b ∈ U)) b (qrv (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := q13r nd eq
  rw [x] at h
  exact q13r (ql6 nd _ _) h
theorem q112 {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem qji {mask fuel remNot a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hr : remNot ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : qkh mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    qkf mask (qpw a a 2 keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot - 1, qjg (mask ^^^ x) (qrv (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := q70 (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [qkf, ke, op, aa, bb, hx]
  simp [hf, hr, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, qrv]
theorem qhh {mask fuel remNot a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : qkh mask (qzl d x y)) (fresh : qzl d x y ∉ ws) :
    qkf mask (qpw a b (if d then 1 else 0) keep) (fuel, remNot, ws, history) =
      some (fuel - 1, remNot, qjg (qzl d x y)
        (qrv (keep.testBit 1) y (qrv (keep.testBit 0) x ws)),
        (qzl d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := q70 (a := a) hb64 oh hk
  simp only [qkf, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, qrv, qzl, qkh]
def qip (mask : Nat) (target : Nat)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.2.1.Nodup ∧ ∃ k, k ≤ state.1 ∧ LiveWord mask target k state.2.1 state.2.2.1.toFinset
def qqw (mask : Nat) (state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.2.1.length ∧
    ((a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    qkf mask (qpw a b op keep) state = some child
theorem qcy {mask fuel u k : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k u (insert (mask ^^^ x) U)) :
    ∃ child, qqw mask (fuel, u + 1, ws, history) child ∧ qip mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := q112 xm
  have p := q7q tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by unfold keep; cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := qrv save x ws
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, u, qjg (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, Nat.succ_ne_zero u, keepLt⟩, ?_⟩, ?_⟩
  · have eq := qji (fuel := fuel) (remNot := u + 1) (history := history) ha (by omega)
      (by omega) (Nat.succ_ne_zero u) keepLt hx p fn
    rw [keepBit] at eq
    simpa [child] using eq
  · refine ⟨q6s (ql6 nd save x) (fun h => fn (qhy save x ws _ h)),
      k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k u (qjg (mask ^^^ x) rest).toFinset
    rw [qbr, q13r nd he]
    exact tail
theorem q80 {mask fuel remNot k : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : qzl d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k remNot (insert (qzl d x y) U)) :
    ∃ child, qqw mask (fuel, remNot, ws, history) child ∧ qip mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := q112 xm
  have hy : ws.getD b 0 = y := q112 ym
  let v := qzl d x y
  have p := q7q tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep; cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := qrv saveY y (qrv saveX x ws)
  let child : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
    (fuel - 1, remNot, qjg v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := qhh (fuel := fuel) (remNot := remNot) (history := history) d hab hb (by omega)
      (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨q6s (ql6 (ql6 nd saveX x) saveY y)
      (fun h => fn (qhy saveX x ws _ (qhy saveY y _ _ h))), k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k remNot (qjg v rest).toFinset
    rw [qbr, qgh nd xy he]
    exact tail
theorem qfa {mask : Nat} {target : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.2.1.length ≤ 64) (h : qip mask target state) :
    (state.2.1 = 0 ∧ target ∈ state.2.2.1) ∨
      ∃ child, qqw mask state child ∧ qip mask target child := by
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
    · exact qcy nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← q112 xm, same, q112 ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact q80 nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : qzl d y x ∉ insert y (insert x U) := by
        rw [qg7 d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k remNot (insert (qzl d y x) U) := by
        rw [qg7 d y x]; exact tail
      exact q80 nd width cap eq' xy.symm (by omega) fresh' tail'
theorem q6m (base : List Nat) (token : Nat) : (ql1 base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then ql1 ws (token >>> 1)
      else w :: ql1 ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem qo1 (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (ql1 base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [ql1]⟩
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
    · change (if code &&& 1 == 0 then ql1 ws (code >>> 1)
        else w :: ql1 ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem qim {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : qy4 i j mask)
    (all : ∀ w ∈ S, qy4 i j w) : qy4 i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [qy4, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [qy4, qzl, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem q89 {i : Nat} (mt : q19b mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def qr4 (rows : Nat) : Nat := 2 ^ rows - 1
theorem q18l (v : BitVec rows) : (~~~v).toNat = qr4 rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem q8z (bank : List (BitVec rows)) (i : Nat) :
    qac (qr4 rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def qi5 (m g : Nat) : Nat → Nat → Finset Nat → Prop
  | 0, _, s => g ∈ s
  | n + 1, 0, s => qi5 m g n 0 s ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qi5 m g n 0 (insert (qzl d a b) s))
  | n + 1, t + 1, s => qi5 m g n (t + 1) s ∨
      (∃ a ∈ s, qi5 m g n t (insert (m ^^^ a) s)) ∨
      (∃ a ∈ s, ∃ b ∈ s, ∃ d, qi5 m g n (t + 1) (insert (qzl d a b) s))
theorem qgq {m g : Nat} {n t : Nat} {s q : Finset Nat} (sub : s ⊆ q)
    (h : qi5 m g n t s) : qi5 m g n t q := by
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
theorem q9a {m g : Nat} {n t1 t2 : Nat} {s : Finset Nat} (hle : t1 ≤ t2)
    (h : qi5 m g n t1 s) : qi5 m g n t2 s := by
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
abbrev qjr (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m
def q14l (m : Nat) (s : Finset Nat) := s.filter (qjr m)
def qdo (m : Nat) (s : Finset Nat) := s.image fun w => w &&& m
theorem q19w {m a : Nat} {s : Finset Nat} (ha : a ∉ s) :
    (q14l m (insert a s)).card = (q14l m s).card + (if qjr m a then 1 else 0) := by
  by_cases f : qjr m a <;> simp [q14l, Finset.filter_insert, f, ha]
theorem q19y (m a : Nat) (s : Finset Nat) :
    (q14l m (insert a s)).card ≤ (q14l m s).card + (if qjr m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [q19w old]
theorem q19u (m a : Nat) (s : Finset Nat) :
    qdo m (insert a s) = insert (a &&& m) (qdo m s) := Finset.image_insert ..
theorem q195 {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem qlw (m a b : Nat) (d : Bool) :
    qzl d a b &&& m = qzl d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [qzl, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem q19t {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    qjr m (mask ^^^ a) ↔ qjr m a := by
  unfold qjr
  rw [q195 sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
theorem q19h {m a b : Nat} {d : Bool} (ha : qjr m a) (hb : qjr m b) :
    qjr m (qzl d a b) := by
  unfold qjr at *
  rw [qlw]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [qzl, ha, hb]
theorem ql2 {m a b : Nat} {d : Bool} (h : qjr m a ∨ qjr m b) :
    qzl d a b &&& m = 0 ∨ qzl d a b &&& m = m ∨
      qzl d a b &&& m = a &&& m ∨ qzl d a b &&& m = b &&& m := by
  rw [qlw]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := qew m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha | ha) | (hb | hb) <;> cases d <;>
    simp [qzl, *, top1, top2, right1, right2]
def q7h (m : Nat) (s : Finset Nat) := insert 0 (insert m (qdo m s))
theorem qfq {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat)
    (submask : mask &&& m = m) (properGoal : ¬ qjr m goal) :
    ∃ n, n + (q14l m s).card ≤ k ∧ qi5 m (goal &&& m) n t (q7h m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0, ?_, ?_⟩
    · simp only [q14l, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ q7h m {goal}
      simp [q7h, qdo]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n, cap, built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [q19w nn] at cap
    have card := q19y m a u
    have old : a &&& m ∈ q7h m (insert a u) := by simp [q7h, q19u]
    by_cases f : qjr m a
    · have ff := (q19t submask a).mpr f
      simp only [f, ff, ite_true] at cap card
      refine ⟨n, by omega, q9a (Nat.le_succ t) (qgq ?_ built)⟩
      intro w hw
      simp only [q7h, q19u, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (q19t submask a).mp f
      simp only [f, nf, ite_false] at cap card
      refine ⟨n + 1, by omega, Or.inr (Or.inl ⟨_, old, qgq ?_ built⟩)⟩
      intro w hw
      simp only [q7h, q19u, Finset.mem_insert] at hw ⊢
      rw [q195 submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := qzl d a b
    obtain ⟨n, cap, built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (q14l m (insert v u)).card ≤ k at cap
    rw [q19w nn] at cap
    have ca := q19y m a (insert b u)
    have cb := q19y m b u
    by_cases simple : qjr m a ∨ qjr m b
    · have budget : n + (q14l m (insert a (insert b u))).card ≤ k + 1 := by
        by_cases fa : qjr m a <;> by_cases fb : qjr m b <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | have vf : qjr m v := q19h fa fb; simp only [vf, ite_true] at cap; omega | omega | tauto
      refine ⟨n, budget, qgq ?_ built⟩
      intro w hw
      simp only [q7h, q19u, Finset.mem_insert] at hw ⊢
      rcases hw with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := ql2 (d := d) simple
        tauto
      · tauto
    · have fa : ¬qjr m a := fun h => simple (Or.inl h)
      have fb : ¬qjr m b := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have ha : a &&& m ∈ q7h m (insert a (insert b u)) := by simp [q7h, q19u]
      have hb : b &&& m ∈ q7h m (insert a (insert b u)) := by simp [q7h, q19u]
      have sub : q7h m (insert v u) ⊆ insert (qzl d (a &&& m) (b &&& m))
          (q7h m (insert a (insert b u))) := by
        intro w hw
        simp only [q7h, q19u, Finset.mem_insert] at hw ⊢
        rw [qlw] at hw
        tauto
      refine ⟨n + 1, by omega, ?_⟩
      cases t with
      | zero => exact Or.inr ⟨a &&& m, ha, b &&& m, hb, d, qgq sub built⟩
      | succ t => exact Or.inr (Or.inr ⟨a &&& m, ha, b &&& m, hb, d, qgq sub built⟩)
theorem q78 {mask : Nat} {bank : List Nat} {v : Nat} :
    qig mask bank v = true ↔ qac mask bank v := by
  simp [qig, qac, or_assoc]
theorem q6 {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : q7o mask bank v a b = true) : qfr mask bank v := by
  simp only [q7o, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, q78] at h
  exact ⟨a, b, h.1.1, h.1.2, h.2⟩
theorem qb {mask : Nat} {bank : List Nat} {v a : Nat}
    (h : qb3 mask bank v a = true) : qhd mask bank v := by
  simp only [qb3, Bool.and_eq_true, beq_iff_eq, q78] at h
  exact ⟨a, h.1, h.2⟩
theorem q4 (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) :
    let r := q7p mask needed recipes bank
    qga mask bank r.2 r.1 := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change
      (let v := w &&& mask
       let res :=
         if needed.contains v && !qig mask bank v then
           if q7o mask bank v (a &&& mask) (b &&& mask) then
             let r := q7p mask needed recipes (v :: bank)
             (v :: r.1, r.2)
           else if qb3 mask bank v (a &&& mask) then
             let r := q7p mask needed recipes (v :: bank)
             (v :: r.1, r.2 + 1)
           else q7p mask needed recipes bank
         else q7p mask needed recipes bank
       qga mask bank res.2 res.1)
    dsimp only
    split
    · split
      · rename_i _ hm
        have htl := ih ((w &&& mask) :: bank)
        have hgm := q6 hm
        dsimp only at htl ⊢
        cases hr : (q7p mask needed recipes ((w &&& mask) :: bank)).2 with
        | zero => rw [hr] at htl; exact ⟨hgm, htl⟩
        | succ n => rw [hr] at htl; exact Or.inl ⟨hgm, htl⟩
      · split
        · rename_i _ _ hn
          exact Or.inr ⟨qb hn, ih ((w &&& mask) :: bank)⟩
        · exact ih bank
    · exact ih bank
theorem qa4 (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    qob mask words = (q14l mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : qv1 mask w = true ↔ qjr mask w := by
      simp [qv1, qjr]
    change (if qv1 mask w then qob mask ws + 1 else qob mask ws) = _
    rw [List.toFinset_cons, q19w fresh, ih nd.2]
    by_cases h : qjr mask w
    · simp [h, bool.mpr h]
    · have no : qv1 mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
theorem qbv {mask nb1 nb2 : Nat} {roots first second : List Nat}
    (left : qga mask roots nb1 first)
    (right : qga mask (first ++ roots) nb2 second) :
    qga mask roots (nb1 + nb2) (first ++ second) := by
  have permWeak {nb : Nat} {bank other vals : List Nat} (perm : bank.Perm other)
      (h : qga mask bank nb vals) : qga mask other nb vals :=
    qaz (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h
  induction first generalizing roots nb1 with
  | nil => exact q6a (Nat.le_add_left nb2 nb1) right
  | cons w ws ih =>
    have right' : qga mask (ws ++ w :: roots) nb2 second :=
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
theorem q6z {mask goal n t : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : qi5 mask goal n t pool) (supply : ∀ w ∈ pool, qac mask bank w) :
    ∃ values, values.length ≤ n ∧ qga mask bank t values ∧
      qac mask (values ++ bank) goal := by
  induction n generalizing t pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have addMono {w : Nat} (g : qfr mask bank w)
        (tail : qi5 mask goal n t (insert w pool)) :
        ∃ values, values.length ≤ n + 1 ∧ qga mask bank t values ∧
          qac mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, qac mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact q6w (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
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
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [qzl]⟩ h
    | succ t =>
      rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
      · obtain ⟨values, cap, build, hit⟩ := ih h supply
        exact ⟨values, by omega, build, hit⟩
      · have growing : ∀ v ∈ insert (mask ^^^ a) pool, qac mask ((mask ^^^ a) :: bank) v := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inr (Or.inr List.mem_cons_self)
          · exact q6w (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
        obtain ⟨values, budget, build, hit⟩ := ih h growing
        refine ⟨(mask ^^^ a) :: values, by simp only [List.length_cons]; omega,
          Or.inr ⟨⟨a, supply a ha, rfl⟩, build⟩, ?_⟩
        rcases hit with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
      · exact addMono ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [qzl]⟩ h
theorem q2e {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {bound : (Nat × Nat × List Nat × Nat × Nat)}
    (known : q19d bound.1 bound.2.1 bound.2.2.1 bound.2.2.2.2 bound.2.2.2.1)
    (submask : mask &&& bound.2.1 = bound.2.1)
    (viable : qip mask target state) :
    qg0 target state bound = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k remNot ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let r := q7p cut (qdc cut stock ws history) history.reverse stock
  change (decide (remNot ≤ boundNb) && (target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - qob cut ws < minimum then
      if (qgr cut stock ws).length + (fuel - qob cut ws) < minimum then
        if (qdc cut stock ws history).length + (fuel - qob cut ws) < minimum then
          decide (r.2 + remNot ≤ boundNb) &&
            decide (r.1.length + (fuel - qob cut ws) < minimum) &&
            ws.all (fun w => qig cut (r.1 ++ stock) (w &&& cut))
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
  have pn : ¬qjr cut target := by simpa [qjr, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := qfq live cut submask pn
  rw [← qa4 cut nd] at hn
  change n + qob cut ws ≤ k at hn
  have supply : ∀ w ∈ q7h cut ws.toFinset, qac cut (r.1 ++ stock) w := by
    intro w hw
    simp only [q7h, qdo, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact q78.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := q6z build supply
  have rBuilt : qga cut stock r.2 r.1 := q4 cut _ history.reverse stock
  have both := q6a notFit (qbv rBuilt built)
  have hit : qac cut ((r.1 ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact q6w (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (r.1 ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem q21 {bounds : List (Nat × Nat × List Nat × Nat × Nat)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (known : q19l bounds) (submask : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (viable : qip mask target state) :
    qf8 target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (qg0 target state bound || qf8 target bounds state) = false
    rw [q2e (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
def qgk (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem qmo (f : (Fin rows → Bool)) (i : Fin rows) :
    (qgk f).getLsbD i.val = f i := by
  simp only [qgk, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem qkn (a b : (Fin rows → Bool)) :
    qgk (fun i => a i && b i) = qgk a &&& qgk b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, qmo a ⟨i, hi⟩, qmo b ⟨i, hi⟩, qmo _ ⟨i, hi⟩]
theorem qug (a b : (Fin rows → Bool)) :
    qgk (fun i => a i || b i) = qgk a ||| qgk b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, qmo a ⟨i, hi⟩, qmo b ⟨i, hi⟩, qmo _ ⟨i, hi⟩]
def qkp (f : (Fin rows → Bool)) : Nat := (qgk f).toNat
def q14c (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  qkp fun i => word.testBit (sourceIndex i).val
theorem qls : qkp (fun _ : Fin rows => false) = 0 := by
  have eq : qgk (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [qmo _ ⟨i, hi⟩]
    simp
  simp [qkp, eq]
theorem qgp (sourceIndex : Fin rows → Fin rows) : q14c sourceIndex 0 = 0 := by
  simpa [q14c] using (qls (rows := rows))
theorem qjc (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q14c sourceIndex (a &&& b) = q14c sourceIndex a &&& q14c sourceIndex b := by
  simp only [q14c, Nat.testBit_and, qkp, qkn, BitVec.toNat_and]
theorem qol (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q14c sourceIndex (a ||| b) = q14c sourceIndex a ||| q14c sourceIndex b := by
  simp only [q14c, Nat.testBit_or, qkp, qug, BitVec.toNat_or]
theorem qk9 (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q14c sourceIndex (a ^^^ b) = q14c sourceIndex a ^^^ q14c sourceIndex b := by
  have eq : qgk (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      qgk (fun i => a.testBit (sourceIndex i).val) ^^^
      qgk (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, qmo _ ⟨i, hi⟩, qmo _ ⟨i, hi⟩, qmo _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [q14c, qkp, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem q7 (sourceIndex : Fin rows → Fin rows)
    {nb oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : q19d nb oldMask bank src minimum)
    (masks : q14c sourceIndex newMask = oldMask)
    (goal : q14c sourceIndex dst = src)
    (supply : ∀ w ∈ roots, qac oldMask bank (q14c sourceIndex w)) :
    q19d nb newMask roots dst minimum := by
  apply ql9 (q14c sourceIndex) (qgp sourceIndex) masks
    (fun w => by rw [qk9, masks]) (qjc sourceIndex) (qol sourceIndex) supply
  rwa [goal]
theorem qk0 (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (q14c sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  qmo _ i
theorem q8g (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (q14c sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (qgk _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem qia (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : q19b (qr4 rows) a) (bb : q19b (qr4 rows) b)
    (eq : q14c sourceIndex a = q14c sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [qk0, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, qr4, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
theorem qzg (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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
theorem q19j (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q19m (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q19r (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q19s (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
def qht (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem qka {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : qht goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := qzl op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (qg5 tail).2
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
    · exact qzg goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q19j a b e i h1 h2 h3) (fun e i h1 h2 h3 => q19m a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact qzg goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q19r a b e i h1 h2 h3) (fun e i h1 h2 h3 => q19s a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)
theorem qg6 {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
        · exact ⟨a, Finset.mem_insert_self .., q19j a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q19m a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., q19r a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q19s a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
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
def qh1 (w : (Nat × Nat × Nat)) : Nat := w.1
def qkd (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
def q7y (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w, p, n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p && !w.testBit n) &&
    stock.all (fun x => x == w || !x.testBit p || x.testBit n)
theorem q1h {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : qkd mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    qh1 entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [qkd, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp, mn⟩, tp⟩, tn⟩, unequal⟩, rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, qy4 p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [qh1, e] using hx)
    simpa [hw, qy4] using h
  have agree := qim live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [qy4, tp, falseBit] at agree
theorem q1 {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : q7y mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    qh1 entry ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [q7y, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨_, _⟩, tp⟩, tn⟩, _⟩, rest⟩ := ok
  have falseBit : target.testBit n = false := by simpa using tn
  obtain ⟨u, hu, up, un⟩ := qg6 live tp falseBit
  have h := List.all_eq_true.mp rest u (sub u hu)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', up, un] at h
  rcases h with (rfl | h) | h
  · exact hu
  · simp at h
  · simp at h
theorem q3 {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k : Nat}
    (ok : witnesses.all (q7y mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k 0 S) :
    (witnesses.map qh1).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact q1 (List.all_eq_true.mp ok entry mem) sub live
theorem q8 {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : qkh mask target)
    (masked : ∀ w ∈ stock, q19b mask w)
    (ok : witnesses.all (q7y mask target stock) = true)
    (bound : minimum ≤ (witnesses.map qh1).toFinset.card - 1) :
    q19d 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q5c masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have card := Finset.card_le_card (q3 ok sub live)
  have size := (qg5 live).2
  omega
theorem q1y {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : qkh mask target)
    (masked : ∀ w ∈ stock, q19b mask w)
    (ok : witnesses.all (q7y mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : qkh cut (target &&& cut))
    (supplies : ∀ w ∈ stock, qac cut cutStock (w &&& cut))
    (known : q19d 0 cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (q14l cut (witnesses.map qh1).toFinset).card) :
    q19d 0 mask stock target minimum := by
  intro values build hit
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q5c masked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  have subW := q3 ok sub live
  have subFlat : q14l cut (witnesses.map qh1).toFinset ⊆ q14l cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬qjr cut target := by simpa [qjr, qkh] using cutProper
  obtain ⟨n, budget, built⟩ := qfq live cut submask pf
  have starts : ∀ w ∈ q7h cut S, qac cut cutStock w := by
    intro w hw
    simp only [q7h, qdo, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys, len, built', out⟩ := q6z built starts
  have lower := known ys built' out
  omega
def q72 (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
def q12w (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ q14c select mask = mask ∧ q14c select goal = goal
def q15x (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def qp0 (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem qd0 : qp0 (fun _ => 0) := by
  simp [qp0]
theorem qgu {f g : Nat → Nat} (hf : qp0 f) (hg : qp0 g) :
    qp0 (fun w => f w ||| g w) := by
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
theorem qb4 (mask n : Nat) : qp0 (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem q7c (mask n : Nat) : qp0 (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem qao (move : (List (Nat × Nat) × List (Nat × Nat))) : qp0 (q15x move) := by
  obtain ⟨left, right⟩ := move
  unfold q15x
  apply qgu
  · induction left with
    | nil => exact qd0
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qgu (qb4 part count) ih
  · induction right with
    | nil => exact qd0
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qgu (q7c part count) ih
def q15y (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (q15x step w)) move) w
theorem qhm : qp0 id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem qc5 {f g : Nat → Nat} (hf : qp0 f) (hg : qp0 g) :
    qp0 (fun w => f (g w)) := by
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
theorem qct (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : qp0 (q15y move) := by
  induction move with
  | nil => exact qhm
  | cons op ops ih =>
    change qp0 (fun w => q15y ops (q15x op w))
    exact qc5 ih (qao op)
theorem qa7 (select : Fin rows → Fin rows) : qp0 (q14c select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (q14c select w).testBit ii.val = true ↔ _
    rw [qk0]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (q14c select (2 ^ (select ii).val)).testBit ii.val = true
      rw [qk0, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (q14c select (2^j)).testBit ii.val = true at bit
      rw [qk0, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [q8g _ _ _ (Nat.le_of_not_gt inside)]
    simp [q8g _ _ _ (Nat.le_of_not_gt inside)]
theorem qz {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : q19b (qr4 rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q15y move (2 ^ i.val) = q14c select (2 ^ i.val))
    {w : Nat} (masked : q19b mask w) : q15y move w = q14c select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [qct, qa7]
  have source {j : Nat} (bit : w.testBit j = true) :
      q15y move (2^j) = q14c select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, qr4, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem qey {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      q14c select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (q14c select (2 ^ j.val)).testBit pos.val = _
    rw [qk0, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [q8g _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem q64 {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : q19b (qr4 rows) mask)
    (gm : q19b mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q15y move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : q15y move mask = mask) (sameGoal : q15y move goal = goal) :
    q12w mask goal select ∧ ∀ w, q19b mask w → q15y move w = q14c select w := by
  have agree {w : Nat} (hw : q19b mask w) : q15y move w = q14c select w :=
    qz bm (fun i h => (basis i h).trans (qey left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [q19b])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem qhr {mask w : Nat} (bm : q19b (qr4 rows) mask)
    (bw : q19b mask w) : q19b (qr4 rows) w := by
  unfold q19b at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem q6j {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : q12w mask goal select) (maskBounds : q19b (qr4 rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, q19b mask w) :
    LiveWord mask goal k t (S.image (q14c select)) := by
  let f := q14c select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : q19b mask a) (mb : q19b mask b) :
      f a = f b → a = b :=
    qia select auto.1 (qhr maskBounds ma) (qhr maskBounds mb)
  have proper {a : Nat} (ma : q19b mask a) (ha : qkh mask a) :
      qkh mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [q19b]) (eq.trans (qgp select).symm)),
      fun eq => ha.2 (inj ma (by simp [q19b]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : q19b mask v)
      (ms : ∀ w ∈ S, q19b mask w) : f v ∉ S.image f := by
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
    have mv : q19b mask v := by
      apply qio (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, q19b mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change q14c select (mask ^^^ a) = _
      rw [qk9, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := qzl op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : q19b mask v := by
      apply qio (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, qzl]⟩
    have hnew : ∀ w ∈ insert v U, q19b mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = qzl op (f a) (f b) := by
      cases op
      · exact qjc ..
      · exact qol ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht
def qdq (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => qjg (q15y m w) next) ws
theorem qjd {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, q15y m w = q14c select w) :
    (qdq m ws).toFinset = ws.toFinset.image (q14c select) := by
  induction ws with
  | nil => simp [qdq]
  | cons w ws ih =>
    change (qjg (q15y m w) (qdq m ws)).toFinset = _
    rw [qbr, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def qwc (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0
def qlo (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows
theorem qdv (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (qlo w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (qlo w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]
def qm7 (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := qlo w chart.val
def q174 (mask goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, mask.testBit (qwc chart i.val) = true ∧ goal.testBit (qwc chart i.val) = true) ∧
  (∀ i : Fin 12, mask.testBit (qwc chart (12 + i.val)) = true ∧ goal.testBit (qwc chart (12 + i.val)) = false)
def qi6 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (q174 mask goal c) (by unfold q174; infer_instance)
theorem qe8 {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : qi6 mask goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    q174 mask goal c := by
  subst chart
  unfold q174
  exact of_decide_eq_true ok
theorem qfx (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (qm7 chart w).testBit i = w.testBit (qwc chart i) := by
  exact qdv w chart.val i (by rw [chart.property]; exact hi)
theorem qd9 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q174 mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (qwc chart i) = true := (ok.1 ⟨i, hi⟩).1
theorem qs1 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q174 mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (qwc chart i) = true := (ok.1 ⟨i, hi⟩).2
theorem qdf {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q174 mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (qwc chart (12 + i)) = true := (ok.2 ⟨i, hi⟩).1
theorem qrr {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : q174 mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (qwc chart (12 + i)) = false := (ok.2 ⟨i, hi⟩).2
theorem q76 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : q174 mask goal chart) (nd : ws.Nodup) (kw : qht goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (qm7 chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (qwc chart p) (qwc chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (qm7 chart w))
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
      exact (rectangle _ _ _ _ (qs1 ok hp) (qs1 ok hp') (qrr ok hn)
        (qrr ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (qs1 ok (show q / 12 < 12 by omega))
        (qrr ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (qs1 ok hp) (qrr ok hn)).2
      change (label (q / 12) (q % 12)).testBit (qwc chart (q / 12)) = true ∧
        (label (q / 12) (q % 12)).testBit (qwc chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (qm7 chart w) (q / 12) (q % 12) hp hn
        ((qfx chart w (by omega)).trans h.1)
        ((qfx chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw
theorem qj0 {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : q174 mask goal chart) (tight : ws.length = fuel + 1)
    (viable : qip mask goal (fuel, 0, ws, [])) : PackedRect.rectOK1 (ws.map (qm7 chart)) = true := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qg5 live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 0 ≤ k + 1 at card
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  exact q76 ok nd (qka live hk)
def qj9 (mask : Nat) (sign : Nat → Bool) (w : Nat) : Nat :=
  if sign w then mask ^^^ w else w
def q10 (mask goal : Nat) (ws : Finset Nat) (sign : Nat → Bool) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ ws ∧ (qj9 mask sign (f e i)).testBit e = true ∧
        (qj9 mask sign (f e i)).testBit i = false) ∧
    (∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
theorem q7z (mask goal : Nat) (D D' : Finset Nat) (sign sign' : Nat → Bool)
    (u v w : Nat) (c : Nat → Nat → Bool) (f : Nat → Nat → Nat)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D ∧ sign x = sign' x)
    (hf : ∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ D' ∧ (qj9 mask sign' (f e i)).testBit e = true ∧
        (qj9 mask sign' (f e i)).testBit i = false)
    (hr : ∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qj9 mask sign' w).testBit e = true → (qj9 mask sign' w).testBit i = false →
      c e i = true → (qj9 mask sign u).testBit e = true ∧ (qj9 mask sign u).testBit i = false)
    (hcv : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (qj9 mask sign' w).testBit e = true → (qj9 mask sign' w).testBit i = false →
      c e i = false → (qj9 mask sign v).testBit e = true ∧ (qj9 mask sign v).testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    q10 mask goal D sign := by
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
      exact ⟨hmem, by simpa [qj9, hsg] using h2, by simpa [qj9, hsg] using h3⟩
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
theorem q134 (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hai : a.testBit i <;> cases hbi : b.testBit i <;> simp_all
theorem qzs (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q18y (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> simp_all
theorem q18w (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all
theorem q42 {mask goal : Nat} {k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (tight : S.card + t = k + 1) :
    ∃ sign : Nat → Bool, q10 mask goal S sign := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, _⟩ := live
    refine ⟨fun _ => false, fun _ _ => goal, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    intro e i _ he _ hi
    exact ⟨by simp, by simpa [qj9] using he, by simpa [qj9] using hi⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, rfl, rfl, pa, fresh, tail⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · let v := mask ^^^ a
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have tailSize := (qg5 tail).2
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
          (qj9 mask sign a).testBit r = (qj9 mask sign' v).testBit r := by
        simp only [qj9, sign, ite_true, v]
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
            by simpa [qj9, sign, hne] using h2,
            by simpa [qj9, sign, hne] using h3⟩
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
    · let v := qzl op a b
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have vB : v ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
      have tailSize := (qg5 tail).2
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
        have hwa : qj9 mask sign a = a := by simp [qj9, hsa, hs]
        have hwb : qj9 mask sign b = b := by simp [qj9, hsb, hs]
        have hwv : qj9 mask sign' v = qzl op a b := by simp [qj9, s, hs, v]
        cases op
        · exact q7z mask goal _ _ sign sign' a b v (fun _ i => !(a.testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q19j a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q19m a b e i h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
        · exact q7z mask goal _ _ sign sign' a b v (fun e _ => a.testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q19r a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q19s a b e i h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
      | true =>
        have hwa : qj9 mask sign a = mask ^^^ a := by simp [qj9, hsa, hs]
        have hwb : qj9 mask sign b = mask ^^^ b := by simp [qj9, hsb, hs]
        have hwv : qj9 mask sign' v = mask ^^^ qzl op a b := by simp [qj9, s, hs, v]
        cases op
        · exact q7z mask goal _ _ sign sign' a b v (fun e _ => (mask ^^^ a).testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q134 mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact qzs mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
        · exact q7z mask goal _ _ sign sign' a b v (fun _ i => !((mask ^^^ a).testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact q18y mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact q18w mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
theorem q2 {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    {ws : List Nat} {sign : Nat → Bool}
    (ok : q174 mask goal chart) (nd : ws.Nodup) (kw : q10 mask goal ws.toFinset sign) :
    PackedRect.avOK1Cov (ws.map (fun w => PackedRect.rectW (qm7 chart (qj9 mask sign w)))) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (qwc chart p) (qwc chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (qm7 chart (qj9 mask sign w)))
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
      exact (rectangle _ _ _ _ (qd9 ok hp) (qs1 ok hp) (qd9 ok hp') (qs1 ok hp')
        (qdf ok hn) (qrr ok hn) (qdf ok hn') (qrr ok hn')
        (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt q (by decide)
      have member := (good _ _ (qd9 ok hp) (qs1 ok hp) (qdf ok hn) (qrr ok hn)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (qd9 ok hp) (qs1 ok hp) (qdf ok hn) (qrr ok hn)).2
      change (qj9 mask sign (label (q / 12) (q % 12))).testBit (qwc chart (q / 12)) = true ∧
        (qj9 mask sign (label (q / 12) (q % 12))).testBit (qwc chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (qm7 chart (qj9 mask sign w)) (q / 12) (q % 12) hp hn
        ((qfx chart _ (by omega)).trans h.1)
        ((qfx chart _ (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1Cov_sound partition
  simpa only [List.map_map, Function.comp_def, part] using hw
def qe7 {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem q7r {α : Type} (word : Nat) (cont : Nat → α) :
    qe7 word cont = cont word := by cases word <;> rfl
def qbp (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => qe7 w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem q6i (words : List Nat) (cont : List Nat → Bool) :
    qbp words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change qe7 w (fun v => qbp ws (fun rest => cont (v :: rest))) = _
    rw [q7r, ih]
def q75 (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) : Bool :=
  let (boundNb, mask, stock, lower, goal) := bound
  let (fuel, remNot, ws, history) := state
  (remNot ≤ boundNb) && (target &&& mask) == goal && goal != 0 && goal != mask &&
    qe7 (fuel - qob mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        qbp (qgr mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            qbp (qcc mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                let r := q7p mask needed history.reverse stock
                qbp r.1 (fun replay =>
                  decide (r.2 + remNot ≤ boundNb) && decide (replay.length + remaining < lower) &&
                    ws.all (fun w => qig mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)
theorem q26 (target : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (bound : (Nat × Nat × List Nat × Nat × Nat)) :
    q75 target state bound = qg0 target state bound := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨boundNb, mask, stock, lower, goal⟩ := bound
  simp [q75, qg0, q6i, q7r, Nat.blt_eq]
def q6n (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => q75 target state bound || later) bounds
theorem qh (target : Nat) (bounds : List (Nat × Nat × List Nat × Nat × Nat))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    q6n target bounds state = qf8 target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (q75 target state bound || q6n target bounds state) =
      (qg0 target state bound || qf8 target bounds state)
    rw [q26, ih]
def q8w (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (qh1 entry))
def qri (mask : Nat) (stock : List Nat) (fuel remNot : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (qpa stock fuel remNot token) else none
      else (previous (parent - 1)).bind (qkf mask token)) (fuel + 1)) i
def q19k (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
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
               | some m => saved.2.2.1 == qdq m state.2.2.1
def qei (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      qe7 (p &&& w) (fun up =>
        qe7 (n &&& w) (fun down =>
          rest up down &&
            qe7 (p ^^^ up) (fun offP =>
              qe7 (if directed then n else n ^^^ down) (rest offP))))) ws
theorem qjx {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem q11 {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : qei directed ws positive negative = false) :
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
      qe7 (positive &&& w) (fun up =>
        qe7 (negative &&& w) (fun down =>
          qei directed ws up down &&
            qe7 (positive ^^^ up) (fun offP =>
              qe7 (if directed then negative else negative ^^^ down)
                (qei directed ws offP))))) = false at fail
    simp only [q7r, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p, n, hp, hn, agree⟩ := ih off
      have hp' := qjx hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply qjx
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
theorem q4y {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : q19b mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    qei directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : qei directed ws goal (mask ^^^ goal) = false := by
    cases h : qei directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, agree⟩ := q11 openPair
  have pm := q89 goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => q89 goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := qim live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode, qy4] using agree w (List.mem_toFinset.mp hw))
    simp [qy4, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w, hw, a, b⟩ := qg6 live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same
def qkj (ws : List Nat) : Nat → Nat → (Nat × Nat) :=
  List.rec
    (fun p n => if Nat.beq p 0 || Nat.beq n 0 then (0, 0) else (p, n))
    (fun w _ rest p n =>
      if Nat.beq p 0 || Nat.beq n 0 then (0, 0)
      else
        qe7 (p &&& w) (fun up =>
          qe7 (n &&& w) (fun down =>
            let r1 := rest up down
            qe7 (p ^^^ up) (fun offP =>
              let r2 := rest offP n
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))) ws
theorem q6k {ws : List Nat} {positive negative : Nat} :
    (∀ p, (qkj ws positive negative).1.testBit p = true →
      ∃ n, positive.testBit p = true ∧ negative.testBit n = true ∧
        ∀ w ∈ ws, w.testBit p = true → w.testBit n = true) ∧
    (∀ n, (qkj ws positive negative).2.testBit n = true →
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
        else qe7 (positive &&& w) (fun up =>
          qe7 (negative &&& w) (fun down =>
            let r1 := qkj ws up down
            qe7 (positive ^^^ up) (fun offP =>
              let r2 := qkj ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).1.testBit p = true at hp
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, q7r, Nat.testBit_or, Bool.or_eq_true] at hp
        rcases hp with h1 | h2
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).1 p h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨n, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨n, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).1 p h2
          have hpo := qjx hp'
          refine ⟨n, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hp
    · intro n hn
      change (if Nat.beq positive 0 || Nat.beq negative 0 then (0, 0)
        else qe7 (positive &&& w) (fun up =>
          qe7 (negative &&& w) (fun down =>
            let r1 := qkj ws up down
            qe7 (positive ^^^ up) (fun offP =>
              let r2 := qkj ws offP negative
              (r1.1 ||| r2.1, r1.2 ||| r2.2))))).2.testBit n = true at hn
      cases h0 : (Nat.beq positive 0 || Nat.beq negative 0)
      · simp only [h0, Bool.false_eq_true, ite_false, q7r, Nat.testBit_or, Bool.or_eq_true] at hn
        rcases hn with h1 | h2
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive &&& w) (negative := negative &&& w)).2 n h1
          rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
          refine ⟨p, hp'.1, hn'.1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro _; exact hn'.2
          · exact hall a tl
        · obtain ⟨p, hp', hn', hall⟩ := (ih (positive := positive ^^^ (positive &&& w)) (negative := negative)).2 n h2
          have hpo := qjx hp'
          refine ⟨p, hpo.1, hn', fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | tl
          · intro hwp; simp [hpo.2] at hwp
          · exact hall a tl
      · simp [h0] at hn
theorem q5n {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
        obtain ⟨w, hw, wp, wn⟩ := qg6 tail hp hn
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
          cases op <;> simp only [qzl, Bool.false_eq_true, ite_true, ite_false,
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
              · exact ⟨a, Finset.mem_insert_self .., q19j a b p n wp wn (by simp [ha])⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q19m a b p n wp wn (by cases h' : a.testBit n <;> simp_all)⟩
            · by_cases ha : a.testBit p = true
              · exact ⟨a, Finset.mem_insert_self .., q19r a b p n wp wn ha⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
                  q19s a b p n wp wn (by cases h' : a.testBit p <;> simp_all)⟩
          · exact Or.inl ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU), wp, wn⟩
        · exact Or.inr hneg
theorem qd7 {mask goal : Nat} {ws : List Nat} {k : Nat}
    (goalMask : q19b mask goal) (live : LiveWord mask goal k 1 ws.toFinset) :
    let miss := qkj ws goal (mask ^^^ goal)
    qei true ws miss.2 miss.1 = true := by
  dsimp only
  by_contra fail
  have openPair : qei true ws (qkj ws goal (mask ^^^ goal)).2
      (qkj ws goal (mask ^^^ goal)).1 = false := by
    cases h : qei true ws (qkj ws goal (mask ^^^ goal)).2
        (qkj ws goal (mask ^^^ goal)).1 <;> simp_all
  obtain ⟨n1, p2, hn1, hp2, hfall⟩ := q11 openPair
  obtain ⟨p1, hp1, hmn1, hall1⟩ := (q6k (ws := ws) (positive := goal) (negative := mask ^^^ goal)).2 n1 hn1
  obtain ⟨n2, hp2g, hmn2, hall2⟩ := (q6k (ws := ws) (positive := goal) (negative := mask ^^^ goal)).1 p2 hp2
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => q89 goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have xn1 := negInfo hmn1
  have xn2 := negInfo hmn2
  obtain ⟨h, hmono, hsep⟩ := q5n live
  have hn1_h : h.testBit n1 = true := by
    rcases hsep p1 n1 (q89 goalMask hp1) hp1 xn1.1 xn1.2 with ⟨w, hw, wp, wn⟩ | ⟨_, h1⟩
    · have := hall1 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h1
  have hp2_h : h.testBit p2 = false := by
    rcases hsep p2 n2 (q89 goalMask hp2g) hp2g xn2.1 xn2.2 with ⟨w, hw, wp, wn⟩ | ⟨h0, _⟩
    · have := hall2 w (List.mem_toFinset.mp hw) wp; simp [wn] at this
    · exact h0
  have hcont := hmono n1 p2 (fun w hw => by simpa using hfall w (List.mem_toFinset.mp hw)) hn1_h
  simp [hp2_h] at hcont
def qmw (ws : List Nat) (idx p n seenP seenN : Nat) (acc : Nat × Nat) : Nat × Nat :=
  if Nat.beq p 0 || Nat.beq n 0 then acc
  else match ws with
  | [] => (acc.1 ||| seenP, acc.2 ||| seenN)
  | w :: rest =>
    qe7 (p &&& w) fun p1 =>
      qe7 (n &&& w) fun n1 =>
        qe7 (p ^^^ p1) fun p0 =>
          qe7 (n ^^^ n1) fun n0 =>
            let a1 := qmw rest (idx + 1) p1 n1 seenP seenN acc
            let a2 := qmw rest (idx + 1) p0 n0 seenP seenN a1
            if Nat.beq seenP 0 && Nat.beq seenN 0 then
              let bit := 1 <<< idx
              let a3 := qmw rest (idx + 1) p1 n0 bit 0 a2
              qmw rest (idx + 1) p0 n1 0 bit a3
            else a2
def qa (mask : Nat) (c : { rows : List Nat // rows.length = 24 })
    (fpMask fnMask : Nat) : List Nat → Nat → Nat → (List Nat → Bool) → Bool
  | [], _, _, k => k []
  | w :: rest, idx, ambig, k =>
    if fpMask.testBit idx then
      qe7 (PackedRect.rectW (qm7 c w)) fun rw =>
        qa mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if fnMask.testBit idx then
      qe7 (PackedRect.rectW (qm7 c (mask ^^^ w))) fun rw =>
        qa mask c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if ambig == 0 then false
    else
      qe7 (PackedRect.rectW (qm7 c w)) fun rwP =>
        qe7 (PackedRect.rectW (qm7 c (mask ^^^ w))) fun rwN =>
          qa mask c fpMask fnMask rest (idx + 1) (ambig - 1) (fun tl => k (rwP :: tl) && k (rwN :: tl))
def q86 (mask goal : Nat) (c : { rows : List Nat // rows.length = 24 }) (ws : List Nat) : Bool :=
  let u := qmw ws 0 goal (mask ^^^ goal) 0 0 (0, 0)
  if !Nat.beq (u.1 &&& u.2) 0 then true
  else qa mask c u.1 u.2 ws 0 4 (fun rws => !PackedRect.avOK1Cov rws)
theorem q8o {mask : Nat} {all : List Nat} {sign : Nat → Bool} {f : Nat → Nat → Nat}
    {ws : List Nat} {idx p n seenP seenN : Nat} {acc : Nat × Nat}
    (hDrop : all.drop idx = ws)
    (hAcc : (∀ j, acc.1.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, acc.2.testBit j = true → sign (all.getD j 0) = true))
    (hAct : ∀ p' n', p.testBit p' = true → n.testBit n' = true →
      (seenP = 0 ∧ seenN = 0 →
        f p' n' ∈ ws ∧ mask.testBit p' = true ∧ mask.testBit n' = true ∧
        (qj9 mask sign (f p' n')).testBit p' = true ∧
        (qj9 mask sign (f p' n')).testBit n' = false) ∧
      ((seenP ≠ 0 ∨ seenN ≠ 0) →
        (∀ u ∈ ws, u.testBit p' = u.testBit n') →
        (∀ j, seenP.testBit j = true → sign (all.getD j 0) = false) ∧
        (∀ j, seenN.testBit j = true → sign (all.getD j 0) = true))) :
    (∀ j, (qmw ws idx p n seenP seenN acc).1.testBit j = true → sign (all.getD j 0) = false) ∧
    (∀ j, (qmw ws idx p n seenP seenN acc).2.testBit j = true → sign (all.getD j 0) = true) := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! hall
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i; simp [hall i]
  have sepNe {u : Nat} {p' n' : Nat} (hmp : mask.testBit p' = true) (hmn : mask.testBit n' = true)
      (h1 : (qj9 mask sign u).testBit p' = true)
      (h2 : (qj9 mask sign u).testBit n' = false)
      (heq : u.testBit p' = u.testBit n') : False := by
    cases hs : sign u <;> simp only [qj9, hs, Bool.false_eq_true, ite_false, ite_true,
      Nat.testBit_xor, hmp, hmn, heq] at h1 h2
    · exact Bool.noConfusion (h1.symm.trans h2)
    · exact Bool.noConfusion (h1.symm.trans h2)
  induction ws generalizing idx p n seenP seenN acc with
  | nil =>
    unfold qmw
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
    unfold qmw
    by_cases h0 : (Nat.beq p 0 || Nat.beq n 0) = true
    · simp only [h0, ite_true]; exact hAcc
    · simp only [h0, Bool.false_eq_true, ite_false, q7r]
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
      have hA1 : (∀ j, (qmw rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (qmw rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc).2.testBit j = true →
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
      have hA2 : (∀ j, (qmw rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (qmw rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).1.testBit j = true →
            sign (all.getD j 0) = false) ∧
          (∀ j, (qmw rest (idx + 1) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) seenP seenN
            (qmw rest (idx + 1) (p &&& w) (n &&& w) seenP seenN acc)).2.testBit j = true →
            sign (all.getD j 0) = true) := by
        apply ih hDrop' hA1
        intro p' n' hp' hn'
        have hp0 := qjx hp'
        have hn0 := qjx hn'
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
          have hn0 := qjx hn'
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
                simp only [qj9, hs, ite_true, Nat.testBit_xor, hmp, hp'.2] at h1
                simp at h1
            exact ⟨fun j hj => by rw [bitTest j hj, hwEq]; exact hsw, fun j hj => by simp at hj⟩)
        apply ih hDrop' hA3
        intro p' n' hp' hn'
        have hp0 := qjx hp'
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
              simp only [qj9, hs, Bool.false_eq_true, ite_false] at h1
              rw [hp0.2] at h1; simp at h1
          exact ⟨fun j hj => by simp at hj, fun j hj => by rw [bitTest j hj, hwEq]; exact hsw⟩
      · simp only [hsz, ite_false]
        exact hA2
theorem q0 {mask : Nat} {c : { rows : List Nat // rows.length = 24 }}
    {all xs : List Nat} {idx fpMask fnMask ambig : Nat} {sign : Nat → Bool} {k : List Nat → Bool}
    (hDrop : all.drop idx = xs)
    (hMask : (∀ j, fpMask.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, fnMask.testBit j = true → sign (all.getD j 0) = true))
    (hok : qa mask c fpMask fnMask xs idx ambig k = true) :
    k (xs.map (fun w => PackedRect.rectW (qm7 c (qj9 mask sign w)))) = true := by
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
    unfold qa at hok
    cases hfp : fpMask.testBit idx
    · cases hfn : fnMask.testBit idx
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false] at hok
        cases ambig with
        | zero => simp at hok
        | succ ambig =>
          simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false, q7r] at hok
          have r := ih hDrop' hok
          rcases Bool.and_eq_true_iff.mp r with ⟨rP, rN⟩
          cases hs : sign w
          · simpa [qj9, hs] using rP
          · simpa [qj9, hs] using rN
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false, ite_true, q7r] at hok
        have hs : sign w = true := by rw [← hwEq]; exact hMask.2 idx hfn
        simpa [qj9, hs] using ih hDrop' hok
    · simp only [hfp, ite_true, q7r] at hok
      have hs : sign w = false := by rw [← hwEq]; exact hMask.1 idx hfp
      simpa [qj9, hs] using ih hDrop' hok
theorem q9s {mask goal fuel : Nat} {c : { rows : List Nat // rows.length = 24 }} {ws : List Nat}
    (goalMask : q19b mask goal) (ok : q174 mask goal c) (tight : ws.length = fuel)
    (viable : qip mask goal (fuel, 1, ws, [])) :
    q86 mask goal c ws = false := by
  obtain ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qg5 live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 1 ≤ k + 1 at card
  have hk : ws.toFinset.card + 1 = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  obtain ⟨sign, skw⟩ := q42 live hk
  have rectTrue := q2 ok nd skw
  obtain ⟨f, hf, _⟩ := skw
  apply Bool.eq_false_iff.mpr
  intro hbad
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => q89 goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  have hU := q8o (all := ws) (sign := sign) (f := f) (ws := ws) (idx := 0)
    (p := goal) (n := mask ^^^ goal) (seenP := 0) (seenN := 0) (acc := (0, 0))
    (by simp) ⟨fun j h => by simp at h, fun j h => by simp at h⟩ (fun p' n' hp' hn' => by
      have pm := q89 goalMask hp'
      have nm := negInfo hn'
      have fspec := hf p' n' pm hp' nm.1 nm.2
      exact ⟨fun _ => ⟨List.mem_toFinset.mp fspec.1, pm, nm.1, fspec.2.1, fspec.2.2⟩,
        fun hne _ => False.elim (hne.elim (fun h => h rfl) (fun h => h rfl))⟩)
  unfold q86 at hbad
  dsimp only at hbad
  by_cases hcon : (Nat.beq ((qmw ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
      (qmw ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0) = false
  · have hne : ((qmw ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qmw ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) ≠ 0 := by
      intro hz; simp [hz] at hcon
    have hex : ∃ j, ((qmw ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qmw ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2).testBit j = true := by
      by_contra! hall
      apply hne; apply Nat.eq_of_testBit_eq; intro i; simp [hall i]
    obtain ⟨j, hj⟩ := hex
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact Bool.noConfusion ((hU.1 j hj.1).symm.trans (hU.2 j hj.2))
  · have hzt : Nat.beq ((qmw ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).1 &&&
        (qmw ws 0 goal (mask ^^^ goal) 0 0 (0, 0)).2) 0 = true := by
      cases h : Nat.beq _ 0 <;> simp_all
    simp only [hzt, Bool.not_true, Bool.false_eq_true, ite_false] at hbad
    have contra := q0 (all := ws) (idx := 0) (by simp) hU hbad
    simp [rectTrue] at contra
def qch (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      qe7 tag.1 (fun up => qe7 tag.2 (fun down =>
        next (fun tail => k ((up, down) :: tail))))) tags) use
theorem q6g (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    qch tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a, b⟩ := tag
    change qe7 a (fun up => qe7 b (fun down =>
      qch rest (fun tail => use ((up, down) :: tail)))) = _
    simp only [q7r, ih]
def q20 (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2
def qeb (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))
def qab (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0, 0, 0))
    (fun tag _ more k =>
      qe7 (q20 directed full tag) (fun column =>
        more (fun acc =>
          qe7 (acc.1 ||| column) (fun once =>
            qe7 (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              qe7 (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once, twice, thrice)))))))
    tags) use
theorem q5w (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : qab directed full tags use =
    use (tags.foldr (fun tag acc => qeb acc (q20 directed full tag)) (0, 0, 0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change qe7 (q20 directed full tag) (fun column =>
      qab directed full tags (fun acc =>
        qe7 (acc.1 ||| column) (fun once =>
          qe7 (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            qe7 (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once, twice, thrice)))))) = _
    simp only [q7r, ih]
    rfl
def qjp (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      qe7 (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset + shift))) 8) value 0
def qcr (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else q20 directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else q20 directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  qe7 ((rest ||| q20 directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [q18u sample.1 18 (qjp missing)])
def qcj (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)
theorem qf9 {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : q19b mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : qcj mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code, _, check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := qim live ((q89 masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, qy4] using pair)
    simp [qy4, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word, mem, on, off⟩ := qg6 live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode, on, off] at pair
def qru (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           !qei true ws goal (mask ^^^ goal) ||
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (qm7 c)))
            else false)
         else
           !qei false ws goal (mask ^^^ goal) ||
           cut state ||
           (if remNot == 1 then
              (let miss := qkj ws goal (mask ^^^ goal)
               !qei true ws miss.2 miss.1) ||
              (if ws.length == fuel then
                 chart.any (fun c => q86 mask goal c ws)
               else false)
            else false))))
def q9d (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel, remNot, ws, _) := state
  ws.length + remNot > fuel + 1 ||
    ((remNot != 0 || !ws.contains goal) &&
      (fuel == 0 ||
        (if remNot == 0 then
           cut state ||
           (if ws.length == fuel + 1 then
              chart.any (fun c => !PackedRect.rectOK1 (ws.map (qm7 c)))
            else false) ||
           !qei true ws goal (mask ^^^ goal)
         else
           cut state ||
           (if remNot == 1 then
              (if ws.length == fuel then
                 chart.any (fun c => q86 mask goal c ws)
               else false) ||
              (let miss := qkj ws goal (mask ^^^ goal)
               !qei true ws miss.2 miss.1)
            else false) ||
           !qei false ws goal (mask ^^^ goal))))
theorem q3t (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) :
    q9d mask goal chart cut state = qru mask goal chart cut state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  unfold q9d qru
  dsimp only
  congr 1; congr 1; congr 1
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true]
    cases qei true ws goal (mask ^^^ goal) <;> cases cut (fuel, 0, ws, history) <;> simp
  | succ r =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false]
    cases r with
    | zero =>
      simp only [beq_self_eq_true, ite_true]
      cases qei false ws goal (mask ^^^ goal) <;> cases cut (fuel, 1, ws, history) <;>
        cases (if ws.length == fuel then chart.any (fun c => q86 mask goal c ws) else false) <;>
        cases qei true ws (qkj ws goal (mask ^^^ goal)).2 (qkj ws goal (mask ^^^ goal)).1 <;> simp
    | succ r =>
      cases qei false ws goal (mask ^^^ goal) <;> cases cut (fuel, r + 2, ws, history) <;> simp
def qf5 (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1
def qk3 (n fuel remNot token : Nat) : Bool :=
  let op := token / 4 % 3
  let nextRem := if op == 2 then remNot - 1 else remNot
  qf5 n op (token % 4) + nextRem > (fuel - 1) + 1
def q16z (ws : List Nat) (op keep x y : Nat) : List Nat :=
  qrv (op == 2 || keep.testBit 1) y (qrv (keep.testBit 0) x ws)
def qha (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x
def q8u (mask : Nat) (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (a b op keep x y out : Nat) : Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, remNot, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    let nextRem := if op == 2 then remNot - 1 else remNot
    some (fuel - 1, nextRem, qjg out (q16z ws op keep x y), (out, x, y) :: history)
theorem q5m {mask a b op keep : Nat} {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.2.1.getD a 0
    let y := state.2.2.1.getD b 0
    q8u mask state a b op keep x y (qha mask op x y) =
      qkf mask (qpw a b op keep) state := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  obtain ⟨keepEq, opEq, aEq, bEq⟩ := q70 (a := a) hb hop hk
  simp only [qkf, keepEq, opEq, aEq, bEq]
  rfl
def qhu (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, q18u positive width i, q18u negative width i) :: next (i + 1)) stock) 0
def qk2 (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token
def qjy (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank
def qej (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank
def qj6 (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4 * 3 * 64)) (0, 0, 0)
  let y := bank.getD (token / (4 * 3) % 64) (0, 0, 0)
  let tag := (qha mask op x.1 y.1, qha full op x.2.1 y.2.1, qha full op x.2.2 y.2.2)
  qej tag (qjy (op == 2 || keep.testBit 1) y.1 (qjy (keep.testBit 0) x.1 bank))
def qek (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then qk2 root token
      else qj6 mask (qr4 width) token (previous (parent - 1))) (fuel + 1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags
def qe1 (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& qr4 512) ||| (tail <<< 512)) ws
def qft (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n
def qi7 (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512 * a)) ||| (if right then 0 else 1 <<< (512 * b))
def qbj (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    qe7 code (fun code =>
      qe7 (code &&& 511) (fun p =>
        qe7 (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))
theorem qhj {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (qe1 ws).testBit (512 * i + row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& qr4 512) ||| (qe1 ws <<< 512)).testBit (512 * i + row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [qr4, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512 * i.succ + row := by omega
      have offset : 512 * i.succ + row - 512 = 512 * i + row := by omega
      have past : ¬ 512 * i.succ + row < 512 := by omega
      simp [crossed, offset, qr4, Nat.testBit_two_pow_sub_one, past, ih hi]
theorem qhp {length i : Nat} (inside : i < length) :
    (qft length).testBit (512 * i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (qft length <<< 512)).testBit (512 * i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512 * i.succ := by omega
      have offset : 512 * i.succ - 512 = 512 * i := by omega
      simp [crossed, offset, ih hi]
def q36 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat))
    (tags : List (Nat × Nat)) : Bool :=
  let (fuel, remNot, ws, _) := state
  let n := ws.length
  (n ≤ 64) && (remNot != 0 || !ws.contains goal) &&
  qe7 (qe1 ws) (fun packed =>
    qe7 (qft n) (fun marks =>
      qch tags (fun tags =>
    qe7 (qr4 sample.2) (fun full =>
      qab false full tags (fun normal =>
        qab true full tags (fun tight =>
          let visit := fun a b op retains =>
            qe7 (ws.getD a 0) (fun x =>
              qe7 (ws.getD b 0) (fun y =>
                qe7 (qha mask op x y) (fun out =>
                  if out == 0 || out == mask || ws.contains out then true else
                    let xs := tags.getD a (0, 0)
                    let ys := tags.getD b (0, 0)
                    qe7 (qha full op xs.1 ys.1) (fun up =>
                      qe7 (qha full op xs.2 ys.2) (fun down =>
                        let nextRem := if op == 2 then remNot - 1 else remNot
                        let directed := nextRem == 0
                        ql8 0 retains (fun keep =>
                          let token := qpw a b op keep
                          if qk3 n fuel remNot token then true else
                            let pairs := qcr sample full normal tight xs ys (up, down) directed op keep
                            let erased := qi7 a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                            if qbj mask goal packed marks erased out directed pairs then true
                            else match q8u mask state a b op keep x y out with
                            | none => true
                            | some (cfuel, crem, cws, chist) => qbp cws (fun forced =>
                              let child := (cfuel, crem, forced, chist)
                              reference token child || q9d mask goal chart cut child)))))))
          if remNot == 0 then
            let binRet := if n > fuel then 1 else if n == fuel then 3 else 4
            ql8 0 n (fun a =>
              ql8 (a + 1) (n - (a + 1)) (fun b =>
                ql8 0 2 (fun op => visit a b op binRet)))
          else
            let r := remNot - 1
            let unRet := if n + r > fuel then 0 else if n + r == fuel then 1 else 2
            let binRet := if n + r > fuel then 0 else if n + r == fuel then 1 else if n + r + 1 == fuel then 3 else 4
            ql8 0 n (fun a =>
              visit a a 2 unRet && ql8 (a + 1) (n - (a + 1)) (fun b =>
                ql8 0 2 (fun op => visit a b op binRet)))))))))
def qir (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem q95 {mask : Nat} {ws : List Nat} (ok : qir mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, q19b mask w := by
  simp only [qir, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
def qel (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat))))
    (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, remNot, ws, history) => qbp ws (fun forced =>
      qir mask forced && q36 mask goal chart cut
        (q19k count states moves links (i + 1)) (fuel, remNot, forced, history) sample (tags i))
def qb1 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat))
    (reference : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel remNot : Nat) : Bool :=
  ql8 0 (2 ^ stock.length) fun token =>
    let state := qpa stock fuel remNot token
    !q8w witnesses state.2.2.1 || qru mask goal chart cut state || reference token state
theorem qfw {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q19b mask goal) (chartOK : ∀ c, chart = some c → q174 mask goal c)
    (viable : qip mask goal state) (noCut : cut state = false) :
    qru mask goal chart cut state = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  have ⟨nd, k, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (qg5 live).2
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
      simp [qru, fit0, hm]
    · have dir := q4y (directed := true) masked live (fun _ => rfl)
      by_cases tight : ws.length = fuel + 1
      · have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (qm7 c))) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qip mask goal (fuel, 0, ws, []) := viable
            have ok := qj0 (chartOK c opt) tight vt
            simp [ok]
        simp [qru, fit0, hz, tight, dir, noCut, noChart]
      · simp [qru, fit0, hz, tight, dir, noCut]
  | succ rem =>
    have hpos : fuel ≠ 0 := by
      intro hz; subst hz
      have kz : k = 0 := by omega
      subst k
      obtain ⟨h0, _, _⟩ := live
      exact Nat.succ_ne_zero rem h0
    have hne0 : (rem + 1 == 0) = false := by simp
    have hne0' : (rem + 1 != 0) = true := by simp
    have sep := q4y (directed := false) masked live (by simp)
    cases rem with
    | zero =>
      have ch1 := qd7 masked live
      by_cases tight : ws.length = fuel
      · have noChart : chart.any (fun c => q86 mask goal c ws) = false := by
          cases opt : chart with
          | none => rfl
          | some c =>
            have vt : qip mask goal (fuel, 1, ws, []) := viable
            have ok := q9s masked (chartOK c opt) tight vt
            simp [ok]
        simp [qru, fit, hpos, tight, sep, ch1, noCut, noChart]
      · simp [qru, fit, hpos, tight, sep, ch1, noCut]
    | succ rem =>
      simp [qru, fit, hpos, sep, noCut]
theorem q6x (w : Nat) (ws : List Nat) :
    (qjg w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: qjg w ws).length = _
    split <;> simp [ih]
theorem qc3 (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (qrv keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [qrv]
theorem qf1 {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qkf mask token state = some child)
    (wide : qk3 state.2.2.1.length state.1 state.2.1 token = true) :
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
  let rest := qrv b y (qrv a x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then remNot == 0 || i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qjg z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qjg z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  rw [← eq]
  change (qjg z rest).length + nextRem > fuel - 1 + 1
  rw [q6x]
  have h1 := qc3 a x ws
  have h2 := qc3 b y (qrv a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 + nextRem > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
theorem qk4 {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ qrv keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [qrv, nd.mem_erase_iff, and_comm] using h
  · simpa [qrv] using h
theorem qf0 {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (qrv keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd
theorem qc {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : qbj mask goal (qe1 ws) (qft ws.length)
      (qi7 a b left right) out directed pairs = true) :
    qcj mask goal directed
      (out :: qrv right (ws.getD b 0) (qrv left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code, mem, verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code, mem, ?_⟩
  simp only [q7r, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp, hn⟩, neg⟩, List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := qk4 (qf0 nd left (ws.getD a 0)) later
  have leftMem := qk4 nd rightMem.1
  obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (qi7 a b left right).testBit (512 * i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512 * j)).testBit (512 * i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512 * j ≠ 512 * i by omega]
    simp [qi7, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := qft ws.length
  let signal := qe1 ws
  have mark : marks.testBit (512 * i) = true := qhp inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512 * i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, qhj inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512 * i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ qi7 a b left right)).testBit (512 * i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px, nx, pt, nt, Nat.testBit_and, Nat.testBit_xor, mark, omitted, p, n] at h ⊢
theorem qdr {mask goal a b op keep out : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q19b mask goal) (viable : qip mask goal child)
    (parent : state.2.2.1.Nodup) (eval : q8u mask state a b op keep
      (state.2.2.1.getD a 0) (state.2.2.1.getD b 0) out = some child) (pairs : List Nat) :
    qbj mask goal (qe1 state.2.2.1) (qft state.2.2.1.length)
      (qi7 a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      ((if op == 2 then state.2.1 - 1 else state.2.1) == 0) pairs = false := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := qc parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := q16z ws op keep x y
  let nextRem := if op == 2 then remNot - 1 else remNot
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qjg out bank, (out, x, y) :: history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h, h'] at eval
  have eq : (fuel - 1, nextRem, qjg out bank, (out, x, y) :: history) = child := by simpa [h, h'] using eval
  subst child
  obtain ⟨nd, k, cap, live⟩ := viable
  have same : (out :: bank).toFinset = (qjg out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, q9e]
  have openBank := qf9 (pairs := pairs) (directed := nextRem == 0) masked
    (show LiveWord mask goal k nextRem (out :: bank).toFinset by rwa [same])
    (fun h0 => beq_iff_eq.mp h0)
  exact Bool.noConfusion (closed.symm.trans openBank)
theorem qk8 {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {ref : Nat → (Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : q36 mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ state.2.1 ≠ 0 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : qkf mask (qpw a b op keep) state = some child)
    (masked : q19b mask goal) (viable : qip mask goal child) (nd : state.2.2.1.Nodup)
    (openChild : qru mask goal chart cut child = false) :
    ref (qpw a b op keep) child = true := by
  have narrow : qk3 state.2.2.1.length state.1 state.2.1 (qpw a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := qf1 eval h
    obtain ⟨f, rn, w, path⟩ := child
    simp [qru, tooMany] at openChild
  have openChild' : q9d mask goal chart cut child = false := by
    rwa [q3t]
  have fuelPos : 0 < state.1 := by
    obtain ⟨f, rn, w, h⟩ := state
    change 0 < f
    by_contra hf
    have hf0 : f = 0 := by omega
    simp [qkf, hf0] at eval
  obtain ⟨fuel, remNot, ws, history⟩ := state
  dsimp only at ha legal eval nd narrow fuelPos
  have notStale : ∀ {x y out : Nat},
      q8u mask (fuel, remNot, ws, history) a b op keep x y out = some child →
      (out == 0 || out == mask || ws.contains out) = false := by
    intro x y out hd
    by_contra hst
    have hst' : (out == 0 || out == mask || ws.contains out) = true := by
      cases h : (out == 0 || out == mask || ws.contains out) <;> simp_all
    unfold q8u at hd
    simp only [q8u] at *
    simp at hd
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hst'
    rcases hst' with (h | h) | h <;> simp_all
  have tbSmall : (0 : Nat).testBit 0 = false ∧ (0 : Nat).testBit 1 = false ∧
      (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧
      (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧
      (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
  simp only [q36, q6g, q7r, q5w,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have body := checked.2
  cases remNot with
  | zero =>
    simp only [beq_self_eq_true, ite_true] at body
    rcases legal with ⟨_, _, hne, _⟩ | ⟨ab, hb, hop, hk⟩
    · exact False.elim (hne rfl)
    · have fields := q5m (mask := mask) (state := (fuel, 0, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qf5 ws.length op keep ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q70 (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qf5 ws.length op keep ≤ fuel - 1 + 1 := by
          simpa [qk3, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length > fuel then 1 else if ws.length == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qf5, hop2, Bool.false_or] at hfit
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
      have atA := qfc body (i := a) (Nat.zero_le _) (by simpa using ha)
      have atB := qfc atA (i := b) (by omega) (by omega)
      have atOp := qfc atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qfc atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qdr (state := (fuel, 0, ws, history)) masked viable nd direct
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q6i, early, openChild', Bool.or_false] using atKeep
  | succ rem =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false] at body
    have atA := qfc body (i := a) (Nat.zero_le _) (by simpa using ha)
    rcases Bool.and_eq_true_iff.mp atA with ⟨unary, binary⟩
    rcases legal with ⟨rfl, rfl, _, hk⟩ | ⟨ab, hb, hop, hk⟩
    · have fields := q5m (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := a) (op := 2) (keep := keep) (by omega) (by decide) (by omega)
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qf5 ws.length 2 keep + rem ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q70 (a := a) (by omega : a < 64) (by decide : 2 < 3) (by omega : keep < 4)
        have h : qf5 ws.length 2 keep + rem ≤ fuel - 1 + 1 := by
          simpa [qk3, ke, oe] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0 else if ws.length + (rem + 1 - 1) == fuel then 1 else 2) := by
        simp only [qf5, beq_self_eq_true, Bool.true_or, ite_true, Nat.sub_zero] at hfit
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
      have atKeep := qfc unary (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qdr (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q6i, early, openChild', Bool.or_false] using atKeep
    · have fields := q5m (mask := mask) (state := (fuel, rem + 1, ws, history))
        (a := a) (b := b) (op := op) (keep := keep) (by omega) (by omega) hk
      have direct := fields.trans eval
      have nst := notStale direct
      have hfit : qf5 ws.length op keep + (rem + 1) ≤ fuel := by
        obtain ⟨ke, oe, _, _⟩ := q70 (a := a) (by omega : b < 64) (by omega : op < 3) hk
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        have h : qf5 ws.length op keep + (rem + 1) ≤ fuel - 1 + 1 := by
          simpa [qk3, ke, oe, hop2] using narrow
        omega
      have hkRet : keep < (if ws.length + (rem + 1 - 1) > fuel then 0
          else if ws.length + (rem + 1 - 1) == fuel then 1
          else if ws.length + (rem + 1 - 1) + 1 == fuel then 3 else 4) := by
        have hop2 : (op == 2) = false := by cases op <;> simp_all
        simp only [qf5, hop2, Bool.false_or] at hfit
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
      have atB := qfc binary (i := b) (by omega) (by omega)
      have atOp := qfc atB (i := op) (Nat.zero_le _) (by simpa using hop)
      simp only [nst, Bool.false_eq_true, ite_false] at atOp
      have atKeep := qfc atOp (i := keep) (Nat.zero_le _) (by simpa using hkRet)
      have early := qdr (state := (fuel, rem + 1, ws, history)) masked viable nd direct
      simp only [beq_iff_eq] at early
      rcases child with ⟨cfuel, crem, cws, chist⟩
      simpa only [narrow, Bool.false_eq_true, ite_false, fields, eval, q6i, early, openChild', Bool.or_false] using atKeep
theorem q8l {mask token : Nat}
    {state child : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : qkf mask token state = some child)
    (masked : ∀ w ∈ state.2.2.1, q19b mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.2.1, q19b mask w := by
  obtain ⟨fuel, remNot, ws, history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := qrv (op == 2 || keep.testBit 1) y (qrv (keep.testBit 0) x ws)
  let nextRem := if op == 2 then remNot - 1 else remNot
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then remNot == 0 || a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, nextRem, qjg z rest, (z, x, y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb, hs] at eval
  have eq : (fuel - 1, nextRem, qjg z rest, (z, x, y) :: history) = child := by simpa [hb, hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega, ?_⟩
  have read (i : Nat) : qac mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : q19b mask z := by
    apply qio masked
    unfold z
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inl rfl⟩
    split
    · exact Or.inr ⟨x, y, read _, read _, Or.inr rfl⟩
    · exact Or.inl ⟨x, read _, rfl⟩
  intro w hw
  rcases q9e.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply qhy (keep.testBit 0) x ws w
    exact qhy (op == 2 || keep.testBit 1) y _ w other
def qjs (mask goal : Nat) (width : Nat)
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, q12w mask goal select ∧
      ∀ w, q19b mask w → q15y m w = q14c select w
def qr5 (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) :
    Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray
def qd {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& qr4 width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q15y move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q15y move mask = mask ∧ q15y move goal = goal
def q71 {width : Nat} (mask goal : Nat)
    (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& qr4 width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q15y move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q15y move mask = mask ∧ q15y move goal = goal)
theorem qt {width : Nat} {mask goal : Nat}
    {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : q71 mask goal entry = true) : qd mask goal entry := by
  rcases entry with ⟨move, select, inverse⟩
  unfold qd
  exact of_decide_eq_true ok
theorem q74 {width : Nat} {mask goal : Nat}
    {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (q71 mask goal) = true) :
    qjs mask goal width (qr5 cert) := by
  intro i m get
  simp only [qr5, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move, select, inverse⟩
    obtain ⟨left, right, bm, gm, basis, mm, mg⟩ :=
      qt (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, q64 left right bm gm basis mm mg⟩
theorem qla {mask goal : Nat} {width count : Nat}
    {states : Nat → Option (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat}
    {state : (Nat × Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : q19b (qr4 width) mask)
    (valid : qjs mask goal width moves)
    (masked : ∀ w ∈ state.2.2.1, q19b mask w)
    (ok : q19k count states moves links parent token state = true)
    {k : Nat} (live : LiveWord mask goal k state.2.1 state.2.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧ saved.2.1 = state.2.1 ∧
      LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  unfold q19k at ok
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
          have same : saved.2.2.1 = qdq m state.2.2.1 := beq_iff_eq.mp last
          rw [same, qjd (fun w hw => agree w (masked w hw))]
          exact q6j auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
theorem qgv {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : q19b (qr4 width) mask)
    (goalMask : q19b mask goal)
    (chartOK : ∀ c, chart = some c → q174 mask goal c)
    (cutSound : ∀ s, qip mask goal s → cut s = false)
    (autos : qjs mask goal width moves)
    (verified : ql8 0 count (qel mask goal chart cut count
      (qri mask stock fuel remInit forest) moves links sample tags) = true) :
    ∀ cap i saved, i < count → qri mask stock fuel remInit forest i = some saved →
      saved.1 = cap → ∀ k, k ≤ cap → ¬LiveWord mask goal k saved.2.1 saved.2.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k kBound live
    rcases s with ⟨remaining, remNot, words, history⟩
    let s : (Nat × Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, remNot, words, history)
    let states := qri mask stock fuel remInit forest
    change states i = some s at stateEq
    have checked := qfc verified (Nat.zero_le i) (by simpa using iBound)
    change qel mask goal chart cut count states moves links sample tags i = true at checked
    simp only [qel, stateEq, q6i, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := q95 checked.1
    have ok := checked.2
    have viable : qip mask goal s := ⟨nd, k, sFuel ▸ kBound, live⟩
    have scanned := ok
    simp only [q36, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases qfa wide viable with ⟨hr0, hit⟩ | ⟨child, possible, cv⟩
    · change remNot = 0 at hr0
      have hmem : words.contains goal = true := List.contains_iff_mem.mpr hit
      change (remNot != 0 || !words.contains goal) = true at absent
      rw [hr0, hmem] at absent
      simp at absent
    obtain ⟨a, b, op, keep, ha, legal, eval⟩ := possible
    have r := qk8 ok ha legal eval goalMask cv nd (qfw goalMask chartOK cv (cutSound _ cv))
    have ⟨less, cm⟩ := q8l eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, _, tail⟩ :=
      qla maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' fits tail
theorem qgb {mask goal : Nat} {width fuel remInit count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q19b (qr4 width) mask)
    (goalMask : q19b mask goal)
    (chartOK : ∀ c, chart = some c → q174 mask goal c)
    (autos : qjs mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q19b mask w) (stockNd : stock.Nodup)
    (known : q19l bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qb1 mask goal chart (q6n goal bounds) witnesses
      (q19k count (qri mask stock fuel remInit forest) moves links 0)
      stock fuel remInit = true)
    (nodeCheck : ql8 0 count (qel mask goal chart (q6n goal bounds)
      count (qri mask stock fuel remInit forest) moves links sample tags) = true)
    {k : Nat} {S : Finset Nat} (hk : k ≤ fuel) (sub : ∀ w ∈ S, w ∈ stock)
    (ess : ∀ entry ∈ witnesses, qh1 entry ∈ S)
    (live : LiveWord mask goal k remInit S) : False := by
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token, tokenBound, eq⟩ := qo1 stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := qpa stock fuel remInit token
  have eq' : state.2.2.1.toFinset = S := eq
  have v : qip mask goal state := ⟨(q6m stock token).nodup stockNd, k, hk, by rwa [eq']⟩
  have cutOpen (s : (Nat × Nat × List Nat × List (Nat × Nat × Nat))) (h : qip mask goal s) :
      q6n goal bounds s = false := by
    rw [qh]
    exact q21 known submasks h
  have openRoot := qfw goalMask chartOK v (cutOpen _ v)
  have allowed : q8w witnesses state.2.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact ess entry mem
  have checked := qfc rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!q8w witnesses state.2.2.1 || qru mask goal chart (q6n goal bounds) state ||
    q19k count (qri mask stock fuel remInit forest) moves links 0 token state) = true at checked
  simp only [allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := qgv maskBounds goalMask chartOK cutOpen autos nodeCheck
  have still : LiveWord mask goal k remInit state.2.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.2.1, q19b mask w := by
    intro w hw
    exact stockMasked _ ((q6m stock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, _, plan⟩ := qla maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k hk plan
theorem qdu {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q19b (qr4 width) mask)
    (goalMask : q19b mask goal) (proper : qkh mask goal)
    (chartOK : ∀ c, chart = some c → q174 mask goal c)
    (autos : qjs mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q19b mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (q7y mask goal stock) = true)
    (known : q19l bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qb1 mask goal chart (q6n goal bounds) witnesses
      (q19k count (qri mask stock fuel 0 forest) moves links 0)
      stock fuel 0 = true)
    (nodeCheck : ql8 0 count (qel mask goal chart (q6n goal bounds)
      count (qri mask stock fuel 0 forest) moves links sample tags) = true) :
    q19d 0 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q5c stockMasked build hit proper
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst ht0
  exact qgb maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
    (by omega) sub (fun e he => q1 (List.all_eq_true.mp essential e he) sub live) live
theorem qhx {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))}
    {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q19b (qr4 width) mask)
    (goalMask : q19b mask goal) (proper : qkh mask goal)
    (chartOK : ∀ c, chart = some c → q174 mask goal c)
    (autos : qjs mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q19b mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (qkd mask goal stock) = true)
    (mono : q19d 0 mask stock goal (fuel + 1))
    (known : q19l bounds) (submasks : ∀ b ∈ bounds, mask &&& b.2.1 = b.2.1)
    (rootCheck : qb1 mask goal chart (q6n goal bounds) witnesses
      (q19k count (qri mask stock fuel 1 forest) moves links 0)
      stock fuel 1 = true)
    (nodeCheck : ql8 0 count (qel mask goal chart (q6n goal bounds)
      count (qri mask stock fuel 1 forest) moves links sample tags) = true) :
    q19d 1 mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, ht, live, sub⟩ := q5c stockMasked build hit proper
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · have pf : ¬qjr mask goal := by
      unfold qjr; rw [goalMask]; exact fun h => h.elim proper.1 proper.2
    have sm : mask &&& mask = mask := by simp
    obtain ⟨n, hn, built⟩ := qfq live mask sm pf
    have starts : ∀ w ∈ q7h mask S, qac mask stock w := by
      intro w hw
      simp only [q7h, qdo, Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | rfl | ⟨x, hx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [stockMasked _ (sub _ hx)]
        exact Or.inr (Or.inr (sub _ hx))
    obtain ⟨ys, len, built', out⟩ := q6z built starts
    rw [goalMask] at out
    have lo := mono ys built' out
    omega
  · exact qgb maskBounds goalMask chartOK autos stockMasked stockNd known submasks rootCheck nodeCheck
      (by omega) sub (fun e he => q1h (List.all_eq_true.mp essential e he) sub live) live
def q97 (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := q18u index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let code := q18u data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid + 1) hi
      else none) trials) offset (offset + size)
def q6h (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem q9 {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, q19b mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
theorem qj {ws : List Nat}
    (h : (ws.dedup.length == ws.length) = true) : ws.Nodup :=
  List.nodup_iff_length_dedup_eq.mpr (beq_iff_eq.mp h)
theorem q6y {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => qig oldMask old (rename w)) = true) :
    ∀ w ∈ new, qac oldMask old (rename w) := by
  intro w hw
  exact q78.mp (List.all_eq_true.mp h w hw)
def qkl {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def q17z {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [qkl bank g]
theorem qj2 {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem qny {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem qqk {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem qju {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (qkl bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [qkl, PEqualNP.CircuitLowerBounds.GateOp.eval, qny, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qj2 bank i.val k
  · simp only [qkl, PEqualNP.CircuitLowerBounds.GateOp.eval, qqk, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qj2 bank i.val k
  · simp only [qkl, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, qj2]
theorem qhc {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl q17z bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (q17z bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [q17z, List.map_append, List.map_cons, List.map_nil,
        qju bank i g (hfan g List.mem_cons_self).1]
    rw [ih (q17z bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
theorem q5 {mask w : Nat} {bank : List Nat}
    (av : qac mask bank w) : qfr mask bank w :=
  ⟨w, w, av, av, Or.inl (by simp)⟩
theorem q5z {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op = .and ∨ g.op = .or) (hlen : g.inputs.length ≤ 2) :
    qfr (qr4 rows) (bank.map BitVec.toNat) (qkl bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  have zeroAv : qac (qr4 rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : qac (qr4 rows) (bank.map BitVec.toNat) (qr4 rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact q5 (by simpa [qkl, qr4] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact q5 (by simpa [qkl] using q8z bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, q8z bank a, q8z bank b,
            Or.inl (by simp [qkl, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact q5 (by simpa [qkl] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact q5 (by simpa [qkl] using q8z bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, q8z bank a, q8z bank b,
            Or.inr (by simp [qkl, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
theorem q82 {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate) (hop : g.op = .not) :
    qhd (qr4 rows) (bank.map BitVec.toNat) (qkl bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  subst hop
  have zeroAv : qac (qr4 rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  cases ins with
  | nil => exact ⟨0, zeroAv, by simpa [qkl] using q18l (0 : BitVec rows)⟩
  | cons a _ => exact ⟨_, q8z bank a, by simpa [qkl] using q18l (bank.getD a 0)⟩
theorem qk6 {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate) (nb : Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2)
    (hnot : (gs.filter fun g => @decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.not)
      (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb) :
    ∃ vs, vs.length = gs.length ∧ qga (qr4 rows) (bank.map BitVec.toNat) nb vs ∧
      ∀ v ∈ gs.foldl q17z bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  letI : DecidableEq PEqualNP.CircuitLowerBounds.GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  induction gs generalizing bank nb with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := qkl bank g
    have hg := hfan g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, g'.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g'.inputs.length ≤ 2 := fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')
    have hop := hg.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have eq : (q17z bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [q17z, v]
    have swapSup : ∀ u ∈ bank.map BitVec.toNat ++ [v.toNat],
        qac (qr4 rows) (v.toNat :: bank.map BitVec.toNat) u := by
      intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    rcases hop with hAnd | hOr | hNot
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hAnd] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (q17z bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qga (qr4 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        qaz swapSup build
      have gm := q5z bank g (Or.inl hAnd) hg.2
      refine ⟨v.toNat :: xs, by simp [len], ?_, ?_⟩
      · cases nb with
        | zero => exact ⟨gm, b'⟩
        | succ nb => exact Or.inl ⟨gm, b'⟩
      · intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
    · have hnot' : (gs.filter fun g' => @decide (g'.op = PEqualNP.CircuitLowerBounds.GateOp.not)
          (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _)).length ≤ nb := by
        simpa [List.filter_cons, hOr] using hnot
      obtain ⟨xs, len, build, sub⟩ := ih (q17z bank g) nb hrest hnot'
      rw [eq] at build
      have b' : qga (qr4 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
        qaz swapSup build
      have gm := q5z bank g (Or.inr hOr) hg.2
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
        obtain ⟨xs, len, build, sub⟩ := ih (q17z bank g) nb hrest hnot'
        rw [eq] at build
        have b' : qga (qr4 rows) (v.toNat :: bank.map BitVec.toNat) nb xs :=
          qaz swapSup build
        have gn := q82 bank g hNot
        refine ⟨v.toNat :: xs, by simp [len], Or.inr ⟨gn, b'⟩, ?_⟩
        intro u hu; have m := sub u hu; rw [eq] at m
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem qhg {nb m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : q19d nb m1 b1 g1 min) : q19d nb m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h
theorem qgn {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl q17z raw).getD C.output 0 = goal := by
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
  have hbits := qhc raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← qj2]
theorem qca {n m nb : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : q19d nb (qr4 (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.NotBracket.notCount C ≤ nb ∧ C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hnot, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := qk6 raw C.gates nb hfan hnot
  let eb := C.gates.foldl q17z raw
  have same : eb.getD C.output 0 = goal := qgn raw goal A hRaw hGoal C hfan hrep
  have av : qac (qr4 (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega
theorem qe {nb mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : q19d nb mask stock goal min) : q19d nb mask raw goal min := by
  have hs : ∀ w ∈ raw, qac mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  exact qex bound hs
def q19v : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
def q19x : Nat := 0x2720a2f83
def q18k : Nat := 0x34d
abbrev q19a : Nat := q19x &&& q18k
abbrev qe5 : List Nat := q6h q18k q19v [0, 6, 8, 9, 1]
def qhb := q72 qe5 [262146, 6, 1052674, 528390, 791046]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17l : q19d 0 q18k qe5 q19a 4 := by
  apply q8 (witnesses := qhb)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q19f : Nat := 0x3cf
abbrev q19i : Nat := q19x &&& q19f
abbrev qdd : List Nat := q6h q19f q19v [0, 6, 7, 8, 9, 1]
def qh6 := q72 qdd [262146, 6, 524802, 1314818, 790534, 1053190]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14d : q19d 0 q19f qdd q19i 5 := by
  apply q8 (witnesses := qh6)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q192 : Nat := 0x451000451
abbrev q19n : Nat := q19x &&& q192
abbrev qg1 : List Nat := q6h q192 q19v [0, 1, 4, 6, 10, 5]
def qgl := q72 qg1 [786436, 6, 267268, 1053702, 538628, 1326086]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15n : q19d 0 q192 qg1 q19n 5 := by
  apply q8 (witnesses := qgl)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
def q19p : Nat := 0x25965
abbrev q18s : Nat := q19x &&& q19p
abbrev qdp : List Nat := q6h q19p q19v [0, 1, 6, 8, 11, 2]
def q18t : List (Nat × Nat × List Nat × Nat × Nat) := []
def q13o : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 8, 11, 17, 0, 0, 0, 0, 0, 0, 0, 0, 6, 2, 5, 12, 14, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def qse : (Nat × Nat) := (0x0, 0)
def qh9 := q72 qdp [524290, 6, 266242, 790534, 1054214, 1319429]
def q151 : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x0 0x0 2 1 1 1 1 1
def q19q : (Nat → Nat × Nat) := fun _ => (0,0)
def q18q := qek q19p 0 (qhu qdp 0x0 0x0 0) 5 q19q
def qtr := qri q19p qdp 5 0 q19q
def qi9 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q10b := qr5 qi9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q135 : qjs q19p q18s 36 q10b := q74 (by decide +kernel)
def q152 := qel q19p q18s q13o (q6n q18s q18t) 0 qtr q10b q151 qse q18q
def qv3 (token : Nat) : Bool :=
  let s := qpa qdp 5 0 token
  !q8w qh9 s.2.2.1 || qru q19p q18s q13o (q6n q18s q18t) s ||
  q19k 0 qtr q10b q151 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qf7 : ql8 0 64 qv3 = true := by decide +kernel
theorem q14n : qb1 q19p q18s q13o (q6n q18s q18t) qh9 (q19k 0 qtr q10b q151 0) qdp 5 0 = true := qf7
theorem qu1 : ql8 0 0 q152 = true := rfl
theorem qzw : q19l q18t := show q19l [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10u : q19d 0 q19p qdp q18s 6 := by
  apply qdu _ _ _ _ q135 _ _ _ qzw _ q14n qu1
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q18m : Nat := 0x1c00001c7
abbrev q19e : Nat := q19x &&& q18m
abbrev qez : List Nat := q6h q18m q19v [0, 1, 6, 7, 8, 5]
def q198 : List (Nat × Nat × List Nat × Nat × Nat) := []
def q117 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 8, 30, 0, 0, 0, 0, 0, 0, 0, 6, 2, 31, 32, 6, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def qx2 : (Nat × Nat) := (0x3e1e030780c08010203e070301c40010f8040401030000400, 11)
def qgz := q72 qez [524290, 6, 786946, 265759, 1052678, 1326086]
def q14o : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x12403300a4601 0x431c4934a634202820105c409940331c1034003f 7 3 12 3 1 3
def q197 : (Nat → Nat × Nat) := fun i => qih 3 15 0x3100c9a431c202080d081f8 i
def q19c := qek q18m 11 (qhu qez 0x3001800f980cf001f 0x22c095890c8991085 11) 6 q197
def qu5 := qri q18m qez 6 0 q197
def qkm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e286008875c6da6585d65544d24503ce34c2ca25e0061440df047 6 i.val)
def q91 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e286008875c6da6585d65544d24503ce34c2ca25e0061440df047 6 i.val)
def qiq : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xf3ffffe7a, 0), (0x1, 7), (0x100, 22), (0x4, 29)], [(0x80, 7), (0x40000000, 22), (0x80000000, 29)])], qkm, q91)]
def q15r := qr5 qiq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15k : qjs q18m q19e 36 q15r := q74 (by decide +kernel)
def q16o := qel q18m q19e q117 (q6n q19e q198) 6 qu5 q15r q14o qx2 q19c
def qsm (token : Nat) : Bool :=
  let s := qpa qez 6 0 token
  !q8w qgz s.2.2.1 || qru q18m q19e q117 (q6n q19e q198) s ||
  q19k 6 qu5 q15r q14o 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qfg : ql8 0 64 qsm = true := by decide +kernel
theorem q13s : qb1 q18m q19e q117 (q6n q19e q198) qgz (q19k 6 qu5 q15r q14o 0) qez 6 0 = true := qfg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu8 : ql8 0 6 q16o = true := by decide +kernel
theorem qt0 : ql8 0 6 q16o = true := qu8
theorem q127 : q19l q198 := show q19l [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10s : q19d 0 q18m qez q19e 7 := by
  apply qdu _ _ _ _ q15k _ _ _ q127 _ q13s qt0
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q18p : Nat := 0x2c02c000b
abbrev q193 : Nat := q19x &&& q18p
abbrev qe2 : List Nat := q6h q18p q19v [0, 3, 6, 7, 9, 5]
def q18v (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e281549375c6da6585d651140f38d30b2892071a179f144083001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q161 : q19d 0 q18p qe2 q193 7 := by
  apply q7 q18v q10s
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q194 : Nat := 0x34000034d
abbrev q19g : Nat := q19x &&& q194
abbrev qfk : List Nat := q6h q194 q19v [0, 1, 6, 8, 9, 5]
def q191 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e27c280875c6da6585d65544d24503ce34c2ca1c0786144043849 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q140 : q19d 0 q194 qfk q19g 7 := by
  apply q7 q191 q10s
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q18n : Nat := 0x4d3000013
abbrev q18o : Nat := q19x &&& q18n
abbrev qe3 : List Nat := q6h q18n q19v [0, 4, 6, 7, 10, 5]
def q19o (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e18227de75b69759551349140f38d30b28920719c658143084040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q176 : q19d 0 q18n qe3 q18o 7 := by
  apply q7 q19o q10s
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q190 : Nat := 0x555000540
abbrev q18r : Nat := q19x &&& q190
abbrev qdt : List Nat := q6h q190 q19v [1, 4, 6, 8, 10, 5]
def q199 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e17dd6d95d65544d24503ce34c70b25a1d82851080c688206001e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17o : q19d 0 q190 qdt q18r 6 := by
  apply q7 q199 q10u
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q18z : Nat := 0x659000640
abbrev q18x : Nat := q19x &&& q18z
abbrev qe0 : List Nat := q6h q18z q19v [1, 4, 6, 9, 10, 5]
def q196 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e07d86dc75a65759551349140f38d30b2071440de86208100624a 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11q : q19d 0 q18z qe0 q18x 7 := by
  apply q7 q196 q10s
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q18d : Nat := 0x279e7
abbrev q10i : Nat := q19x &&& q18d
abbrev qd2 : List Nat := q6h q18d q19v [0, 1, 6, 7, 8, 11, 2]
def qed := q72 qd2 [524290, 6, 786946, 266242, 1052678, 1316358, 1581573]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv4 : q19d 0 q18d qd2 q10i 7 := by
  apply q1y (witnesses := qed) (cut := q19p)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qdp) (by decide +kernel)
  · exact q10u
  · decide +kernel
def q15t : Nat := 0x1c00071c7
abbrev q186 : Nat := q19x &&& q15t
abbrev q9c : List Nat := q6h q15t q19v [0, 1, 2, 6, 7, 8, 5]
def qg8 := q72 q9c [786434, 6, 1049090, 265759, 1314822, 530975, 1588230]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv7 : q19d 0 q15t q9c q186 8 := by
  apply q1y (witnesses := qg8) (cut := q18m)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qez) (by decide +kernel)
  · exact q10s
  · decide +kernel
def q11t : Nat := 0x2c02cb00b
abbrev q14e : Nat := q19x &&& q11t
abbrev qbo : List Nat := q6h q11t q19v [0, 2, 3, 6, 7, 9, 5]
def qfu := q72 qbo [786435, 12, 1049091, 268831, 534047, 1588236, 1327647]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwt : q19d 0 q11t qbo q14e 8 := by
  apply q1y (witnesses := qfu) (cut := q18p)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qe2) (by decide +kernel)
  · exact q161
  · decide +kernel
def q10q : Nat := 0x2c02cb2c0
abbrev qzy : Nat := q19x &&& q10q
abbrev qcn : List Nat := q6h q10q q19v [1, 2, 3, 6, 7, 9, 5]
def q188 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e27a07e175c6da6585d64944d545030e34f2ca2051030811801c9 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtq : q19d 0 q10q qcn qzy 8 := by
  apply q7 q188 qwt
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q15e : Nat := 0x34000d34d
abbrev q16m : Nat := q19x &&& q15e
abbrev qcl : List Nat := q6h q15e q19v [0, 1, 2, 6, 8, 9, 5]
def qf2 := q72 qcl [786434, 6, 266242, 1052678, 1315334, 1588230]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwe : q19d 0 q15e qcl q16m 7 := by
  apply q1y (witnesses := qf2) (cut := q194)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qfk) (by decide +kernel)
  · exact q140
  · decide +kernel
def q114 : Nat := 0x3c03c03c0
abbrev q16e : Nat := q19x &&& q114
abbrev qav : List Nat := q6h q114 q19v [1, 3, 6, 7, 8, 9, 5]
def q102 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e275219e71b69961759140f38d30b2942201440d31df081015261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvm : q19d 0 q114 qav q16e 8 := by
  apply q7 q102 qv7
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q15j : Nat := 0x4d30004d3
abbrev q18i : Nat := q19x &&& q15j
abbrev qco : List Nat := q6h q15j q19v [0, 1, 4, 6, 7, 10, 5]
def qfo := q72 qco [786436, 6, 1049092, 265759, 1315846, 537119, 1588230]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwz : q19d 0 q15j qco q18i 8 := by
  apply q1y (witnesses := qfo) (cut := q18n)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qe3) (by decide +kernel)
  · exact q176
  · decide +kernel
def q17y : Nat := 0x555000555
abbrev qzd : Nat := q19x &&& q17y
abbrev qa1 : List Nat := q6h q17y q19v [0, 1, 4, 6, 8, 10, 5]
def qff := q72 qa1 [786434, 6, 266242, 1052678, 1315846, 538628, 1588230]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwq : q19d 0 q17y qa1 qzd 7 := by
  apply q1y (witnesses := qff) (cut := q190)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qdt) (by decide +kernel)
  · exact q17o
  · decide +kernel
def q129 : Nat := 0x5c00005d7
abbrev qz8 : Nat := q19x &&& q129
abbrev qbz : List Nat := q6h q129 q19v [0, 1, 6, 7, 8, 10, 5]
def q17d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e179d18071b6996175958942844d281120240f38d30b2457c31c1 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyk : q19d 0 q129 qbz qz8 8 := by
  apply q7 q17d qwt
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q100 : Nat := 0x659000659
abbrev q17n : Nat := q19x &&& q100
abbrev qau : List Nat := q6h q100 q19v [0, 1, 4, 6, 9, 10, 5]
def qd8 := q72 qau [786435, 6, 266755, 1053190, 1315846, 538628, 1588230]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr3 : q19d 0 q100 qau q17n 8 := by
  apply q1y (witnesses := qd8) (cut := q18z)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qe0) (by decide +kernel)
  · exact q11q
  · decide +kernel
def q13b : Nat := 0x6db00001b
abbrev q16f : Nat := q19x &&& q13b
abbrev q9v : List Nat := q6h q13b q19v [0, 4, 6, 7, 9, 10, 5]
def q171 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8df0607596a10d759b5544d24503ce34c2ca25e0081d81a210509c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt2 : q19d 0 q13b q9v q16f 8 := by
  apply q7 q171 qr3
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qzi : Nat := 0x6db0006c0
abbrev q187 : Nat := q19x &&& qzi
abbrev qd1 : List Nat := q6h qzi q19v [1, 4, 6, 7, 9, 10, 5]
def q143 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8d881d19e69c5d62a25544d24503ce34c2c81591031df09b040261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quh : q19d 0 qzi qd1 q187 8 := by
  apply q7 q143 qwz
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q181 : Nat := 0x2c02cb2cb
abbrev q144 : Nat := q19x &&& q181
abbrev qd6 : List Nat := q6h q181 q19v [0, 1, 2, 3, 6, 7, 9, 5]
def qet := q72 qd6 [1048579, 6, 1311235, 265759, 1577478, 530975, 796191, 1850374]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqg : q19d 0 q181 qd6 q144 9 := by
  apply q1y (witnesses := qet) (cut := q10q)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qcn) (by decide +kernel)
  · exact qtq
  · decide +kernel
def q14r : Nat := 0x35035d75
abbrev q119 : Nat := q19x &&& q14r
abbrev qc7 : List Nat := q6h q14r q19v [0, 1, 2, 6, 8, 10, 11, 4]
def q167 : List (Nat × Nat × List Nat × Nat × Nat) := []
def qu4 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 8, 10, 11, 17, 28, 29, 0, 0, 0, 0, 0, 6, 12, 2, 14, 4, 16, 5, 24, 26, 6, 6, 6], rfl⟩
def qks : (Nat × Nat) := (0xd0740a1d01074341c080701c1c06070041c080440a110204404110302c0a0b08028180a0302834080c02018080302034000c0002000070001800030000a00020000400, 30)
def qfn := q72 qc7 [786434, 6, 266242, 1052678, 1315846, 1578502, 532997, 1849348]
def qt8 : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x1b2c1802a741004c4010300001c400002cc3401 0x6028180c6593120682018c32654c71a038a31c51a02d9312650801c319a140727298363413147f162f2b0f640731a518a38650c04c3820100d0204800ff 9 4 12 4 1 4
def q12l : (Nat → Nat × Nat) := fun i => qih 5 16 0xc801c681038d0981c988680a650803880801668503850681c682c50204811fe0 i
def q149 := qek q14r 30 (qhu qc7 0xff00000383f00001f0380000001e00000007fc03c0000000ff80000001ff 0x90006601011000408a2010ad4411210209ba603a0c4700008882185d0007 30) 8 q12l
def qmj := qri q14r qc7 8 0 q12l
def qgc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e28607de29c6d06445d65544d221a3ce3422dd2511c51980cc040 6 i.val)
def q6p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e28607de29c6d06445d65544d221a3ce3422dd2511c51980cc040 6 i.val)
def qgy : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfdafcea8b, 0), (0x20, 1), (0x100, 9), (0x10004, 10), (0x400, 19), (0x10, 20)], [(0x40, 1), (0x20000, 9), (0x4001000, 10), (0x20000000, 19), (0x1000000, 20)])], qgc, q6p)]
def qrd := qr5 qgy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw3 : qjs q14r q119 36 qrd := q74 (by decide +kernel)
def qy5 := qel q14r q119 qu4 (q6n q119 q167) 16 qmj qrd qt8 qks q149
def qo2 (token : Nat) : Bool :=
  let s := qpa qc7 8 0 token
  !q8w qfn s.2.2.1 || qru q14r q119 qu4 (q6n q119 q167) s ||
  q19k 16 qmj qrd qt8 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa9 : ql8 0 64 qo2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7t : ql8 64 64 qo2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6t : ql8 128 64 qo2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6r : ql8 192 64 qo2 = true := by decide +kernel
theorem q62 : ql8 0 256 qo2 = true := (@q66 0 128 128 qo2 (@q66 0 64 64 qo2 qa9 q7t) (@q66 128 64 64 qo2 q6t q6r))
theorem qyb : qb1 q14r q119 qu4 (q6n q119 q167) qfn (q19k 16 qmj qrd qt8 0) qc7 8 0 = true := q62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn9 : ql8 0 16 qy5 = true := by decide +kernel
theorem qmm : ql8 0 16 qy5 = true := qn9
theorem qtj : q19l q167 := show q19l [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyp : q19d 0 q14r qc7 q119 9 := by
  apply qdu _ _ _ _ qw3 _ _ _ qtj _ qyb qmm
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q18c : Nat := 0x3c03cf3c0
abbrev q13v : Nat := q19x &&& q18c
abbrev q9y : List Nat := q6h q18c q19v [1, 2, 3, 6, 7, 8, 9, 5]
def qfh := q72 q9y [1052166, 3615, 1314822, 1577478, 268831, 534047, 1850374, 801823]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvr : q19d 0 q18c q9y q13v 9 := by
  apply q1y (witnesses := qfh) (cut := q114)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qav) (by decide +kernel)
  · exact qvm
  · decide +kernel
def q163 : Nat := 0x5d70005d7
abbrev q16u : Nat := q19x &&& q163
abbrev q9u : List Nat := q6h q163 q19v [0, 1, 4, 6, 7, 8, 10, 5]
def qdz := q72 q9u [786434, 6, 1049090, 265759, 1314822, 1577990, 537119, 1850374]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx8 : q19d 0 q163 q9u q16u 9 := by
  apply q1y (witnesses := qdz) (cut := q129)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qbz) (by decide +kernel)
  · exact qyk
  · decide +kernel
def q18j : Nat := 0x5d70175c0
abbrev q10g : Nat := q19x &&& q18j
abbrev qbg : List Nat := q6h q18j q19v [1, 2, 4, 6, 7, 8, 10, 5]
def q10p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e175b5d665c55a5184d244f2c935014e10c1ca0c80867e206001e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqp : q19d 0 q18j qbg q10g 9 := by
  apply q7 q10p qyp
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q14a : Nat := 0x6db0006db
abbrev q11j : Nat := q19x &&& q14a
abbrev q9f : List Nat := q6h q14a q19v [0, 1, 4, 6, 7, 9, 10, 5]
def qeg := q72 q9f [786435, 6, 1049091, 265759, 1315334, 1577990, 537119, 1850374]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv2 : q19d 0 q14a q9f q11j 9 := by
  apply q1y (witnesses := qeg) (cut := qzi)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qd1) (by decide +kernel)
  · exact quh
  · decide +kernel
def q14b : Nat := 0x6db01b01b
abbrev q18g : Nat := q19x &&& q14b
abbrev qas : List Nat := q6h q14b q19v [0, 2, 4, 6, 7, 9, 10, 5]
def qdb := q72 qas [786435, 12, 1049091, 268831, 537119, 1587224, 1850380, 1327647]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs8 : q19d 0 q14b qas q18g 9 := by
  apply q1y (witnesses := qdb) (cut := q13b)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := q9v) (by decide +kernel)
  · exact qt2
  · decide +kernel
def q12q : Nat := 0x6db01b6c0
abbrev q14i : Nat := q19x &&& q12q
abbrev qcm : List Nat := q6h q12q q19v [1, 2, 4, 6, 7, 9, 10, 5]
def q116 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8d880c19e75c6902a25d65544d244e2c81440d908d1df05b00f261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrw : q19d 0 q12q qcm q14i 9 := by
  apply q7 q116 qx8
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q169 : Nat := 0x9e79c09c0
abbrev qzj : Nat := q19x &&& q169
abbrev qaa : List Nat := q6h q169 q19v [1, 3, 4, 6, 7, 8, 11, 5]
def q16w (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8a171b59565d45a4183ce34c2894d71541121cb0c80867e306001e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwj : q19d 0 q169 qaa qzj 9 := by
  apply q7 q16w qyp
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q15z : Nat := 0xcf3033033
abbrev q10m : Nat := q19x &&& q15z
abbrev qcz : List Nat := q6h q15z q19v [0, 2, 4, 6, 7, 10, 11, 5]
def q17j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8638227de6d169034c5d65544d23ce2ca2481dd19c6580c5084040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsv : q19d 0 q15z qcz q10m 9 := by
  apply q7 q17j qx8
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qzh : Nat := 0xcf3cf3000
abbrev q11o : Nat := q19x &&& qzh
abbrev qcb : List Nat := q6h qzh q19v [2, 3, 4, 6, 7, 10, 11, 5]
def q14j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8606da5547513d73a32ca2481c671015612264d0d309f60c05201e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qro : q19d 0 qzh qcb q11o 9 := by
  apply q7 q14j qyp
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q17e : Nat := 0xd75035d40
abbrev q11v : Nat := q19x &&& q17e
abbrev q9z : List Nat := q6h q17e q19v [1, 2, 4, 6, 8, 10, 11, 5]
def q156 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x85f6d95d675c55a5184d23cd24745014e10c2ca0c80868e206001e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvg : q19d 0 q17e q9z q11v 9 := by
  apply q7 q156 qyp
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q183 : Nat := 0xe79039e40
abbrev q12r : Nat := q19x &&& q183
abbrev qc0 : List Nat := q6h q183 q19v [1, 2, 4, 6, 9, 10, 11, 5]
def q11w (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8187cc19e69c6502a25d65544d238d2071440dd0912e305b00f261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxp : q19d 0 q183 qc0 q12r 9 := by
  apply q7 q11w qx8
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q12m : Nat := 0x3c03cf3cf
abbrev q14z : Nat := q19x &&& q12m
abbrev qar : List Nat := q6h q12m q19v [0, 1, 2, 3, 6, 7, 8, 9, 5]
def qec := q72 qar [1048578, 6, 1311234, 265759, 1576966, 1839622, 530975, 796191, 2112518]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qws : q19d 0 q12m qar q14z 10 := by
  apply q1y (witnesses := qec) (cut := q18c)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := q9y) (by decide +kernel)
  · exact qvr
  · decide +kernel
def q10l : Nat := 0x5d70175d7
abbrev q16p : Nat := q19x &&& q10l
abbrev qb6 : List Nat := q6h q10l q19v [0, 1, 2, 4, 6, 7, 8, 10, 5]
def qdw := q72 qb6 [1048578, 6, 1311234, 265759, 1576966, 1840134, 530975, 799263, 2112518]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qta : q19d 0 q10l qb6 q16p 10 := by
  apply q1y (witnesses := qdw) (cut := q18j)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qbg) (by decide +kernel)
  · exact qqp
  · decide +kernel
def q15s : Nat := 0x6db01b6db
abbrev q11e : Nat := q19x &&& q15s
abbrev q9g : List Nat := q6h q15s q19v [0, 1, 2, 4, 6, 7, 9, 10, 5]
def qfi := q72 q9g [1048579, 6, 1311235, 265759, 1577478, 1840134, 530975, 799263, 2112518]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwa : q19d 0 q15s q9g q11e 10 := by
  apply q1y (witnesses := qfi) (cut := q12q)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qcm) (by decide +kernel)
  · exact qrw
  · decide +kernel
def qz9 : Nat := 0x7df01f7c0
abbrev q15w : Nat := q19x &&& qz9
abbrev qcf : List Nat := q6h qz9 q19v [1, 2, 4, 6, 7, 8, 9, 10, 5]
def q12z (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8d874c19e5dc5902a25544d244b15a10e2200d908d1df05b00f261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy7 : q19d 0 qz9 qcf q15w 10 := by
  apply q7 q12z qta
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q14u : Nat := 0x9e79e79c0
abbrev q11c : Nat := q19x &&& q14u
abbrev qc4 : List Nat := q6h q14u q19v [1, 2, 3, 4, 6, 7, 8, 11, 5]
def qfd := q72 qc4 [1314310, 3615, 1576966, 1840646, 268831, 534047, 799263, 2112518, 1063967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsg : q19d 0 q14u qc4 q11c 10 := by
  apply q1y (witnesses := qfd) (cut := q169)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qaa) (by decide +kernel)
  · exact qwj
  · decide +kernel
def q10r : Nat := 0xcf3033cf3
abbrev q12t : Nat := q19x &&& q10r
abbrev qa2 : List Nat := q6h q10r q19v [0, 1, 2, 4, 6, 7, 10, 11, 5]
def qeq := q72 qa2 [1048580, 6, 1311236, 265759, 1577990, 1840646, 530975, 799263, 2112518]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv6 : q19d 0 q10r qa2 q12t 10 := by
  apply q1y (witnesses := qeq) (cut := q15z)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qcz) (by decide +kernel)
  · exact qsv
  · decide +kernel
def q16x : Nat := 0xcf3cf3cc0
abbrev q13e : Nat := q19x &&& q16x
abbrev qci : List Nat := q6h q16x q19v [1, 2, 3, 4, 6, 7, 10, 11, 5]
def qeu := q72 qci [1314310, 3615, 1577990, 1840646, 268831, 534047, 799263, 2112518, 1063967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsp : q19d 0 q16x qci q13e 10 := by
  apply q1y (witnesses := qeu) (cut := qzh)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qcb) (by decide +kernel)
  · exact qro
  · decide +kernel
def q11b : Nat := 0xd75035d75
abbrev q12h : Nat := q19x &&& q11b
abbrev qai : List Nat := q6h q11b q19v [0, 1, 2, 4, 6, 8, 10, 11, 5]
def qg2 := q72 qai [1048578, 6, 266242, 1314822, 1577990, 1840646, 532997, 800772, 2112518]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw6 : q19d 0 q11b qai q12h 10 := by
  apply q1y (witnesses := qg2) (cut := q17e)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := q9z) (by decide +kernel)
  · exact qvg
  · decide +kernel
def q16a : Nat := 0xdf7037dc0
abbrev q15u : Nat := q19x &&& q16a
abbrev qbf : List Nat := q6h q16a q19v [1, 2, 4, 6, 7, 8, 10, 11, 5]
def q13i (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x60c85b19e7515d62e368e5542207104d22a264d3c91df1440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx3 : q19d 0 q16a qbf q15u 10 := by
  apply q7 q13i qsp
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q16i : Nat := 0xdf7dc0dc0
abbrev q128 : Nat := q19x &&& q16i
abbrev q9h : List Nat := q6h q16i q19v [1, 3, 4, 6, 7, 8, 10, 11, 5]
def q13w (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x6216d219e7554572e36903d422070e3562a264c2531df1440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu9 : q19d 0 q16i q9h q128 10 := by
  apply q7 q13w qsg
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q10c : Nat := 0xe79039e79
abbrev q17h : Nat := q19x &&& q10c
abbrev qd5 : List Nat := q6h q10c q19v [0, 1, 2, 4, 6, 9, 10, 11, 5]
def qde := q72 qd5 [1048579, 6, 266755, 1315334, 1577990, 1840646, 532997, 800772, 2112518]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsc : q19d 0 q10c qd5 q17h 10 := by
  apply q1y (witnesses := qde) (cut := q183)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qc0) (by decide +kernel)
  · exact qxp
  · decide +kernel
def q118 : Nat := 0xefb03bec0
abbrev q126 : Nat := q19x &&& q118
abbrev qd3 : List Nat := q6h q118 q19v [1, 2, 4, 6, 7, 9, 10, 11, 5]
def q11k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x60c81a19e7515d62e35544d23887101442a264d0c21df6cf040261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrq : q19d 0 q118 qd3 q126 10 := by
  apply q7 q11k qv6
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q164 : Nat := 0xefbefb000
abbrev q14h : Nat := q19x &&& q164
abbrev qbh : List Nat := q6h q164 q19v [2, 3, 4, 6, 7, 9, 10, 11, 5]
def q10a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x6cf8156a17515173a32ca2481c671015612264d0d309f60c05201e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxv : q19d 0 q164 qbh q14h 10 := by
  apply q7 q10a qw6
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q11n : Nat := 0x7df01f7df
abbrev q12j : Nat := q19x &&& q11n
abbrev qck : List Nat := q6h q11n q19v [0, 1, 2, 4, 6, 7, 8, 9, 10, 5]
def qdi := q72 qck [1048578, 6, 1311234, 265759, 1576966, 1839622, 2102278, 530975, 799263, 2374662]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvf : q19d 0 q11n qck q12j 11 := by
  apply q1y (witnesses := qdi) (cut := qz9)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qcf) (by decide +kernel)
  · exact qy7
  · decide +kernel
def qzv : Nat := 0xdf7037df7
abbrev q10v : Nat := q19x &&& qzv
abbrev qcp : List Nat := q6h qzv q19v [0, 1, 2, 4, 6, 7, 8, 10, 11, 5]
def qdn := q72 qcp [1048578, 6, 1311234, 265759, 1576966, 1840134, 2102790, 530975, 799263, 2374662]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvk : q19d 0 qzv qcp q10v 11 := by
  apply q1y (witnesses := qdn) (cut := q16a)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qbf) (by decide +kernel)
  · exact qx3
  · decide +kernel
def q12p : Nat := 0xdf7df7dc0
abbrev q11z : Nat := q19x &&& q12p
abbrev q99 : List Nat := q6h q12p q19v [1, 2, 3, 4, 6, 7, 8, 10, 11, 5]
def qdj := q72 q99 [1314310, 3615, 1576966, 1840134, 2102790, 268831, 534047, 799263, 2374662, 1063967]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq8 : q19d 0 q12p q99 q11z 11 := by
  apply q1y (witnesses := qdj) (cut := q16i)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := q9h) (by decide +kernel)
  · exact qu9
  · decide +kernel
def q10d : Nat := 0xefb03befb
abbrev q11u : Nat := q19x &&& q10d
abbrev qbk : List Nat := q6h q10d q19v [0, 1, 2, 4, 6, 7, 9, 10, 11, 5]
def qdx := q72 qbk [1048579, 6, 1311235, 265759, 1577478, 1840134, 2102790, 530975, 799263, 2374662]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyo : q19d 0 q10d qbk q11u 11 := by
  apply q1y (witnesses := qdx) (cut := q118)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qd3) (by decide +kernel)
  · exact qrq
  · decide +kernel
def q10j : Nat := 0xefbefb03b
abbrev q173 : Nat := q19x &&& q10j
abbrev qap : List Nat := q6h q10j q19v [0, 2, 3, 4, 6, 7, 9, 10, 11, 5]
def qf6 := q72 qap [1048579, 12, 1311235, 268831, 2105868, 534047, 799263, 1849368, 2374668, 1589791]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxd : q19d 0 q10j qap q173 11 := by
  apply q1y (witnesses := qf6) (cut := q164)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qbh) (by decide +kernel)
  · exact qxv
  · decide +kernel
def q165 : Nat := 0xefbefbec0
abbrev q13l : Nat := q19x &&& q165
abbrev q9r : List Nat := q6h q165 q19v [1, 2, 3, 4, 6, 7, 9, 10, 11, 5]
def q17v (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x60c81219e7516972e350e2051037100962a264d0531df6cf015261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qui : q19d 0 q165 q9r q13l 11 := by
  apply q7 q17v qvk
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q16v : Nat := 0xdf7df7df7
abbrev qzp : Nat := q19x &&& q16v
abbrev qaw : List Nat := q6h q16v q19v [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 5]
def qea := q72 qaw [1310722, 6, 1573378, 265759, 1839110, 2102278, 2364934, 530975, 796191, 1061407, 2636806]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvb : q19d 0 q16v qaw qzp 12 := by
  apply q1y (witnesses := qea) (cut := q12p)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := q99) (by decide +kernel)
  · exact qq8
  · decide +kernel
def q15m : Nat := 0xefbefbefb
abbrev q16r : Nat := q19x &&& q15m
abbrev qam : List Nat := q6h q15m q19v [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 5]
def qfs := q72 qam [1310723, 6, 1573379, 265759, 1839622, 2102278, 2364934, 530975, 796191, 1061407, 2636806]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qym : q19d 0 q15m qam q16r 12 := by
  apply q1y (witnesses := qfs) (cut := q165)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := q9r) (by decide +kernel)
  · exact qui
  · decide +kernel
def q13d : Nat := 0xfffffffc0
abbrev q145 : Nat := q19x &&& q13d
abbrev qcd : List Nat := q6h q13d q19v [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def q17p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x60c15219e7511172e368e0d42207100962a264d0531df6cf015261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtp : q19d 0 q13d qcd q145 12 := by
  apply q7 q17p qvb
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q12n : Nat := 0xfffffffff
abbrev q184 : Nat := q19x &&& q12n
abbrev qce : List Nat := q6h q12n q19v [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def qg3 := q72 qce [1310722, 6, 1573378, 265759, 1839110, 2101766, 2364422, 2627078, 530975, 796191, 1061407, 2898950]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwi : q19d 0 q12n qce q184 13 := by
  apply q1y (witnesses := qg3) (cut := q13d)
  · unfold qkh; decide +kernel
  · exact q9 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qkh; decide +kernel
  · exact q6y (old := qcd) (by decide +kernel)
  · exact qtp
  · decide +kernel
def q136 : Nat := 0x34d
abbrev qzu : Nat := q19x &&& q136
abbrev qal : List Nat := q6h q136 q19v [0, 6, 8, 9, 1]
def q11a : (Nat × Nat × List Nat × Nat × Nat) := (1, q136, qal, 4, qzu)
def qze : List (Nat × Nat × List Nat × Nat × Nat) := []
def qye : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def qmz : (Nat × Nat) := (0x30240609030000600, 4)
def qda := q72 qal []
def qqu : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x2 0x1903 4 2 5 1 1 2
def q16t : (Nat → Nat × Nat) := fun i => qih 2 7 0x240c i
def q10y := qek q136 4 (qhu qal 0xcc033 0xa50a5 4) 3 q16t
def qn2 := qri q136 qal 3 1 q16t
def qhq : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qwo := qr5 qhq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxt : qjs q136 qzu 36 qwo := q74 (by decide +kernel)
def qxr := qel q136 qzu qye (q6n qzu qze) 2 qn2 qwo qqu qmz q10y
def qou (token : Nat) : Bool :=
  let s := qpa qal 3 1 token
  !q8w qda s.2.2.1 || qru q136 qzu qye (q6n qzu qze) s ||
  q19k 2 qn2 qwo qqu 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa8 : ql8 0 32 qou = true := by decide +kernel
theorem qr8 : qb1 q136 qzu qye (q6n qzu qze) qda (q19k 2 qn2 qwo qqu 0) qal 3 1 = true := qa8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkq : ql8 0 2 qxr = true := by decide +kernel
theorem qko : ql8 0 2 qxr = true := qkq
theorem qsq : q19l qze := show q19l [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsl : q19d 1 q136 qal qzu 4 := by
  apply qhx _ _ _ _ qxt _ _ _ (q69 (by decide) q17l) qsq _ qr8 qko
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q16s : Nat := 0x140000145
abbrev q146 : Nat := q19x &&& q16s
abbrev qbu : List Nat := q6h q16s q19v [0, 1, 6, 8, 5]
def qz2 : (Nat × Nat × List Nat × Nat × Nat) := (1, q16s, qbu, 4, q146)
def q10e (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e285f75c6da6585d65544d24503ce34c2ca247780146103802048 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyl : q19d 1 q16s qbu q146 4 := by
  apply q7 q10e qsl
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q172 : Nat := 0x28a00a000
abbrev q175 : Nat := q19x &&& q172
abbrev q9q : List Nat := q6h q172 q19v [2, 4, 7, 9, 5]
def q17m : (Nat × Nat × List Nat × Nat × Nat) := (1, q172, q9q, 4, q175)
def q15h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e281e75c6985d65544d245038c2ca2481c614464d0df0816cf021 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv5 : q19d 1 q172 q9q q175 4 := by
  apply q7 q15h qsl
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q125 : Nat := 0x2c02c0000
abbrev q18b : Nat := q19x &&& q125
abbrev qaj : List Nat := q6h q125 q19v [3, 6, 7, 9, 5]
def q139 : (Nat × Nat × List Nat × Nat × Nat) := (1, q125, qaj, 4, q18b)
def q14f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e281d71b6996175944503ce34c2ca2481c614485e0df081552013 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvj : q19d 1 q125 qaj q18b 4 := by
  apply q7 q14f qsl
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q11r : Nat := 0x451000011
abbrev q162 : Nat := q19x &&& q11r
abbrev qag : List Nat := q6h q11r q19v [0, 4, 6, 10, 5]
def q17s : (Nat × Nat × List Nat × Nat × Nat) := (1, q11r, qag, 4, q162)
def q153 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e181f75b6995d65544d24503ce34c2ca2481c67801580c288405c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyr : q19d 1 q11r qag q162 4 := by
  apply q7 q153 qsl
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q17c : Nat := 0x451000440
abbrev q137 : Nat := q19x &&& q17c
abbrev qc1 : List Nat := q6h q17c q19v [1, 4, 6, 10, 5]
def q120 : (Nat × Nat × List Nat × Nat × Nat) := (1, q17c, qc1, 4, q137)
def q12y (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e181f75b6995d65544d24503ce34c2c920714470a0e208160601e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtt : q19d 1 q17c qc1 q137 4 := by
  apply q7 q12y qsl
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q16q : Nat := 0x3cf
abbrev q105 : Nat := q19x &&& q16q
abbrev qbe : List Nat := q6h q16q q19v [0, 6, 7, 8, 9, 1]
def qz3 : List (Nat × Nat × List Nat × Nat × Nat) := [q11a]
def qum : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 8, 9, 0, 0, 0, 0, 0, 0, 0, 2, 3, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def qpt : (Nat × Nat) := (0x0, 0)
def qg9 := q72 qbe []
def qvz : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x0 0x0 2 1 1 1 1 1
def q12i : (Nat → Nat × Nat) := fun _ => (0,0)
def q11x := qek q16q 0 (qhu qbe 0x0 0x0 0) 4 q12i
def qlr := qri q16q qbe 4 1 q12i
def qgf : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qy9 := qr5 qgf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxx : qjs q16q q105 36 qy9 := q74 (by decide +kernel)
def qrc := qel q16q q105 qum (q6n q105 qz3) 0 qlr qy9 qvz qpt q11x
def qnd (token : Nat) : Bool :=
  let s := qpa qbe 4 1 token
  !q8w qg9 s.2.2.1 || qru q16q q105 qum (q6n q105 qz3) s ||
  q19k 0 qlr qy9 qvz 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9o : ql8 0 64 qnd = true := by decide +kernel
theorem qqv : qb1 q16q q105 qum (q6n q105 qz3) qg9 (q19k 0 qlr qy9 qvz 0) qbe 4 1 = true := q9o
theorem qmu : ql8 0 0 qrc = true := rfl
theorem qtx : q19l qz3 := qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qsl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyc : q19d 1 q16q qbe q105 5 := by
  apply qhx _ _ _ _ qxx _ _ _ (q69 (by decide) q14d) qtx _ qqv qmu
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [qz3, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q11g : Nat := 0xc00c3003
abbrev q15b : Nat := q19x &&& q11g
abbrev qbi : List Nat := q6h q11g q19v [0, 2, 3, 6, 7, 5]
def q123 : (Nat × Nat × List Nat × Nat × Nat) := (1, q11g, qbi, 5, q15b)
def q13g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e286075c6da6585d65544503ce2ca2481c61444cd05f0c248c01e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvo : q19d 1 q11g qbi q15b 5 := by
  apply q7 q13g qyc
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q13z : Nat := 0xc3003003
abbrev q104 : Nat := q19x &&& q13z
abbrev qb9 : List Nat := q6h q13z q19v [0, 2, 4, 6, 7, 5]
def q18e : (Nat × Nat × List Nat × Nat × Nat) := (1, q13z, qb9, 5, q104)
def q148 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e286075c6da5d65544d24503ce2ca2481c614464d05f0c260c01e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq6 : q19d 1 q13z qb9 q104 5 := by
  apply q7 q148 qyc
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q12f : Nat := 0x28028a280
abbrev q10w : Nat := q19x &&& q12f
abbrev qaq : List Nat := q6h q12f q19v [1, 2, 3, 7, 9, 5]
def q10o : (Nat × Nat × List Nat × Nat × Nat) := (1, q12f, qaq, 5, q10w)
def q18f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e281e75c6da6585d651245038c2ca2061440c24cd1df04054f261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsu : q19d 1 q12f qaq q10w 5 := by
  apply q7 q18f qyc
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q17a : Nat := 0x451000451
abbrev qz7 : Nat := q19x &&& q17a
abbrev qay : List Nat := q6h q17a q19v [0, 1, 4, 6, 10, 5]
def q16h : (Nat × Nat × List Nat × Nat × Nat) := (1, q17a, qay, 5, qz7)
def q11h : List (Nat × Nat × List Nat × Nat × Nat) := [q17s, q120]
def qtu : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 10, 28, 30, 0, 0, 0, 0, 0, 0, 0, 0, 6, 24, 4, 34, 6, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def qps : (Nat × Nat) := (0x0, 0)
def qf3 := q72 qay []
def qsz : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x0 0x0 2 1 1 1 1 1
def q17q : (Nat → Nat × Nat) := fun _ => (0,0)
def q107 := qek q17a 0 (qhu qay 0x0 0x0 0) 4 q17q
def qo0 := qri q17a qay 4 1 q17q
def qgd : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qqf := qr5 qgd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq0 : qjs q17a qz7 36 qqf := q74 (by decide +kernel)
def qt3 := qel q17a qz7 qtu (q6n qz7 q11h) 0 qo0 qqf qsz qps q107
def qmt (token : Nat) : Bool :=
  let s := qpa qay 4 1 token
  !q8w qf3 s.2.2.1 || qru q17a qz7 qtu (q6n qz7 q11h) s ||
  q19k 0 qo0 qqf qsz 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qaf : ql8 0 64 qmt = true := by decide +kernel
theorem qvn : qb1 q17a qz7 qtu (q6n qz7 q11h) qf3 (q19k 0 qo0 qqf qsz 0) qay 4 1 = true := qaf
theorem qmf : ql8 0 0 qt3 = true := rfl
theorem qw0 : q19l q11h := qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qtt) qyr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvi : q19d 1 q17a qay qz7 5 := by
  apply qhx _ _ _ _ qq0 _ _ _ (q69 (by decide) q15n) qw0 _ qvn qmf
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [q11h, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q11d : Nat := 0x6db000000
abbrev q103 : Nat := q19x &&& q11d
abbrev qbb : List Nat := q6h q11d q19v [4, 6, 7, 9, 10, 5]
def q170 : (Nat × Nat × List Nat × Nat × Nat) := (1, q11d, qbb, 5, q103)
def q177 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e281d69c5e159551b4d24503ce34c2ca2481de1851180df081019 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxg : q19d 1 q11d qbb q103 5 := by
  apply q7 q177 qvi
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qz4 : Nat := 0x25965
abbrev q12g : Nat := q19x &&& qz4
abbrev qby : List Nat := q6h qz4 q19v [0, 1, 6, 8, 11, 2]
def q185 : (Nat × Nat × List Nat × Nat × Nat) := (1, qz4, qby, 6, q12g)
def q17i : List (Nat × Nat × List Nat × Nat × Nat) := []
def qso : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 8, 11, 17, 0, 0, 0, 0, 0, 0, 0, 0, 6, 2, 5, 12, 14, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def qmr : (Nat × Nat) := (0x70441811028440c0b0282c1c08030200408060000c00028000400, 12)
def qep := q72 qby []
def qrk : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0xe10000c2b10000a1009109 0x5328bb1c381c36241b280828483ac039a0368035402e282d201b1017000f 8 4 11 4 1 4
def q17k : (Nat → Nat × Nat) := fun i => qih 4 15 0xca281d002e0038f891816801b0650605c014080f0 i
def q182 := qek qz4 12 (qhu qby 0xe00f8007000f1f000f 0xc4828285152c124293 12) 5 q17k
def qns := qri qz4 qby 5 1 q17k
def qh8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e28607de75c6da6585d65544d22103ce3422ca2511c51840cc040 6 i.val)
def q6u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e28607de75c6da6585d65544d22103ce3422ca2511c51840cc040 6 i.val)
def qge : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffdee9b, 0), (0x20, 1), (0x100, 9), (0x4, 10)], [(0x40, 1), (0x20000, 9), (0x1000, 10)])], qh8, q6u)]
def qr7 := qr5 qge
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs0 : qjs qz4 q12g 36 qr7 := q74 (by decide +kernel)
def qxw := qel qz4 q12g qso (q6n q12g q17i) 11 qns qr7 qrk qmr q182
def qln (token : Nat) : Bool :=
  let s := qpa qby 5 1 token
  !q8w qep s.2.2.1 || qru qz4 q12g qso (q6n q12g q17i) s ||
  q19k 11 qns qr7 qrk 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9j : ql8 0 64 qln = true := by decide +kernel
theorem qw1 : qb1 qz4 q12g qso (q6n q12g q17i) qep (q19k 11 qns qr7 qrk 0) qby 5 1 = true := q9j
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qky : ql8 0 11 qxw = true := by decide +kernel
theorem qp4 : ql8 0 11 qxw = true := qky
theorem qvs : q19l q17i := show q19l [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyu : q19d 1 qz4 qby q12g 6 := by
  apply qhx _ _ _ _ qs0 _ _ _ (q69 (by decide) q10u) qvs _ qw1 qp4
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q109 : Nat := 0x15000555
abbrev q17x : Nat := q19x &&& q109
abbrev qa3 : List Nat := q6h q109 q19v [0, 1, 6, 8, 10, 4]
def q14k : (Nat × Nat × List Nat × Nat × Nat) := (1, q109, qa3, 6, q17x)
def q115 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e28607de75b65759551349140f70e35a31828b2481c61050c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqb : q19d 1 q109 qa3 q17x 6 := by
  apply q7 q115 qyu
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q132 : Nat := 0x19000659
abbrev q159 : Nat := q19x &&& q132
abbrev q9x : List Nat := q6h q132 q19v [0, 1, 6, 9, 10, 4]
def q10n : (Nat × Nat × List Nat × Nat × Nat) := (1, q132, q9x, 6, q159)
def q17t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e28607de75a65759551349140f70e35b31828b2091c6105083040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qut : q19d 1 q132 q9x q159 6 := by
  apply q7 q17t qyu
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q16d : Nat := 0x31031031
abbrev q11m : Nat := q19x &&& q16d
abbrev qbn : List Nat := q6h q16d q19v [0, 2, 6, 10, 11, 4]
def q13a : (Nat × Nat × List Nat × Nat × Nat) := (1, q16d, qbn, 6, q11m)
def qzx (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e28607de6da65759551348f38d44b29024c7481dc198143084040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsn : q19d 1 q16d qbn q11m 6 := by
  apply q7 qzx qyu
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q14q : Nat := 0x1c00001c7
abbrev qzr : Nat := q19x &&& q14q
abbrev qbt : List Nat := q6h q14q q19v [0, 1, 6, 7, 8, 5]
def q11f : (Nat × Nat × List Nat × Nat × Nat) := (1, q14q, qbt, 6, qzr)
def q147 : List (Nat × Nat × List Nat × Nat × Nat) := []
def qv9 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 8, 30, 0, 0, 0, 0, 0, 0, 0, 6, 2, 31, 32, 6, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def qnf : (Nat × Nat) := (0x100783e1e0307840080302004080f81c0c070f8040401030000400, 12)
def qdk := q72 qbt []
def qsj : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0xe100d1000000c100a29109 0x50104628201c901c10100824b03a483938363035982ea82d281b1817000f 8 4 11 4 1 4
def q12v : (Nat → Nat × Nat) := fun i => qih 4 15 0x4281c8628806c00d400d801c402e0040812080f0 i
def q15q := qek q14q 12 (qhu qbt 0xe001c003ce031f000f 0xd28945428292292045 12) 5 q12v
def qm4 := qri q14q qbt 5 1 q12v
def qh0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e286008875c6da6585d65544d24503ce34c2ca25e0061440df047 6 i.val)
def q67 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e286008875c6da6585d65544d24503ce34c2ca25e0061440df047 6 i.val)
def qgx : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xf3ffffe7a, 0), (0x1, 7), (0x100, 22), (0x4, 29)], [(0x80, 7), (0x40000000, 22), (0x80000000, 29)])], qh0, q67)]
def qt6 := qr5 qgx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrz : qjs q14q qzr 36 qt6 := q74 (by decide +kernel)
def qrp := qel q14q qzr qv9 (q6n qzr q147) 11 qm4 qt6 qsj qnf q15q
def qpk (token : Nat) : Bool :=
  let s := qpa qbt 5 1 token
  !q8w qdk s.2.2.1 || qru q14q qzr qv9 (q6n qzr q147) s ||
  q19k 11 qm4 qt6 qsj 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qd4 : ql8 0 64 qpk = true := by decide +kernel
theorem qwu : qb1 q14q qzr qv9 (q6n qzr q147) qdk (q19k 11 qm4 qt6 qsj 0) qbt 5 1 = true := qd4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpq : ql8 0 11 qrp = true := by decide +kernel
theorem qnz : ql8 0 11 qrp = true := qpq
theorem qxc : q19l q147 := show q19l [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq2 : q19d 1 q14q qbt qzr 6 := by
  apply qhx _ _ _ _ qrz _ _ _ (q69 (by decide) q10s) qxc _ qwu qnz
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · intro b h; exact False.elim (List.not_mem_nil h)
def q15d : Nat := 0x1c00071c0
abbrev q12a : Nat := q19x &&& q15d
abbrev q9m : List Nat := q6h q15d q19v [1, 2, 6, 7, 8, 5]
def q13k : (Nat × Nat × List Nat × Nat × Nat) := (1, q15d, q9m, 6, q12a)
def q10t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e285d71b69961759551349140f34b28e24c1c51080c67c206001e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu7 : q19d 1 q15d q9m q12a 6 := by
  apply q7 q10t qyu
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qzc : Nat := 0x2c000b00b
abbrev q13x : Nat := q19x &&& qzc
abbrev qb2 : List Nat := q6h qzc q19v [0, 2, 6, 7, 9, 5]
def q142 : (Nat × Nat × List Nat × Nat × Nat) := (1, qzc, qb2, 6, q13x)
def q110 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e280f30d75c6da6585d65544d245038b2892071a179f144083001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw5 : q19d 1 qzc qb2 q13x 6 := by
  apply q7 q110 qq2
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q12e : Nat := 0x2c02c000b
abbrev q11l : Nat := q19x &&& q12e
abbrev qad : List Nat := q6h q12e q19v [0, 3, 6, 7, 9, 5]
def q12b : (Nat × Nat × List Nat × Nat × Nat) := (1, q12e, qad, 6, q11l)
def qzm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e281549375c6da6585d651140f38d30b2892071a179f144083001 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qup : q19d 1 q12e qad q11l 6 := by
  apply q7 qzm qq2
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q12c : Nat := 0x2c02c02c0
abbrev q14w : Nat := q19x &&& q12c
abbrev qae : List Nat := q6h q12c q19v [1, 3, 6, 7, 9, 5]
def q16l : (Nat × Nat × List Nat × Nat × Nat) := (1, q12c, qae, 6, q14w)
def q16k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e281255375c6da6585d651140f38d30b2881440de85f081006247 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qte : q19d 1 q12c qae q14w 6 := by
  apply q7 q16k qq2
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q15g : Nat := 0x34000034d
abbrev q15l : Nat := q19x &&& q15g
abbrev qak : List Nat := q6h q15g q19v [0, 1, 6, 8, 9, 5]
def qzo : (Nat × Nat × List Nat × Nat × Nat) := (1, q15g, qak, 6, q15l)
def q17f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e27c280875c6da6585d65544d24503ce34c2ca1c0786144043849 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvv : q19d 1 q15g qak q15l 6 := by
  apply q7 q17f qq2
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q141 : Nat := 0x4c00004d3
abbrev q14y : Nat := q19x &&& q141
abbrev qbl : List Nat := q6h q141 q19v [0, 1, 6, 7, 10, 5]
def q12x : (Nat × Nat × List Nat × Nat × Nat) := (1, q141, qbl, 6, q14y)
def q160 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e18227de75c6da6585d65544d24503ce34c2c920a1c6143084040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs3 : q19d 1 q141 qbl q14y 6 := by
  apply q7 q160 qq2
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qzt : Nat := 0x4d3000013
abbrev q17g : Nat := q19x &&& qzt
abbrev qcu : List Nat := q6h qzt q19v [0, 4, 6, 7, 10, 5]
def qz5 : (Nat × Nat × List Nat × Nat × Nat) := (1, qzt, qcu, 6, q17g)
def q14v (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e18227de75b69759551349140f38d30b28920719c658143084040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx1 : q19d 1 qzt qcu q17g 6 := by
  apply q7 q14v qq2
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qzz : Nat := 0x555000540
abbrev q179 : Nat := q19x &&& qzz
abbrev qc8 : List Nat := q6h qzz q19v [1, 4, 6, 8, 10, 5]
def q10f : (Nat × Nat × List Nat × Nat × Nat) := (1, qzz, qc8, 6, q179)
def q101 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e17dd6d95d65544d24503ce34c70b25a1d82851080c688206001e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu2 : q19d 1 qzz qc8 q179 6 := by
  apply q7 q101 qyu
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q18a : Nat := 0x640000659
abbrev q13u : Nat := q19x &&& q18a
abbrev qbc : List Nat := q6h q18a q19v [0, 1, 6, 9, 10, 5]
def q106 : (Nat × Nat × List Nat × Nat × Nat) := (1, q18a, qbc, 6, q13u)
def qzf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e07c488a75c6da6585d65544d24503ce34c2c81c0786142043849 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrn : q19d 1 q18a qbc q13u 6 := by
  apply q7 qzf qq2
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q13f : Nat := 0x659000019
abbrev q15o : Nat := q19x &&& q13f
abbrev qbd : List Nat := q6h q13f q19v [0, 4, 6, 9, 10, 5]
def q13y : (Nat × Nat × List Nat × Nat × Nat) := (1, q13f, qbd, 6, q15o)
def q13n (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e07dd6995d65544d24503ce34c84b28325b7881c019888508405c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsa : q19d 1 q13f qbd q15o 6 := by
  apply q7 q13n qyu
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q121 : Nat := 0x659000640
abbrev q138 : Nat := q19x &&& q121
abbrev q9p : List Nat := q6h q121 q19v [1, 4, 6, 9, 10, 5]
def q13c : (Nat × Nat × List Nat × Nat × Nat) := (1, q121, q9p, 6, q138)
def q158 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e07d86dc75a65759551349140f38d30b2071440de86208100624a 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quz : q19d 1 q121 q9p q138 6 := by
  apply q7 q158 qq2
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q11y : Nat := 0x69a01a000
abbrev qza : Nat := q19x &&& q11y
abbrev q9t : List Nat := q6h q11y q19v [2, 4, 7, 9, 10, 5]
def q16g : (Nat × Nat × List Nat × Nat × Nat) := (1, q11y, q9t, 6, qza)
def q17b (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e079d6985d65544d244e30b2897081d01a264510d0df6c204f021 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtb : q19d 1 q11y q9t qza 6 := by
  apply q7 q17b qyu
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q16j : Nat := 0x279e7
abbrev q16c : Nat := q19x &&& q16j
abbrev qbq : List Nat := q6h q16j q19v [0, 1, 6, 7, 8, 11, 2]
def q10h : List (Nat × Nat × List Nat × Nat × Nat) := [q185]
def qxa : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 8, 11, 13, 17, 0, 0, 0, 0, 0, 6, 2, 5, 12, 14, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def qo6 : (Nat × Nat) := (0x1c11060440a1107034180d0282c1c080302004080301c0a01010041800030000a00, 15)
def qeo := q72 qbq []
def qz1 : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x1c8000c5104 0x59342034333410317077607640750037 7 3 12 3 1 3
def q15v : (Nat → Nat × Nat) := fun i => qih 4 16 0x7700760934507503341034203110370 i
def q17r := qek q16j 15 (qhu qbq 0x1f00390001c01870001c1f0001f 0x1b410908c948000092980511259 15) 6 q15v
def qku := qri q16j qbq 6 1 q15v
def qhl : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qxb := qr5 qhl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qth : qjs q16j q16c 36 qxb := q74 (by decide +kernel)
def qrj := qel q16j q16c qxa (q6n q16c q10h) 8 qku qxb qz1 qo6 q17r
def qkv (token : Nat) : Bool :=
  let s := qpa qbq 6 1 token
  !q8w qeo s.2.2.1 || qru q16j q16c qxa (q6n q16c q10h) s ||
  q19k 8 qku qxb qz1 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb7 : ql8 0 64 qkv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7x : ql8 64 64 qkv = true := by decide +kernel
theorem q5v : ql8 0 128 qkv = true := (@q66 0 64 64 qkv qb7 q7x)
theorem qyj : qb1 q16j q16c qxa (q6n q16c q10h) qeo (q19k 8 qku qxb qz1 0) qbq 6 1 = true := q5v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmp : ql8 0 8 qrj = true := by decide +kernel
theorem qlv : ql8 0 8 qrj = true := qmp
theorem que : q19l q10h := qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qyu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq3 : q19d 1 q16j qbq q16c 7 := by
  apply qhx _ _ _ _ qth _ _ _ (q69 (by decide) qv4) que _ qyj qlv
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [q10h, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q131 : Nat := 0x1b0006db
abbrev q189 : Nat := q19x &&& q131
abbrev qbm : List Nat := q6h q131 q19v [0, 1, 6, 7, 9, 10, 4]
def q16y : (Nat × Nat × List Nat × Nat × Nat) := (1, q131, qbm, 7, q189)
def qz6 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e28607de75a5d65544d24503ce70d31b65828b2091c6105083040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz0 : q19d 1 q131 qbm q189 7 := by
  apply q7 qz6 qq3
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q130 : Nat := 0x1c00071c7
abbrev q17w : Nat := q19x &&& q130
abbrev qba : List Nat := q6h q130 q19v [0, 1, 2, 6, 7, 8, 5]
def qzb : List (Nat × Nat × List Nat × Nat × Nat) := [q11f, q13k]
def qst : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 13, 8, 30, 0, 0, 0, 0, 0, 0, 6, 12, 2, 14, 31, 32, 6, 6, 6, 6, 6, 6], rfl⟩
def qp2 : (Nat × Nat) := (0x0, 0)
def qeh := q72 qba []
def qq4 : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x0 0x0 2 1 1 1 1 1
def q14m : (Nat → Nat × Nat) := fun _ => (0,0)
def q12u := qek q130 0 (qhu qba 0x0 0x0 0) 6 q14m
def qmi := qri q130 qba 6 1 q14m
def qhs : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qwy := qr5 qhs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr2 : qjs q130 q17w 36 qwy := q74 (by decide +kernel)
def quw := qel q130 q17w qst (q6n q17w qzb) 0 qmi qwy qq4 qp2 q12u
def qng (token : Nat) : Bool :=
  let s := qpa qba 6 1 token
  !q8w qeh s.2.2.1 || qru q130 q17w qst (q6n q17w qzb) s ||
  q19k 0 qmi qwy qq4 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qc9 : ql8 0 64 qng = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7m : ql8 64 64 qng = true := by decide +kernel
theorem q63 : ql8 0 128 qng = true := (@q66 0 64 64 qng qc9 q7m)
theorem quf : qb1 q130 q17w qst (q6n q17w qzb) qeh (q19k 0 qmi qwy qq4 0) qba 6 1 = true := q63
theorem qm9 : ql8 0 0 quw = true := rfl
theorem qxj : q19l qzb := qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qu7) qq2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxk : q19d 1 q130 qba q17w 7 := by
  apply qhx _ _ _ _ qr2 _ _ _ (q69 (by decide) qv7) qxj _ quf qm9
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [qzb, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q180 : Nat := 0x1c01c01c7
abbrev q12d : Nat := q19x &&& q180
abbrev qcv : List Nat := q6h q180 q19v [0, 1, 3, 6, 7, 8, 5]
def q150 : (Nat × Nat × List Nat × Nat × Nat) := (1, q180, qcv, 7, q12d)
def q133 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e28607de75c6da6585d655140f38d3144d22ca2481c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw7 : q19d 1 q180 qcv q12d 7 := by
  apply q7 q133 qxk
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q11i : Nat := 0x34000d34d
abbrev q168 : Nat := q19x &&& q11i
abbrev qat : List Nat := q6h q11i q19v [0, 1, 2, 6, 8, 9, 5]
def q16b : List (Nat × Nat × List Nat × Nat × Nat) := [qzo]
def qr0 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 8, 9, 30, 33, 0, 0, 0, 0, 0, 0, 0, 6, 12, 2, 14, 3, 15, 32, 6, 6, 6, 6, 6], rfl⟩
def qmy : (Nat × Nat) := (0x100841e2101884401e060780c1e078240c09018241c08060200c08060000c00018000400, 16)
def qfe := q72 qat []
def qwd : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x10400000e5184 0x182810684c78614041a40f671cca35805b 7 3 10 4 1 3
def q13t : (Nat → Nat × Nat) := fun i => qih 4 14 0x7b01cc02861ac31e10a0434206845b0 i
def q15c := qek q11i 16 (qhu qat 0xfc00e38000701c0f000003f0000f 0x9000628290410d3c4a6805142083 16) 6 q13t
def qkt := qri q11i qat 6 1 q13t
def qhe : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qre := qr5 qhe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs9 : qjs q11i q168 36 qre := q74 (by decide +kernel)
def qss := qel q11i q168 qr0 (q6n q168 q16b) 9 qkt qre qwd qmy q15c
def qlf (token : Nat) : Bool :=
  let s := qpa qat 6 1 token
  !q8w qfe s.2.2.1 || qru q11i q168 qr0 (q6n q168 q16b) s ||
  q19k 9 qkt qre qwd 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9k : ql8 0 64 qlf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8h : ql8 64 64 qlf = true := by decide +kernel
theorem q6v : ql8 0 128 qlf = true := (@q66 0 64 64 qlf q9k q8h)
theorem qu3 : qb1 q11i q168 qr0 (q6n q168 q16b) qfe (q19k 9 qkt qre qwd 0) qat 6 1 = true := q6v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnk : ql8 0 9 qss = true := by decide +kernel
theorem qpf : ql8 0 9 qss = true := qnk
theorem qx9 : q19l q16b := qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qvv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvh : q19d 1 q11i qat q168 7 := by
  apply qhx _ _ _ _ qs9 _ _ _ (q69 (by decide) qwe) qx9 _ qu3 qpf
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [q16b, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q15p : Nat := 0x34034034d
abbrev q155 : Nat := q19x &&& q15p
abbrev qcx : List Nat := q6h q15p q19v [0, 1, 3, 6, 8, 9, 5]
def q14s : (Nat × Nat × List Nat × Nat × Nat) := (1, q15p, qcx, 7, q155)
def q12s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e28607de75c6da6585d64d140f38d5543122ca2481c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr6 : q19d 1 q15p qcx q155 7 := by
  apply q7 q12s qvh
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q124 : Nat := 0x3c000f3c0
abbrev qzk : Nat := q19x &&& q124
abbrev qbw : List Nat := q6h q124 q19v [1, 2, 6, 7, 8, 9, 5]
def qzn : (Nat × Nat × List Nat × Nat × Nat) := (1, q124, qbw, 7, qzk)
def q13p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e274c19e71b69961759551349140b28e2201440cd1df08100f261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvp : q19d 1 q124 qbw qzk 7 := by
  apply q7 q13p qxk
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q10z : Nat := 0x3c03c000f
abbrev q14t : Nat := q19x &&& q10z
abbrev q9n : List Nat := q6h q10z q19v [0, 3, 6, 7, 8, 9, 5]
def q13h : (Nat × Nat × List Nat × Nat × Nat) := (1, q10z, q9n, 7, q14t)
def q11p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e201275e71b69961759140f38d30b0942a02480531df1850d5121 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtz : q19d 1 q10z q9n q14t 7 := by
  apply q7 q11p qvh
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q13q : Nat := 0x3c03c03c0
abbrev q14g : Nat := q19x &&& q13q
abbrev qcg : List Nat := q6h q13q q19v [1, 3, 6, 7, 8, 9, 5]
def q157 : (Nat × Nat × List Nat × Nat × Nat) := (1, q13q, qcg, 7, q14g)
def q17u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e275219e71b69961759140f38d30b2942201440d31df081015261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq7 : q19d 1 q13q qcg q14g 7 := by
  apply q7 q17u qxk
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q18h : Nat := 0x4d30004d3
abbrev q154 : Nat := q19x &&& q18h
abbrev qb0 : List Nat := q6h q18h q19v [0, 1, 4, 6, 7, 10, 5]
def q11s : (Nat × Nat × List Nat × Nat × Nat) := (1, q18h, qb0, 7, q154)
def q12o : List (Nat × Nat × List Nat × Nat × Nat) := [q12x, qz5, q120]
def qwn : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 25, 10, 28, 30, 0, 0, 0, 0, 0, 6, 24, 4, 31, 34, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def qno : (Nat × Nat) := (0x110783e1e0c078441c0c070081c0c0643e070f80408010c0000800, 12)
def qfv := q72 qb0 []
def qyq : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x69000005392020b20001104 0x601c531e482a4010281c2b1c362a202a162a0b1d5879387118690059 7 3 11 4 1 3
def q178 : (Nat → Nat × Nat) := fun i => qih 4 15 0x1cc0f20c7a015401080e218a918e282a40d218a858e88590 i
def q15a := qek q18h 12 (qhu qb0 0xe001c003ce031e001000f 0xd189454182a22a2000045 12) 6 q178
def qn7 := qri q18h qb0 6 1 q178
def qho : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qwf := qr5 qho
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qul : qjs q18h q154 36 qwf := q74 (by decide +kernel)
def qx0 := qel q18h q154 qwn (q6n q154 q12o) 13 qn7 qwf qyq qno q15a
def qon (token : Nat) : Bool :=
  let s := qpa qb0 6 1 token
  !q8w qfv s.2.2.1 || qru q18h q154 qwn (q6n q154 q12o) s ||
  q19k 13 qn7 qwf qyq 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa6 : ql8 0 64 qon = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7n : ql8 64 64 qon = true := by decide +kernel
theorem q65 : ql8 0 128 qon = true := (@q66 0 64 64 qon qa6 q7n)
theorem qua : qb1 q18h q154 qwn (q6n q154 q12o) qfv (q19k 13 qn7 qwf qyq 0) qb0 6 1 = true := q65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qor : ql8 0 13 qx0 = true := by decide +kernel
theorem qoj : ql8 0 13 qx0 = true := qor
theorem qxe : q19l q12o := qds (qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qtt) qx1) qs3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqa : q19d 1 q18h qb0 q154 7 := by
  apply qhx _ _ _ _ qul _ _ _ (q69 (by decide) qwz) qxe _ qua qoj
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [q12o, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q16n : Nat := 0x4d3013013
abbrev q14x : Nat := q19x &&& q16n
abbrev qcq : List Nat := q6h q16n q19v [0, 2, 4, 6, 7, 10, 5]
def q166 : (Nat × Nat × List Nat × Nat × Nat) := (1, q16n, qcq, 7, q14x)
def qzq (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e18227de75b6975955134913ce2ca25034c20719c658143084040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr1 : q19d 1 q16n qcq q14x 7 := by
  apply q7 qzq qxk
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def q122 : Nat := 0x555000555
abbrev q113 : Nat := q19x &&& q122
abbrev q9i : List Nat := q6h q122 q19v [0, 1, 4, 6, 8, 10, 5]
def q10x : List (Nat × Nat × List Nat × Nat × Nat) := [q14k, q10f, qz2, q17s]
def qql : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 8, 10, 28, 30, 0, 0, 0, 0, 0, 0, 0, 6, 24, 2, 26, 4, 32, 34, 6, 6, 6, 6, 6], rfl⟩
def qme : (Nat × Nat) := (0x11078401e0c0780c1e11070341c0c070440a030283408030200408, 12)
def qfp := q72 q9i []
def qun : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x288093040395401084 0x9ca0f8e1010205050a46088412407c60d8417001e 7 3 10 4 1 3
def q12k : (Nat → Nat × Nat) := fun i => qih 4 14 0xca243e0c71c3600a4c284044c2e004841e0 i
def q108 := qek q122 12 (qhu q9i 0xf000f8007f000e001f000 0xc9089044532a26410a001 12) 6 q12k
def qma := qri q122 q9i 6 1 q12k
def qh3 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qt5 := qr5 qh3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwh : qjs q122 q113 36 qt5 := q74 (by decide +kernel)
def qxz := qel q122 q113 qql (q6n q113 q10x) 10 qma qt5 qun qme q108
def qoe (token : Nat) : Bool :=
  let s := qpa q9i 6 1 token
  !q8w qfp s.2.2.1 || qru q122 q113 qql (q6n q113 q10x) s ||
  q19k 10 qma qt5 qun 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qah : ql8 0 64 qoe = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8r : ql8 64 64 qoe = true := by decide +kernel
theorem q6d : ql8 0 128 qoe = true := (@q66 0 64 64 qoe qah q8r)
theorem qyt : qb1 q122 q113 qql (q6n q113 q10x) qfp (q19k 10 qma qt5 qun 0) q9i 6 1 = true := q6d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qlk : ql8 0 10 qxz = true := by decide +kernel
theorem qm3 : ql8 0 10 qxz = true := qlk
theorem qrt : q19l q10x := qds (qds (qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qyr) qyl) qu2) qqb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyz : q19d 1 q122 q9i q113 7 := by
  apply qhx _ _ _ _ qwh _ _ _ (q69 (by decide) qwq) qrt _ qyt qm3
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [q10x, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def q111 : Nat := 0x659000659
abbrev q13j : Nat := q19x &&& q111
abbrev qbx : List Nat := q6h q111 q19v [0, 1, 4, 6, 9, 10, 5]
def q13m : (Nat × Nat × List Nat × Nat × Nat) := (1, q111, qbx, 8, q13j)
def q10k : List (Nat × Nat × List Nat × Nat × Nat) := [q10n, q106, q13y, q13c, q16h]
def qyi : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 9, 10, 28, 30, 33, 0, 0, 0, 0, 0, 0, 6, 24, 3, 27, 4, 34, 6, 6, 6, 6, 6, 6], rfl⟩
def qp8 : (Nat × Nat) := (0x44210d884062111078301e03078061e11070361c0c0700c1c02070440a03028080a0182836090302408090182444000c0000c00020000600, 25)
def qdh := q72 qbx []
def qrf : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x8810008618030007e10007c17440000000000000006a50000006626416210006010005e15645410000005214c34a10000004814234010003e13a2000000362000000000341000321285014 0x2f01c5e020c4cd1818e2e02858c68a8c735ca06962856668a40d13b15266294a65490ca1198f2133440068718a0d18e1c63434638798d4eb151b62932654540a0a8091731e2c054500a0800e10028246684410078140c02818c50364d8581b090361006808078101a069360b26a10cd8199a0102a640ffb41fa703ead07bbe0ef4c1da003ad8073500df881ba3836a206b3e0be6017a502e9305b1c07e280dc38178001f 12 5 12 6 1 5
def q14p : (Nat → Nat × Nat) := fun i => qih 6 18 0x1fc0334b8c72e010bc0a2e07b018d2c334a4c72a034a41bc062a8d8a6332a8cca2331e8c1ac0334800d2005f018d5962a658d1c62964c71a32a64178031e500a94012540a1405b00cd0f0403c0a100283c0fc09362d8a0c0362c0dc0036200d0802f024d8193504cd81334040d0202a0407c0 i
def q15i := qek q111 25 (qhu qbx 0x7f0000007fc01c001e01e000f80f8000003fc000001f 0x48840424468a4c503210c64462460420109108442663 25) 7 q14p
def qpb := qri q111 qbx 7 1 q14p
def qh7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8c62607ca7400da6445d65544d24503ce34c2de8481e21586c205c 6 i.val)
def q73 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8c62607ca7400da6445d65544d24503ce34c2de8481e21586c205c 6 i.val)
def qhi : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0x9a6fff9a6, 0), (0x410, 20), (0x208, 24), (0x41, 28)], [(0x41000000, 20), (0x208000000, 24), (0x410000000, 28)])], qh7, q73)]
def qyy := qr5 qhi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwr : qjs q111 q13j 36 qyy := q74 (by decide +kernel)
def qtl := qel q111 q13j qyi (q6n q13j q10k) 51 qpb qyy qrf qp8 q15i
def qnm (token : Nat) : Bool :=
  let s := qpa qbx 7 1 token
  !q8w qdh s.2.2.1 || qru q111 q13j qyi (q6n q13j q10k) s ||
  q19k 51 qpb qyy qrf 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcs : ql8 0 64 qnm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8m : ql8 64 64 qnm = true := by decide +kernel
theorem q79 : ql8 0 128 qnm = true := (@q66 0 64 64 qnm qcs q8m)
theorem quk : qb1 q111 q13j qyi (q6n q13j q10k) qdh (q19k 51 qpb qyy qrf 0) qbx 7 1 = true := q79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo5 : ql8 0 16 qtl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qj8 : ql8 16 16 qtl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qj1 : ql8 32 16 qtl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qi2 : ql8 48 3 qtl = true := by decide +kernel
theorem qh4 : ql8 0 51 qtl = true := (@q66 0 32 19 qtl (@q66 0 16 16 qtl qo5 qj8) (@q66 32 16 3 qtl qj1 qi2))
theorem qm2 : ql8 0 51 qtl = true := qh4
theorem qqx : q19l q10k := qds (qds (qds (qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qvi) quz) qsa) qrn) qut
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrm : q19d 1 q111 qbx q13j 8 := by
  apply qhx _ _ _ _ qwr _ _ _ (q69 (by decide) qr3) qqx _ quk qm2
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [q10k, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def qyd : Nat := 0x69a00069a
abbrev qtg : Nat := q19x &&& qyd
abbrev q7l : List Nat := q6h qyd q19v [0, 1, 4, 7, 9, 10, 5]
def qvc : (Nat × Nat × List Nat × Nat × Nat) := (1, qyd, q7l, 7, qtg)
def qyg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e079d6985d65544d24503ce34c70b2042a26461411df6c2003261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp1 : q19d 1 qyd q7l qtg 7 := by
  apply q7 qyg qq3
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qxm : Nat := 0x6c001b01b
abbrev qvy : Nat := q19x &&& qxm
abbrev q8p : List Nat := q6h qxm q19v [0, 2, 6, 7, 9, 10, 5]
def qsi : (Nat × Nat × List Nat × Nat × Nat) := (1, qxm, q8p, 7, qvy)
def qqe (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e000c75e71b69961759551349138b1102a224804d1df1850cf0a1 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qoc : q19d 1 qxm q8p qvy 7 := by
  apply q7 qqe qvh
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qvq : Nat := 0x6db00001b
abbrev qy8 : Nat := q19x &&& qvq
abbrev q98 : List Nat := q6h qvq q19v [0, 4, 6, 7, 9, 10, 5]
def qqo : (Nat × Nat × List Nat × Nat × Nat) := (1, qvq, q98, 8, qy8)
def qxl (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8df0607596a10d759b5544d24503ce34c2ca25e0081d81a210509c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnc : q19d 1 qvq q98 qy8 8 := by
  apply q7 qxl qrm
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qv0 : Nat := 0x6db0006c0
abbrev quj : Nat := q19x &&& qv0
abbrev q8d : List Nat := q6h qv0 q19v [1, 4, 6, 7, 9, 10, 5]
def qy2 : (Nat × Nat × List Nat × Nat × Nat) := (1, qv0, q8d, 7, quj)
def qxf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8d881d19e69c5d62a25544d24503ce34c2c81591031df09b040261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qoa : q19d 1 qv0 q8d quj 7 := by
  apply q7 qxf qqa
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qqh : Nat := 0x6db01b000
abbrev qtc : Nat := q19x &&& qqh
abbrev q7b : List Nat := q6h qqh q19v [2, 4, 6, 7, 9, 10, 5]
def qu0 : (Nat × Nat × List Nat × Nat × Nat) := (1, qqh, q7b, 7, qtc)
def qy0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8db80f76169c5d05a25544d244e2ca2481c615910d0df09804c01e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo3 : q19d 1 qqh q7b qtc 7 := by
  apply q7 qy0 qyz
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qw4 : Nat := 0xa69000a69
abbrev qrb : Nat := q19x &&& qw4
abbrev q7e : List Nat := q6h qw4 q19v [0, 1, 4, 6, 9, 11, 5]
def qts : (Nat × Nat × List Nat × Nat × Nat) := (1, qw4, q7e, 8, qrb)
def qtm (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8a38607de71d6da6585d65544d24503ce34c28b2481c61050c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp7 : q19d 1 qw4 q7e qrb 8 := by
  apply q7 qtm qrm
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qus : Nat := 0x2c02cb2cb
abbrev qsf : Nat := q19x &&& qus
abbrev q7d : List Nat := q6h qus q19v [0, 1, 2, 3, 6, 7, 9, 5]
def quv : (Nat × Nat × List Nat × Nat × Nat) := (1, qus, q7d, 8, qsf)
def qsw : List (Nat × Nat × List Nat × Nat × Nat) := [q12b, q16l, q123, q10o, q139]
def qow : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 13, 19, 9, 30, 33, 0, 0, 0, 0, 6, 12, 18, 3, 15, 21, 31, 6, 6, 6, 6, 6], rfl⟩
def qjb : (Nat × Nat) := (0x3e210a8841e21018843e1e060780c1e0a84c24130304c3e0d0a8241e090302406090f81c0c070f8040601090001800030000600, 23)
def q9b := q72 q7d []
def qnu : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x284009cc1c00007cba800006d32982b9588013691000011273001a47c07 0xdc07190105c043ac426e4f9a642d8ca3831c600d160284c0a32336480d906283ccd0a31c1c0a0602808070501c28ca8402a240785010140707328180a0401c08070d63630cd8b32a20ca03036040a950f3b83ae00e35036d10d3382ec00b3 9 3 12 5 1 3
def qyv : (Nat → Nat × Nat) := fun i => qih 5 17 0x93eb3215804320696010b814583cc01b60028981b4834c0c50f334785d818d8266c132a09952407926501328201410070a0384036080e080a821660 i
def qr9 := qek qus 23 (qhu q7d 0xfe0001e03c000787807000f01c000004000007e000003f 0x882140e234462085003624e41901048101009121080111 23) 7 qyv
def qil := qri qus q7d 7 1 qyv
def qen (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e27a07e175c6da6585d64944d545030e34f2ca0080431441821c9 6 i.val)
def q2s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e27a07e175c6da6585d64944d545030e34f2ca0080431441821c9 6 i.val)
def qdy : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xdbfdb6d34, 0), (0x40041008, 3), (0x2, 6), (0x1, 9)], [(0x200208040, 3), (0x80, 6), (0x200, 9)])], qen, q2s)]
def qnq := qr5 qdy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qm8 : qjs qus qsf 36 qnq := q74 (by decide +kernel)
def qof := qel qus qsf qow (q6n qsf qsw) 28 qil qnq qnu qjb qr9
def qj4 (token : Nat) : Bool :=
  let s := qpa q7d 7 1 token
  !q8w q9b s.2.2.1 || qru qus qsf qow (q6n qsf qsw) s ||
  q19k 28 qil qnq qnu 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q84 : ql8 0 64 qj4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q77 : ql8 64 64 qj4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2t : ql8 128 64 qj4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3f : ql8 192 64 qj4 = true := by decide +kernel
theorem q33 : ql8 0 256 qj4 = true := (@q66 0 128 128 qj4 (@q66 0 64 64 qj4 q84 q77) (@q66 128 64 64 qj4 q2t q3f))
theorem qp9 : qb1 qus qsf qow (q6n qsf qsw) q9b (q19k 28 qil qnq qnu 0) q7d 7 1 = true := q33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qj3 : ql8 0 16 qof = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgw : ql8 16 12 qof = true := by decide +kernel
theorem qev : ql8 0 28 qof = true := (@q66 0 16 12 qof qj3 qgw)
theorem qie : ql8 0 28 qof = true := qev
theorem qna : q19l qsw := qds (qds (qds (qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qvj) qsu) qvo) qte) qup
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmv : q19d 1 qus q7d qsf 8 := by
  apply qhx _ _ _ _ qm8 _ _ _ (q69 (by decide) qqg) qna _ qp9 qie
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [qsw, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def qqi : Nat := 0x35035d75
abbrev qti : Nat := q19x &&& qqi
abbrev q8s : List Nat := q6h qqi q19v [0, 1, 2, 6, 8, 10, 11, 4]
def qty : List (Nat × Nat × List Nat × Nat × Nat) := [q185, q14k, q13a]
def qpg : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 8, 10, 11, 17, 28, 29, 0, 0, 0, 0, 0, 6, 12, 2, 14, 4, 16, 5, 24, 26, 6, 6, 6], rfl⟩
def qjw : (Nat × Nat) := (0x0, 0)
def qbs := q72 q8s []
def qoo : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x0 0x0 2 1 1 1 1 1
def qvx : (Nat → Nat × Nat) := fun _ => (0,0)
def qwl := qek qqi 0 (qhu q8s 0x0 0x0 0) 7 qvx
def qjz := qri qqi q8s 7 1 qvx
def qes : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qlx := qr5 qes
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo8 : qjs qqi qti 36 qlx := q74 (by decide +kernel)
def qos := qel qqi qti qpg (q6n qti qty) 0 qjz qlx qoo qjw qwl
def qjm (token : Nat) : Bool :=
  let s := qpa q8s 7 1 token
  !q8w qbs s.2.2.1 || qru qqi qti qpg (q6n qti qty) s ||
  q19k 0 qjz qlx qoo 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8k : ql8 0 64 qjm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6f : ql8 64 64 qjm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q54 : ql8 128 64 qjm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q59 : ql8 192 64 qjm = true := by decide +kernel
theorem q4c : ql8 0 256 qjm = true := (@q66 0 128 128 qjm (@q66 0 64 64 qjm q8k q6f) (@q66 128 64 64 qjm q54 q59))
theorem qkx : qb1 qqi qti qpg (q6n qti qty) qbs (q19k 0 qjz qlx qoo 0) q8s 7 1 = true := q4c
theorem qja : ql8 0 0 qos = true := rfl
theorem qpv : q19l qty := qds (qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qsn) qqb) qyu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkw : q19d 1 qqi q8s qti 8 := by
  apply qhx _ _ _ _ qo8 _ _ _ (q69 (by decide) qyp) qpv _ qkx qja
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [qty, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def qtk : Nat := 0x5d70175c0
abbrev qsr : Nat := q19x &&& qtk
abbrev q8f : List Nat := q6h qtk q19v [1, 2, 4, 6, 7, 8, 10, 5]
def qq5 : (Nat × Nat × List Nat × Nat × Nat) := (1, qtk, q8f, 8, qsr)
def qw2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e175b5d665c55a5184d244f2c935014e10c1ca0c80867e206001e 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qok : q19d 1 qtk q8f qsr 8 := by
  apply q7 qw2 qkw
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qwx : Nat := 0x6db0006db
abbrev qt7 : Nat := q19x &&& qwx
abbrev q8a : List Nat := q6h qwx q19v [0, 1, 4, 6, 7, 9, 10, 5]
def qqd : (Nat × Nat × List Nat × Nat × Nat) := (1, qwx, q8a, 9, qt7)
def qq9 : List (Nat × Nat × List Nat × Nat × Nat) := [q13m, qqo, q16y, q11s, qvc, qy2]
def qnb : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 25, 9, 10, 28, 30, 33, 0, 0, 0, 6, 24, 3, 27, 4, 31, 34, 6, 6, 6, 6, 6], rfl⟩
def qi4 : (Nat × Nat) := (0x44210f884362101884441e0f8780c1e11070081c0d864301911028080a0d8240c09018240801018040c00, 19)
def q9w := q72 q8a []
def ql7 : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0xe1 0xd9b2cd4e680ed 5 2 10 2 1 2
def qra : (Nat → Nat × Nat) := fun i => qih 2 12 0xcd5cd13b4 i
def qs5 := qek qwx 19 (qhu q8a 0xfe00003303c01c003060e00203c00007c00007 0xcd10113310c115220000222240c8008088844e 19) 8 qra
def qhw := qri qwx q8a 8 1 qra
def qdg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8d802019e75c11a2a25d65544d24503ce34c2d90481df15b0c2261 6 i.val)
def q4p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8d802019e75c11a2a25d65544d24503ce34c2d90481df15b0c2261 6 i.val)
def qfm : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0x974fff9ac, 0), (0x2, 8), (0x1000000, 10), (0x400, 15), (0x10, 23), (0x40, 25), (0x1, 33)], [(0x200, 8), (0x400000000, 10), (0x2000000, 15), (0x8000000, 23), (0x80000000, 25), (0x200000000, 33)])], qdg, q4p)]
def qpi := qr5 qfm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmq : qjs qwx qt7 36 qpi := q74 (by decide +kernel)
def qle := qel qwx qt7 qnb (q6n qt7 qq9) 3 qhw qpi ql7 qi4 qs5
def qiz (token : Nat) : Bool :=
  let s := qpa q8a 8 1 token
  !q8w q9w s.2.2.1 || qru qwx qt7 qnb (q6n qt7 qq9) s ||
  q19k 3 qhw qpi ql7 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7i : ql8 0 64 qiz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6c : ql8 64 64 qiz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5b : ql8 128 64 qiz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2j : ql8 192 64 qiz = true := by decide +kernel
theorem q3a : ql8 0 256 qiz = true := (@q66 0 128 128 qiz (@q66 0 64 64 qiz q7i q6c) (@q66 128 64 64 qiz q5b q2j))
theorem qn4 : qb1 qwx qt7 qnb (q6n qt7 qq9) q9w (q19k 3 qhw qpi ql7 0) q8a 8 1 = true := q3a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qiy : ql8 0 3 qle = true := by decide +kernel
theorem qin : ql8 0 3 qle = true := qiy
theorem qpl : q19l qq9 := qds (qds (qds (qds (qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qoa) qp1) qqa) qz0) qnc) qrm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qne : q19d 1 qwx q8a qt7 9 := by
  apply qhx _ _ _ _ qmq _ _ _ (q69 (by decide) qv2) qpl _ qn4 qin
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [qq9, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def qsh : Nat := 0x6db01b01b
abbrev qtf : Nat := q19x &&& qsh
abbrev q96 : List Nat := q6h qsh q19v [0, 2, 4, 6, 7, 9, 10, 5]
def qqm : (Nat × Nat × List Nat × Nat × Nat) := (1, qsh, q96, 9, qtf)
def qqs : List (Nat × Nat × List Nat × Nat × Nat) := [qqo, q166, qsi, qu0, q142, q16g, q18e, q170, q17m]
def qnj : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 13, 25, 28, 30, 33, 0, 0, 0, 0, 0, 12, 24, 3, 15, 27, 4, 16, 31, 34, 12, 12, 12], rfl⟩
def qke : (Nat × Nat) := (0x44210f884362107884082101884441e0f878301e06078441c0f870361c0c070201c02070061c0f86436190c06406190f834200d06034060d0f80436010200406011100036000c0001800020000600, 35)
def qax := q72 q96 []
def qlh : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x9a30000009910000009819719619330000009120009010008f18d283a8217f30007e17c20000007840007620000007420000007220000000006f36696510006410006316035c45a25915635425315034f14b40000000004834710004610004510004323c73930003810003710003613242992812622512232021e20001c20000001a20001910000000001361210001110000e3059005 0x5d3345a31c54028609405dc40580345301c5ac40570345201c5801c57010530105393454c405201062f4c61c4e5f94a5e64e5c3345b3285931c5604055034510283f01c4d6284a3284731c4d634450343e0104a329440364901e420124733441010450344401c42028410103f6363e0363d0124f9424e6354c6294b342483284631e430424001e3c01c3703439036379343ac4238c4036042326282f3282d31c1f0342b034260281e02832634250341d01c2a034240281c0282f634230341b01c1a0282d62929036210281901e2b3342a03429010220101e3281c328226291a31d279351f629263362531e240362301e210101e31c1c01c1a0101e3281c3281a6281f9341d31c1b01c1901034935336423162a303422e32a2c31c28042200341802a0b028146280503404028146340a0340301c0e03409028070340201c0d0361001e0e0340d01c043280b636056290a31e090360802a0701e0431c04328059340331c0201c16942159351362a123421132a0f3280c042060340102a500fd3b0f5350ed170dd000bd 12 4 12 7 1 4
def qrl : (Nat → Nat × Nat) := fun i => qih 7 19 0x1e994713a8ca06094aa2c9d47102e99a51328a388168c72880e57010ae081440d28e2052934a6021480a2887e8094278c6af18d26b14bc342786532407a49943c3348e63cf00d2200e440427805104042080f3c6367a06cf4049e80e3c0f501884d80d9ce20369346e084d83b4049a9864230c68c98a8c1a1186345e654618a5698e1833452068a40414821189354266c84c79081b2101e42c5288041081a189343265078c70c9941c01c32c5068040c815180dd01284064d40b1a1462a0268404ca8080f1032802068340706821016360e63c1c0d838150701e0e068064d011940431c04038080a8085e80 i
def qtv := qek qsh 35 (qhu q96 0xffc000000007f00003f000000000003ffc003c00007e007ff000000001e000000003ff 0xc33044441144604288d022a2a8a0882220000c41101841186046041080c020600c44c3 35) 8 qrl
def qit := qri qsh q96 8 1 qrl
def qe4 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qp3 := qr5 qe4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn1 : qjs qsh qtf 36 qp3 := q74 (by decide +kernel)
def qm0 := qel qsh qtf qnj (q6n qtf qqs) 99 qit qp3 qlh qke qtv
def qi1 (token : Nat) : Bool :=
  let s := qpa q96 8 1 token
  !q8w qax s.2.2.1 || qru qsh qtf qnj (q6n qtf qqs) s ||
  q19k 99 qit qp3 qlh 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8n : ql8 0 64 qi1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5y : ql8 64 64 qi1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35 : ql8 128 64 qi1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2u : ql8 192 64 qi1 = true := by decide +kernel
theorem q5j : ql8 0 256 qi1 = true := (@q66 0 128 128 qi1 (@q66 0 64 64 qi1 q8n q5y) (@q66 128 64 64 qi1 q35 q2u))
theorem qmx : qb1 qsh qtf qnj (q6n qtf qqs) qax (q19k 99 qit qp3 qlh 0) q96 8 1 = true := q5j
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qis : ql8 0 16 qm0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgj : ql8 16 16 qm0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgg : ql8 32 16 qm0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qh2 : ql8 48 16 qm0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qh5 : ql8 64 16 qm0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgi : ql8 80 16 qm0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhf : ql8 96 3 qm0 = true := by decide +kernel
theorem qfj : ql8 0 99 qm0 = true := (@q66 0 48 51 qm0 (@q66 0 16 32 qm0 qis (@q66 16 16 16 qm0 qgj qgg)) (@q66 48 32 19 qm0 (@q66 48 16 16 qm0 qh2 qh5) (@q66 80 16 3 qm0 qgi qhf)))
theorem qk7 : ql8 0 99 qm0 = true := qfj
theorem qnw : q19l qqs := qds (qds (qds (qds (qds (qds (qds (qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qv5) qxg) qq6) qtb) qw5) qo3) qoc) qr1) qnc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn5 : q19d 1 qsh q96 qtf 9 := by
  apply qhx _ _ _ _ qn1 _ _ _ (q69 (by decide) qs8) qnw _ qmx qk7
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [qqs, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def qqy : Nat := 0x6db6c001b
abbrev qt9 : Nat := q19x &&& qqy
abbrev q8t : List Nat := q6h qqy q19v [0, 3, 4, 6, 7, 9, 10, 5]
def qvd : (Nat × Nat × List Nat × Nat × Nat) := (1, qqy, q8t, 9, qt9)
def qvw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8e28607de75c6da6585d44503ce35654c4d22ca2481c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn0 : q19d 1 qqy q8t qt9 9 := by
  apply q7 qvw qn5
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qrs : Nat := 0x75d00075d
abbrev qs6 : Nat := q19x &&& qrs
abbrev q7u : List Nat := q6h qrs q19v [0, 1, 4, 6, 8, 9, 10, 5]
def qtw : (Nat × Nat × List Nat × Nat × Nat) := (1, qrs, q7u, 9, qs6)
def qs2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8d801f19e75c1192a25d65544d245a0902203ce34c2c715b0c1261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qm1 : q19d 1 qrs q7u qs6 9 := by
  apply q7 qs2 qn5
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qwm : Nat := 0xaebac002b
abbrev qv8 : Nat := q19x &&& qwm
abbrev q92 : List Nat := q6h qwm q19v [0, 3, 4, 6, 7, 9, 11, 5]
def qww : (Nat × Nat × List Nat × Nat × Nat) := (1, qwm, q92, 9, qv8)
def qt4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8a38607de71d6da6585944503ce35754c4d22ca2481c61050c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql0 : q19d 1 qwm q92 qv8 9 := by
  apply q7 qt4 qn5
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qxi : Nat := 0xe40039e79
abbrev qry : Nat := q19x &&& qxi
abbrev q7w : List Nat := q6h qxi q19v [0, 1, 2, 6, 9, 10, 11, 5]
def qqn : (Nat × Nat × List Nat × Nat × Nat) := (1, qxi, q7w, 9, qry)
def qyn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x80c01f19e75115c2e36da6585d65501142a24d238d20708f0c1261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql5 : q19d 1 qxi q7w qry 9 := by
  apply q7 qyn qn5
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qwk : Nat := 0x3c03cf3cf
abbrev qva : Nat := q19x &&& qwk
abbrev q8c : List Nat := q6h qwk q19v [0, 1, 2, 3, 6, 7, 8, 9, 5]
def qtn : List (Nat × Nat × List Nat × Nat × Nat) := [quv, q150, q14s, q13h, q157, q123, q10o]
def qoy : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 13, 19, 8, 9, 30, 33, 0, 0, 0, 6, 12, 18, 2, 14, 20, 3, 15, 21, 31, 32, 6], rfl⟩
def qki : (Nat × Nat) := (0x100843e210a8841e2101884401e0f878241e060780c1e0a04c0c130f8342a09078240c09018242808070200c080f81c24070f80404010a8002400060000c00018000400, 30)
def qb8 := q72 q8c []
def ql4 : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x262000048801197e3a9c2cb60800009d4880000823c9c40069001302e02 0x1632858cd14034500a186405d8a153344c100e340180a0d328399009034140a0401c398d8d329200d83028300782034240d0801c100d0433410ca86636140d8301c080491942418d4f3422cca0a31e1c1081034486ec01b3 9 3 12 5 1 3
def qy6 : (Nat → Nat × Nat) := fun i => qih 5 17 0xc813628999a58cd26051404098dd825082c6a13420b1b30ca5803cc328098f040d1003880420b1b080d84654401c1009080d023660 i
def qpy := qek qwk 30 (qhu q8c 0x3ff00000f80780000001c0000380f001f0003f0030000000200000007fc0000000ff 0x318202803806808a108184142080a00074451c212444c04208808005110102002043 30) 8 qy6
def qjq := qri qwk q8c 8 1 qy6
def qf4 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qlc := qr5 qf4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpn : qjs qwk qva 36 qlc := q74 (by decide +kernel)
def qmn := qel qwk qva qoy (q6n qva qtn) 25 qjq qlc ql4 qki qpy
def qkg (token : Nat) : Bool :=
  let s := qpa q8c 8 1 token
  !q8w qb8 s.2.2.1 || qru qwk qva qoy (q6n qva qtn) s ||
  q19k 25 qjq qlc ql4 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8j : ql8 0 64 qkg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6e : ql8 64 64 qkg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5a : ql8 128 64 qkg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4e : ql8 192 64 qkg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q37 : ql8 256 64 qkg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4n : ql8 320 64 qkg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4x : ql8 384 64 qkg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q43 : ql8 448 64 qkg = true := by decide +kernel
theorem q4k : ql8 0 512 qkg = true := (@q66 0 256 256 qkg (@q66 0 128 128 qkg (@q66 0 64 64 qkg q8j q6e) (@q66 128 64 64 qkg q5a q4e)) (@q66 256 128 128 qkg (@q66 256 64 64 qkg q37 q4n) (@q66 384 64 64 qkg q4x q43)))
theorem ql3 : qb1 qwk qva qoy (q6n qva qtn) qb8 (q19k 25 qjq qlc ql4 0) q8c 8 1 = true := q4k
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkb : ql8 0 16 qmn = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgo : ql8 16 9 qmn = true := by decide +kernel
theorem qfy : ql8 0 25 qmn = true := (@q66 0 16 9 qmn qkb qgo)
theorem qif : ql8 0 25 qmn = true := qfy
theorem qp6 : q19l qtn := qds (qds (qds (qds (qds (qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qsu) qvo) qq7) qtz) qr6) qw7) qmv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qod : q19d 1 qwk q8c qva 9 := by
  apply qhx _ _ _ _ qpn _ _ _ (q69 (by decide) qws) qp6 _ ql3 qif
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [qtn, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def qy3 : Nat := 0x6db01b6db
abbrev qvu : Nat := q19x &&& qy3
abbrev q87 : List Nat := q6h qy3 q19v [0, 1, 2, 4, 6, 7, 9, 10, 5]
def qya : (Nat × Nat × List Nat × Nat × Nat) := (1, qy3, q87, 10, qvu)
def qwg : List (Nat × Nat × List Nat × Nat × Nat) := [qqd, qqm]
def qoz : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 13, 25, 9, 10, 28, 30, 33, 0, 0, 6, 12, 24, 3, 15, 27, 4, 16, 31, 34, 6, 6], rfl⟩
def qic : (Nat × Nat) := (0x0, 0)
def q9l := q72 q87 []
def qox : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x0 0x0 2 1 1 1 1 1
def quc : (Nat → Nat × Nat) := fun _ => (0,0)
def qvl := qek qy3 0 (qhu q87 0x0 0x0 0) 9 quc
def qik := qri qy3 q87 9 1 quc
def qfz : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qlj := qr5 qfz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qom : qjs qy3 qvu 36 qlj := q74 (by decide +kernel)
def qot := qel qy3 qvu qoz (q6n qvu qwg) 0 qik qlj qox qic qvl
def qiv (token : Nat) : Bool :=
  let s := qpa q87 9 1 token
  !q8w q9l s.2.2.1 || qru qy3 qvu qoz (q6n qvu qwg) s ||
  q19k 0 qik qlj qox 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8b : ql8 0 64 qiv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6l : ql8 64 64 qiv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5q : ql8 128 64 qiv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q44 : ql8 192 64 qiv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5d : ql8 256 64 qiv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46 : ql8 320 64 qiv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30 : ql8 384 64 qiv = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q51 : ql8 448 64 qiv = true := by decide +kernel
theorem q2l : ql8 0 512 qiv = true := (@q66 0 256 256 qiv (@q66 0 128 128 qiv (@q66 0 64 64 qiv q8b q6l) (@q66 128 64 64 qiv q5q q44)) (@q66 256 128 128 qiv (@q66 256 64 64 qiv q5d q46) (@q66 384 64 64 qiv q30 q51)))
theorem qnr : qb1 qy3 qvu qoz (q6n qvu qwg) q9l (q19k 0 qik qlj qox 0) q87 9 1 = true := q2l
theorem qhz : ql8 0 0 qot = true := rfl
theorem qpr : q19l qwg := qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qn5) qne
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp5 : q19d 1 qy3 q87 qvu 10 := by
  apply qhx _ _ _ _ qom _ _ _ (q69 (by decide) qwa) qpr _ qnr qhz
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [qwg, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qqt : Nat := 0x7c001f7df
abbrev qxs : Nat := q19x &&& qqt
abbrev q7j : List Nat := q6h qqt q19v [0, 1, 2, 6, 7, 8, 9, 10, 5]
def qxq : (Nat × Nat × List Nat × Nat × Nat) := (1, qqt, q7j, 9, qxs)
def quq (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8dd00c19e71b6996175951102a251308e22049104d1df2c50cf261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qop : q19d 1 qqt q7j qxs 9 := by
  apply q7 quq qod
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qxo : Nat := 0xe79039e79
abbrev qqc : Nat := q19x &&& qxo
abbrev q8y : List Nat := q6h qxo q19v [0, 1, 2, 4, 6, 9, 10, 11, 5]
def qu6 : List (Nat × Nat × List Nat × Nat × Nat) := [qqn, q13m, qts]
def qm5 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 9, 10, 28, 11, 17, 29, 30, 33, 0, 0, 0, 6, 12, 24, 3, 15, 27, 4, 16, 5, 34, 35, 6], rfl⟩
def qkc : (Nat × Nat) := (0x0, 0)
def qc6 := q72 q8y []
def qnh : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x0 0x0 2 1 1 1 1 1
def qw9 : (Nat → Nat × Nat) := fun _ => (0,0)
def qto := qek qxo 0 (qhu q8y 0x0 0x0 0) 9 qw9
def qjj := qri qxo q8y 9 1 qw9
def qem : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qph := qr5 qem
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qoh : qjs qxo qqc 36 qph := q74 (by decide +kernel)
def qpo := qel qxo qqc qm5 (q6n qqc qu6) 0 qjj qph qnh qkc qto
def qjt (token : Nat) : Bool :=
  let s := qpa q8y 9 1 token
  !q8w qc6 s.2.2.1 || qru qxo qqc qm5 (q6n qqc qu6) s ||
  q19k 0 qjj qph qnh 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7s : ql8 0 64 qjt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q60 : ql8 64 64 qjt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41 : ql8 128 64 qjt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3p : ql8 192 64 qjt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3g : ql8 256 64 qjt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5u : ql8 320 64 qjt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2x : ql8 384 64 qjt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4j : ql8 448 64 qjt = true := by decide +kernel
theorem q3c : ql8 0 512 qjt = true := (@q66 0 256 256 qjt (@q66 0 128 128 qjt (@q66 0 64 64 qjt q7s q60) (@q66 128 64 64 qjt q41 q3p)) (@q66 256 128 128 qjt (@q66 256 64 64 qjt q3g q5u) (@q66 384 64 64 qjt q2x q4j)))
theorem qnl : qb1 qxo qqc qm5 (q6n qqc qu6) qc6 (q19k 0 qjj qph qnh 0) q8y 9 1 = true := q3c
theorem qi0 : ql8 0 0 qpo = true := rfl
theorem qnt : q19l qu6 := qds (qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qp7) qrm) ql5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qoq : q19d 1 qxo q8y qqc 10 := by
  apply qhx _ _ _ _ qoh _ _ _ (q69 (by decide) qsc) qnt _ qnl qi0
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [qu6, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def quy : Nat := 0xec003befb
abbrev qwb : Nat := q19x &&& quy
abbrev q83 : List Nat := q6h quy q19v [0, 1, 2, 6, 7, 9, 10, 11, 5]
def qys : (Nat × Nat × List Nat × Nat × Nat) := (1, quy, q83, 10, qwb)
def qxy (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x80c01d19e71115b2e36996175955101132a248d04e1df20f0c2261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpx : q19d 1 quy q83 qwb 10 := by
  apply q7 qxy qp5
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qrg : Nat := 0xefb03b03b
abbrev qx5 : Nat := q19x &&& qrg
abbrev q7g : List Nat := q6h qrg q19v [0, 2, 4, 6, 7, 9, 10, 11, 5]
def qsd : (Nat × Nat × List Nat × Nat × Nat) := (1, qrg, q7g, 10, qx5)
def qyf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x60c02069e7511575a35544d238b71010a26264d0481df6cf0c60a1 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpp : q19d 1 qrg q7g qx5 10 := by
  apply q7 qyf qoq
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qqq : Nat := 0x7df01f7df
abbrev qsk : Nat := q19x &&& qqq
abbrev q8x : List Nat := q6h qqq q19v [0, 1, 2, 4, 6, 7, 8, 9, 10, 5]
def qrh : List (Nat × Nat × List Nat × Nat × Nat) := [qya, qqm, qtw, qxq, qq5, qzn]
def qn6 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 13, 25, 8, 9, 10, 28, 30, 33, 0, 6, 12, 24, 2, 14, 26, 3, 15, 27, 4, 16, 31], rfl⟩
def qk1 : (Nat × Nat) := (0x1108440210f884362107884082101884441e100783e1e0c078181e03078441c0d070301c08070081c018703e190d86434190c0640c190f834200d110283e0a08028180a02028060a0d8241e09030240809018240c080f81c18070301c44010f8040801010043600060000c00018000400, 50)
def qan := q72 q8x []
def qo9 : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x18e5c03de8ee48000b710002d455a8ab1548a88f3e39c1cb964c92418e23fbdf44f430003b8dc4cdc36d08001a860006813384000c645c3ad09604aa30002989444a014d1800000000000024140000004518000000881000218400000042080010427090000000d8458a2a114080004c200000000004a10000e240000001a108a4060001 0x461a6218ca0d8098500400e01a66c962b52816e6404019a1c8c70980981a040ba4a0128130d4081929424b31aa48c7b2c08496f4c2302024bd30880809af4e4c7a65e253928c6a8a34e4818f1a013884080400340c0141981007c06976958461a6548cd1146386404c1e0200580d0c008030034090144b98a05c068100289b49a211900580800e0343f00e4e98d2c4668280400601a0b8cd06d280149349a01a1f807301e9d7694ec14a0df24d70cc835e6353b314a18d3a4c6688232a4018f1781384c0800a0343e015520d00e863938334120200200d0e9e98220400301a1e4960ed269583403918e080130080814e3343518e1880a0c00384ac4c35620198102a805066010950140eb130c5880600409901416bd60dde986c34cab19a1a0c70c80985e0282518e0e80a0906383804c2a314138c70640505463412014100100600382a01c2719a0a00a0440204ac4224321118ca47c084440121c3261001007c0202e01c150080b8cd0540503ac421c3210d98d468c52323291218e8c01085803c2801212314088040b5e9c5894e2b31a9498a4a069c4c31e2118e0f01384c0502001e0c020048070180500601084326060100206690cc42843214398d428c53123350418e8481081c03c0c0120431401804235e9d0494e8e320c598a43869c1a31e0b0270280a00803d9d25ac792c5c316b3d29b5c941c449aa7996a3cc809c62a47314220d68f46687032a2e02d07813004080003bb 13 5 13 7 1 5
def qxh : (Nat → Nat × Nat) := fun i => qih 7 20 0x32d01315017a7487a6487a64b31ac87a64918f48314011a64518e451ad011a73e320421953e18f3e00e3f0153e19a0192c3949a397a63a18e39195017a62f1a62f6203518e2f008330262f62030020300142f02d017a7104a71031a9031a2a314901a71019a2718f106212232122194a20092218e100201f0081f02710621143211431a9431494194940211419a1700f14014150091401410314110081100f10026011a70218f020200c02702314860210619a0800f060090601402314030080300f02020011dd80 i
def qqr := qek qqq 50 (qhu q8x 0xfff8000000000001f80fc0000fe000000f800000000000100000001fc003f8007e00000001f0007ff00000000000030000000000003fff8000000000001ff 0xe1c410b002602141301a841401a002801c8049020810000021204010900220000e40c10960c10230e008004020420131040800080100248101801800c6063 50) 10 qxh
def qjk := qri qqq q8x 10 1 qxh
def qef (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8d800c19e75c1102a25d65544d245a08e2202d904d1df15b0cf261 6 i.val)
def q3q (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8d800c19e75c1102a25d65544d245a08e2202d904d1df15b0cf261 6 i.val)
def qe6 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0x870fe48a8, 0), (0x100, 5), (0x2, 8), (0x1010000, 10), (0x4, 13), (0x400, 15), (0x1000, 20), (0x10, 23), (0x40, 25), (0x1, 33)], [(0x2000, 5), (0x200, 8), (0x404000000, 10), (0x8000, 13), (0x2000000, 15), (0x100000000, 20), (0x8000000, 23), (0x80000000, 25), (0x200000000, 33)])], qef, q3q)]
def qo7 := qr5 qe6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qov : qjs qqq qsk 36 qo7 := q74 (by decide +kernel)
def qlu := qel qqq qsk qn6 (q6n qsk qrh) 80 qjk qo7 qo9 qk1 qqr
def qiw (token : Nat) : Bool :=
  let s := qpa q8x 10 1 token
  !q8w qan s.2.2.1 || qru qqq qsk qn6 (q6n qsk qrh) s ||
  q19k 80 qjk qo7 qo9 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93 : ql8 0 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6b : ql8 64 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3d : ql8 128 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4z : ql8 192 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5k : ql8 256 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4w : ql8 320 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q55 : ql8 384 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3h : ql8 448 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5e : ql8 512 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4a : ql8 576 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3x : ql8 640 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4q : ql8 704 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5f : ql8 768 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3s : ql8 832 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q39 : ql8 896 64 qiw = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3n : ql8 960 64 qiw = true := by decide +kernel
theorem q4t : ql8 0 1024 qiw = true := (@q66 0 512 512 qiw (@q66 0 256 256 qiw (@q66 0 128 128 qiw (@q66 0 64 64 qiw q93 q6b) (@q66 128 64 64 qiw q3d q4z)) (@q66 256 128 128 qiw (@q66 256 64 64 qiw q5k q4w) (@q66 384 64 64 qiw q55 q3h))) (@q66 512 256 256 qiw (@q66 512 128 128 qiw (@q66 512 64 64 qiw q5e q4a) (@q66 640 64 64 qiw q3x q4q)) (@q66 768 128 128 qiw (@q66 768 64 64 qiw q5f q3s) (@q66 896 64 64 qiw q39 q3n))))
theorem qlp : qb1 qqq qsk qn6 (q6n qsk qrh) qan (q19k 80 qjk qo7 qo9 0) q8x 10 1 = true := q4t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qjv : ql8 0 16 qlu = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgs : ql8 16 16 qlu = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhn : ql8 32 16 qlu = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgm : ql8 48 16 qlu = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qhk : ql8 64 16 qlu = true := by decide +kernel
theorem qee : ql8 0 80 qlu = true := (@q66 0 32 48 qlu (@q66 0 16 16 qlu qjv qgs) (@q66 32 16 32 qlu qhn (@q66 48 16 16 qlu qgm qhk)))
theorem qj5 : ql8 0 80 qlu = true := qee
theorem qli : q19l qrh := qds (qds (qds (qds (qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qvp) qok) qop) qm1) qn5) qp5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmg : q19d 1 qqq q8x qsk 11 := by
  apply qhx _ _ _ _ qov _ _ _ (q69 (by decide) qvf) qli _ qlp qj5
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [qrh, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def qrx : Nat := 0xbefbc0bef
abbrev qt1 : Nat := q19x &&& qrx
abbrev q8i : List Nat := q6h qrx q19v [0, 1, 3, 4, 6, 7, 8, 9, 11, 5]
def qux : (Nat × Nat × List Nat × Nat × Nat) := (1, qrx, q8i, 11, qt1)
def qxu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x8a38607de71d6da65859140f38d3175544d228b2481c61050c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qll : q19d 1 qrx q8i qt1 11 := by
  apply q7 qxu qmg
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qs4 : Nat := 0xefb03befb
abbrev qx7 : Nat := q19x &&& qs4
abbrev q81 : List Nat := q6h qs4 q19v [0, 1, 2, 4, 6, 7, 9, 10, 11, 5]
def qwv : (Nat × Nat × List Nat × Nat × Nat) := (1, qs4, q81, 11, qx7)
def qtd : List (Nat × Nat × List Nat × Nat × Nat) := [qys, qsd]
def qlt : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 13, 25, 9, 10, 28, 11, 17, 29, 30, 6, 12, 24, 3, 15, 27, 4, 16, 5, 31, 34, 35], rfl⟩
def qi3 : (Nat × Nat) := (0x0, 0)
def qa0 := q72 q81 []
def qms : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x0 0x0 2 1 1 1 1 1
def qwp : (Nat → Nat × Nat) := fun _ => (0,0)
def qyw := qek qs4 0 (qhu q81 0x0 0x0 0) 10 qwp
def qhv := qri qs4 q81 10 1 qwp
def qdm : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qpe := qr5 qdm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qkr : qjs qs4 qx7 36 qpe := q74 (by decide +kernel)
def qni := qel qs4 qx7 qlt (q6n qx7 qtd) 0 qhv qpe qms qi3 qyw
def qib (token : Nat) : Bool :=
  let s := qpa q81 10 1 token
  !q8w qa0 s.2.2.1 || qru qs4 qx7 qlt (q6n qx7 qtd) s ||
  q19k 0 qhv qpe qms 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7k : ql8 0 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61 : ql8 64 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40 : ql8 128 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5t : ql8 192 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2v : ql8 256 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q49 : ql8 320 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5s : ql8 384 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q56 : ql8 448 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2m : ql8 512 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3j : ql8 576 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q31 : ql8 640 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q34 : ql8 704 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3b : ql8 768 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4v : ql8 832 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4b : ql8 896 64 qib = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4r : ql8 960 64 qib = true := by decide +kernel
theorem q5i : ql8 0 1024 qib = true := (@q66 0 512 512 qib (@q66 0 256 256 qib (@q66 0 128 128 qib (@q66 0 64 64 qib q7k q61) (@q66 128 64 64 qib q40 q5t)) (@q66 256 128 128 qib (@q66 256 64 64 qib q2v q49) (@q66 384 64 64 qib q5s q56))) (@q66 512 256 256 qib (@q66 512 128 128 qib (@q66 512 64 64 qib q2m q3j) (@q66 640 64 64 qib q31 q34)) (@q66 768 128 128 qib (@q66 768 64 64 qib q3b q4v) (@q66 896 64 64 qib q4b q4r))))
theorem qml : qb1 qs4 qx7 qlt (q6n qx7 qtd) qa0 (q19k 0 qhv qpe qms 0) q81 10 1 = true := q5i
theorem qkk : ql8 0 0 qni = true := rfl
theorem qoi : q19l qtd := qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qpp) qpx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpd : q19d 1 qs4 q81 qx7 11 := by
  apply qhx _ _ _ _ qkr _ _ _ (q69 (by decide) qyo) qoi _ qml qkk
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [qtd, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qqz : Nat := 0xefbefb03b
abbrev qve : Nat := q19x &&& qqz
abbrev q7v : List Nat := q6h qqz q19v [0, 2, 3, 4, 6, 7, 9, 10, 11, 5]
def quo : (Nat × Nat × List Nat × Nat × Nat) := (1, qqz, q7v, 11, qve)
def qsx : List (Nat × Nat × List Nat × Nat × Nat) := [qsd, qvd, qww]
def qpj : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 13, 19, 25, 28, 17, 29, 30, 33, 0, 0, 12, 18, 24, 3, 15, 21, 27, 4, 16, 22, 5, 23], rfl⟩
def qjo : (Nat × Nat) := (0x0, 0)
def qcw := q72 q7v []
def qpm : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x0 0x0 2 1 1 1 1 1
def qx6 : (Nat → Nat × Nat) := fun _ => (0,0)
def qpz := qek qqz 0 (qhu q7v 0x0 0x0 0) 10 qx6
def qjh := qri qqz q7v 10 1 qx6
def qe9 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qly := qr5 qe9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qm6 : qjs qqz qve 36 qly := q74 (by decide +kernel)
def qlg := qel qqz qve qpj (q6n qve qsx) 0 qjh qly qpm qjo qpz
def qk5 (token : Nat) : Bool :=
  let s := qpa q7v 10 1 token
  !q8w qcw s.2.2.1 || qru qqz qve qpj (q6n qve qsx) s ||
  q19k 0 qjh qly qpm 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q90 : ql8 0 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q68 : ql8 64 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2y : ql8 128 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5p : ql8 192 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3u : ql8 256 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3w : ql8 320 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2r : ql8 384 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4h : ql8 448 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3k : ql8 512 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5l : ql8 576 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2k : ql8 640 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3e : ql8 704 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2w : ql8 768 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45 : ql8 832 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3l : ql8 896 64 qk5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3i : ql8 960 64 qk5 = true := by decide +kernel
theorem q4s : ql8 0 1024 qk5 = true := (@q66 0 512 512 qk5 (@q66 0 256 256 qk5 (@q66 0 128 128 qk5 (@q66 0 64 64 qk5 q90 q68) (@q66 128 64 64 qk5 q2y q5p)) (@q66 256 128 128 qk5 (@q66 256 64 64 qk5 q3u q3w) (@q66 384 64 64 qk5 q2r q4h))) (@q66 512 256 256 qk5 (@q66 512 128 128 qk5 (@q66 512 64 64 qk5 q3k q5l) (@q66 640 64 64 qk5 q2k q3e)) (@q66 768 128 128 qk5 (@q66 768 64 64 qk5 q2w q45) (@q66 896 64 64 qk5 q3l q3i))))
theorem qnp : qb1 qqz qve qpj (q6n qve qsx) qcw (q19k 0 qjh qly qpm 0) q7v 10 1 = true := q4s
theorem qiu : ql8 0 0 qlg = true := rfl
theorem qlb : q19l qsx := qds (qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) ql0) qn0) qpp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmd : q19d 1 qqz q7v qve 11 := by
  apply qhx _ _ _ _ qm6 _ _ _ (q69 (by decide) qxd) qlb _ qnp qiu
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [qsx, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def qub : Nat := 0xefbefbefb
abbrev qxn : Nat := q19x &&& qub
abbrev q94 : List Nat := q6h qub q19v [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 5]
def qx4 : (Nat × Nat × List Nat × Nat × Nat) := (1, qub, q94, 12, qxn)
def qyx : List (Nat × Nat × List Nat × Nat × Nat) := [qwv, quo]
def qnx : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 13, 19, 25, 9, 10, 28, 11, 17, 29, 6, 12, 18, 24, 3, 15, 21, 27, 4, 16, 22, 5], rfl⟩
def qje : (Nat × Nat) := (0x0, 0)
def qc2 := q72 q94 []
def qkz : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x0 0x0 2 1 1 1 1 1
def qsy : (Nat → Nat × Nat) := fun _ => (0,0)
def qy1 := qek qub 0 (qhu q94 0x0 0x0 0) 11 qsy
def qj7 := qri qub q94 11 1 qsy
def qdl : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qnv := qr5 qdl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qlz : qjs qub qxn 36 qnv := q74 (by decide +kernel)
def qmk := qel qub qxn qnx (q6n qxn qyx) 0 qj7 qnv qkz qje qy1
def qi8 (token : Nat) : Bool :=
  let s := qpa q94 11 1 token
  !q8w qc2 s.2.2.1 || qru qub qxn qnx (q6n qxn qyx) s ||
  q19k 0 qj7 qnv qkz 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8q : ql8 0 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5x : ql8 64 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4f : ql8 128 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3y : ql8 192 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4d : ql8 256 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58 : ql8 320 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q48 : ql8 384 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2z : ql8 448 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4u : ql8 512 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4m : ql8 576 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4g : ql8 640 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2n : ql8 704 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50 : ql8 768 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5g : ql8 832 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q38 : ql8 896 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5r : ql8 960 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr : ql8 1024 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29 : ql8 1088 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17 : ql8 1152 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1q : ql8 1216 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1u : ql8 1280 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv : ql8 1344 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16 : ql8 1408 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1s : ql8 1472 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14 : ql8 1536 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qi : ql8 1600 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo : ql8 1664 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy : ql8 1728 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1m : ql8 1792 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qg : ql8 1856 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1g : ql8 1920 64 qi8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1i : ql8 1984 64 qi8 = true := by decide +kernel
theorem q3z : ql8 0 2048 qi8 = true := (@q66 0 1024 1024 qi8 (@q66 0 512 512 qi8 (@q66 0 256 256 qi8 (@q66 0 128 128 qi8 (@q66 0 64 64 qi8 q8q q5x) (@q66 128 64 64 qi8 q4f q3y)) (@q66 256 128 128 qi8 (@q66 256 64 64 qi8 q4d q58) (@q66 384 64 64 qi8 q48 q2z))) (@q66 512 256 256 qi8 (@q66 512 128 128 qi8 (@q66 512 64 64 qi8 q4u q4m) (@q66 640 64 64 qi8 q4g q2n)) (@q66 768 128 128 qi8 (@q66 768 64 64 qi8 q50 q5g) (@q66 896 64 64 qi8 q38 q5r)))) (@q66 1024 512 512 qi8 (@q66 1024 256 256 qi8 (@q66 1024 128 128 qi8 (@q66 1024 64 64 qi8 qr q29) (@q66 1152 64 64 qi8 q17 q1q)) (@q66 1280 128 128 qi8 (@q66 1280 64 64 qi8 q1u qv) (@q66 1408 64 64 qi8 q16 q1s))) (@q66 1536 256 256 qi8 (@q66 1536 128 128 qi8 (@q66 1536 64 64 qi8 q14 qi) (@q66 1664 64 64 qi8 qo qy)) (@q66 1792 128 128 qi8 (@q66 1792 64 64 qi8 q1m qg) (@q66 1920 64 64 qi8 q1g q1i)))))
theorem qld : qb1 qub qxn qnx (q6n qxn qyx) qc2 (q19k 0 qj7 qnv qkz 0) q94 11 1 = true := q3z
theorem qjn : ql8 0 0 qmk = true := rfl
theorem qlq : q19l qyx := qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qmd) qpd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qog : q19d 1 qub q94 qxn 12 := by
  apply qhx _ _ _ _ qlz _ _ _ (q69 (by decide) qym) qlq _ qld qjn
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [qyx, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qyh : Nat := 0xfff03ffff
abbrev qud : Nat := q19x &&& qyh
abbrev q88 : List Nat := q6h qyh q19v [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 5]
def qq1 : (Nat × Nat × List Nat × Nat × Nat) := (1, qyh, q88, 12, qud)
def qur (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q18u 0x60c01719e7511562e368e0952207101142a264d0531df6cf0d2261 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmb : q19d 1 qyh q88 qud 12 := by
  apply q7 qur qog
  · decide +kernel
  · decide +kernel
  · exact q6y (by decide +kernel)
def qsb : Nat := 0xfffffffff
abbrev quu : Nat := q19x &&& qsb
abbrev q85 : List Nat := q6h qsb q19v [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def qw8 : List (Nat × Nat × List Nat × Nat × Nat) := [qx4, qq1, qux]
def qo4 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 7, 13, 19, 25, 8, 9, 10, 28, 11, 17, 6, 12, 18, 24, 2, 14, 20, 26, 3, 15, 21, 27], rfl⟩
def qij : (Nat × Nat) := (0x0, 0)
def qb5 := q72 q85 []
def qmh : (Nat → Nat → Option (Nat × Nat)) :=
  q97 0x0 0x0 2 1 1 1 1 1
def qvt : (Nat → Nat × Nat) := fun _ => (0,0)
def qs7 := qek qsb 0 (qhu q85 0x0 0x0 0) 12 qvt
def qix := qri qsb q85 12 1 qvt
def qg4 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qpc := qr5 qg4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmc : qjs qsb quu 36 qpc := q74 (by decide +kernel)
def qlm := qel qsb quu qo4 (q6n quu qw8) 0 qix qpc qmh qij qs7
def qjf (token : Nat) : Bool :=
  let s := qpa q85 12 1 token
  !q8w qb5 s.2.2.1 || qru qsb quu qo4 (q6n quu qw8) s ||
  q19k 0 qix qpc qmh 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7f : ql8 0 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7a : ql8 64 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3m : ql8 128 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52 : ql8 192 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4l : ql8 256 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3o : ql8 320 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q47 : ql8 384 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57 : ql8 448 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q53 : ql8 512 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4i : ql8 576 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3r : ql8 640 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5h : ql8 704 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q32 : ql8 768 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3v : ql8 832 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2p : ql8 896 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2o : ql8 960 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1k : ql8 1024 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq : ql8 1088 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw : ql8 1152 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1w : ql8 1216 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1r : ql8 1280 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22 : ql8 1344 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28 : ql8 1408 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1x : ql8 1472 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2h : ql8 1536 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx : ql8 1600 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2b : ql8 1664 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b : ql8 1728 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qm : ql8 1792 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2f : ql8 1856 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu : ql8 1920 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1d : ql8 1984 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql : ql8 2048 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1t : ql8 2112 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12 : ql8 2176 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23 : ql8 2240 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25 : ql8 2304 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13 : ql8 2368 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2i : ql8 2432 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1a : ql8 2496 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp : ql8 2560 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1v : ql8 2624 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18 : ql8 2688 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1z : ql8 2752 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15 : ql8 2816 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1n : ql8 2880 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19 : ql8 2944 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1p : ql8 3008 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1c : ql8 3072 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24 : ql8 3136 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qf : ql8 3200 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2g : ql8 3264 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2d : ql8 3328 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1l : ql8 3392 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2a : ql8 3456 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1j : ql8 3520 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1o : ql8 3584 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27 : ql8 3648 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1e : ql8 3712 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2c : ql8 3776 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qk : ql8 3840 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs : ql8 3904 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn : ql8 3968 64 qjf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1f : ql8 4032 64 qjf = true := by decide +kernel
theorem q5o : ql8 0 4096 qjf = true := (@q66 0 2048 2048 qjf (@q66 0 1024 1024 qjf (@q66 0 512 512 qjf (@q66 0 256 256 qjf (@q66 0 128 128 qjf (@q66 0 64 64 qjf q7f q7a) (@q66 128 64 64 qjf q3m q52)) (@q66 256 128 128 qjf (@q66 256 64 64 qjf q4l q3o) (@q66 384 64 64 qjf q47 q57))) (@q66 512 256 256 qjf (@q66 512 128 128 qjf (@q66 512 64 64 qjf q53 q4i) (@q66 640 64 64 qjf q3r q5h)) (@q66 768 128 128 qjf (@q66 768 64 64 qjf q32 q3v) (@q66 896 64 64 qjf q2p q2o)))) (@q66 1024 512 512 qjf (@q66 1024 256 256 qjf (@q66 1024 128 128 qjf (@q66 1024 64 64 qjf q1k qq) (@q66 1152 64 64 qjf qw q1w)) (@q66 1280 128 128 qjf (@q66 1280 64 64 qjf q1r q22) (@q66 1408 64 64 qjf q28 q1x))) (@q66 1536 256 256 qjf (@q66 1536 128 128 qjf (@q66 1536 64 64 qjf q2h qx) (@q66 1664 64 64 qjf q2b q1b)) (@q66 1792 128 128 qjf (@q66 1792 64 64 qjf qm q2f) (@q66 1920 64 64 qjf qu q1d))))) (@q66 2048 1024 1024 qjf (@q66 2048 512 512 qjf (@q66 2048 256 256 qjf (@q66 2048 128 128 qjf (@q66 2048 64 64 qjf ql q1t) (@q66 2176 64 64 qjf q12 q23)) (@q66 2304 128 128 qjf (@q66 2304 64 64 qjf q25 q13) (@q66 2432 64 64 qjf q2i q1a))) (@q66 2560 256 256 qjf (@q66 2560 128 128 qjf (@q66 2560 64 64 qjf qp q1v) (@q66 2688 64 64 qjf q18 q1z)) (@q66 2816 128 128 qjf (@q66 2816 64 64 qjf q15 q1n) (@q66 2944 64 64 qjf q19 q1p)))) (@q66 3072 512 512 qjf (@q66 3072 256 256 qjf (@q66 3072 128 128 qjf (@q66 3072 64 64 qjf q1c q24) (@q66 3200 64 64 qjf qf q2g)) (@q66 3328 128 128 qjf (@q66 3328 64 64 qjf q2d q1l) (@q66 3456 64 64 qjf q2a q1j))) (@q66 3584 256 256 qjf (@q66 3584 128 128 qjf (@q66 3584 64 64 qjf q1o q27) (@q66 3712 64 64 qjf q1e q2c)) (@q66 3840 128 128 qjf (@q66 3840 64 64 qjf qk qs) (@q66 3968 64 64 qjf qn q1f))))))
theorem qpu : qb1 qsb quu qo4 (q6n quu qw8) qb5 (q19k 0 qix qpc qmh 0) q85 12 1 = true := q5o
theorem qjl : ql8 0 0 qlm = true := rfl
theorem qn3 : q19l qw8 := qds (qds (qds (show q19l [] from fun _ h => False.elim (List.not_mem_nil h)) qll) qmb) qog
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn8 : q19d 1 qsb q85 quu 13 := by
  apply qhx _ _ _ _ qmc _ _ _ (q69 (by decide) qwi) qn3 _ qpu qjl
  · unfold q19b; decide +kernel
  · unfold q19b; decide +kernel
  · unfold qkh; decide +kernel
  · exact qe8 (by decide +kernel)
  · exact q9 (by decide +kernel)
  · exact qj (by decide +kernel)
  · decide +kernel
  · simp only [qw8, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q8v : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [0, 17]⟩, ⟨.and, [14, 16]⟩, ⟨.and, [15, 18]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [12, 21]⟩, ⟨.or, [22, 23]⟩], 24⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qid : PEqualNP.MetaComplexity.FanInTwo q8v := by
  intro g hg
  simp only [q8v, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2q : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 q8v := by
  have h : ∀ j : Fin q8v.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt q8v j.val).inputs, i < 12 + j.val := by
    decide
  intro j hj
  exact h ⟨j, hj⟩
end PEqualNP.Outside.V_meta_124985__k13_aux
open PEqualNP.Outside.V_meta_124985__k13_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124985__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10503204739 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10503204739 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  constructor
  · refine ⟨q8v, qid, q2q, by decide, by decide, ?_⟩
    decide +kernel
  · intro C hfan _ hnot hrep
    by_contra hlt
    have hle : C.size ≤ 12 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
    let raw : List (BitVec (6 * 6)) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
    let target : BitVec (6 * 6) := 0x2720a2f83
    let stock : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820, 0xfc0000000]
    have checked : q19d 1 (qr4 (6 * 6)) stock target.toNat 13 :=
      qhg (by decide +kernel) (by decide +kernel) (by decide +kernel) qn8
    have root := qe (raw := raw.map BitVec.toNat) (by decide +kernel) checked
    exact qca raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
      ⟨C, hfan, hnot, hle, hrep⟩
