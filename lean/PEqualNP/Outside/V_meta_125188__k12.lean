import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
namespace PEqualNP.Outside.V_meta_125188__k12_aux
def q1dj (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)
def qkv (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := q1dj packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)
def qma (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem qgp {start count i : Nat} {check : Nat → Bool}
    (h : qma start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && qma (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem q5n {start left right : Nat} {check : Nat → Bool}
    (a : qma start left check = true)
    (b : qma (start + left) right check = true) :
    qma start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && qma (start + 1) (left + right) check) = true
    change (check start && qma (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
def qob (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def qpf (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, qob base token, [])
def qkh (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws
def ql0 (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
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
      some (fuel - 1, qkh w rest, (w, x, y) :: history)
def qpy (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep
def qni (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed
def qhe (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (qni mask stock seen word)) words) []
def qcm (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then qni mask stock (qni mask stock seen a) b else seen))
    history start
def qg2 (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  qcm mask stock history (qhe mask stock words)
def qwj (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def qm9 (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if qwj mask word then count + 1 else count) words
def qky (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w
def qkg (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  qky mask bank a &&
    ((w == mask ^^^ a) || (qky mask bank b && (w == a &&& b || w == a ||| b)))
def qcd (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !qky mask bank v &&
          qkg mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank
def qit (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - qm9 mask ws
     if remaining < lower then
       let start := qhe mask stock ws
       if start.length + remaining < lower then
         let needed := qcm mask stock history start
         if needed.length + remaining < lower then
           let replay := qcd mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => qky mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)
def qiv (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => qit target state bound || later) bounds
def qbo (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def q10r (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, qbo mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, qbo mask bank a ∧ qbo mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))
def qjo (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => q10r mask roots w ∧ qjo mask (w :: roots) ws
def q1ex (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, qjo mask roots values →
    qbo mask (values ++ roots) target → minimum ≤ values.length
def q1ey (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, q1ex bound.1 bound.2.1 bound.2.2.2 bound.2.2.1
theorem qel (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem qhr {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : q10r mask roots out) :
    q10r cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : qbo mask roots word) :
      qbo cut (roots.map (· &&& cut)) (word &&& cut) := by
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
theorem q62 {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, qbo mask big x)
    (av : qbo mask small w) : qbo mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
theorem qkz {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, qbo mask big x)
    (gate : q10r mask small out) : q10r mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, q62 sub ha, rfl⟩
  · exact Or.inr ⟨a, b, q62 sub ha, q62 sub hb, eq⟩
theorem qic {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : q1ey bounds)
    (new : q1ex bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    q1ey (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h
def qt6 (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j
theorem qly {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, qbo n bank (f v))
    {values : List Nat} (h : qjo m roots values) :
    qjo n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, qbo n bank (f v))
      (h : qbo m roots v) : qbo n bank (f v) := by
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
      · exact q62 (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
theorem qx5 {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, qbo n bank (f v))
    (bound : q1ex n bank (f goal) minimum) :
    q1ex m roots goal minimum := by
  intro values build hit
  suffices qbo n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (qly f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact q62 (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)
theorem qfs {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, qbo mask big w) (build : qjo mask small values) :
    qjo mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨qkz supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact q62 (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
def qjn (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask
def q18u (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b
theorem qgn (d : Bool) (a b : Nat) : q18u d a b = q18u d b a := by
  cases d <;> simp [q18u, Nat.land_comm, Nat.lor_comm]
variable {mask : Nat} {target : Nat}
def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ qjn mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ qjn mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ qjn mask a ∧ qjn mask b ∧ a ≠ b ∧
      q18u d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (q18u d a b) U))
theorem LiveWord.stop {target : Nat} (hp : qjn mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qjn mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : qjn mask a) (hb : qjn mask b) (hab : a ≠ b)
    (hfresh : q18u d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q18u d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : qjn mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : qjn mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : qjn mask a) (hb : qjn mask b) (hab : a ≠ b)
      (hfresh : q18u d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (q18u d a b) U)),
      motive k t (insert (q18u d a b) U) tail →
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
theorem q9h {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, qjn mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem qgf {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : q18u d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def q14a (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬qjn mask w
def qio (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, qjn mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ qjn mask a ∧ qjn mask b ∧
    a ≠ b ∧ w = q18u d a b
theorem qvg {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : q14a mask w z ∨ qio mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := q9h h z hm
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
        let U := S.erase (q18u d a b)
        have ht : LiveWord mask target k t (insert (q18u d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : q18u d a b ∉ insert a (insert b U) := by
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
def q1e7 (mask word : Nat) : Prop := word &&& mask = word
theorem q81 {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, q1e7 mask w) (aw : qbo mask bank word) :
    q1e7 mask word := by
  rcases aw with rfl | rfl | hw
  · simp [q1e7]
  · simp [q1e7]
  · exact all _ hw
theorem qk4 {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q1e7 mask w) (g : q10r mask bank out) :
    q1e7 mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := qhr (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := q81 all ha
    unfold q1e7 at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := q81 all ha
    have mb := q81 all hb
    simp only [q1e7] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := q81 all ha
    have mb := q81 all hb
    unfold q1e7 at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
def qd9 (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ qjn mask a ∧ qjn mask b ∧
    a ≠ b ∧ out = q18u d a b
theorem q9v {bank : List Nat}
    (all : ∀ w ∈ bank, q1e7 mask w) (d : Bool) {a b : Nat}
    (ha : qbo mask bank a) (hb : qbo mask bank b) :
    q14a mask bank (q18u d a b) ∨ qd9 mask bank (q18u d a b) := by
  have c0 : q14a mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q14a mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : qbo mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ qjn mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := q81 all ha
  have mb : b &&& mask = b := q81 all hb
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
  · rw [qgn]
    cases d
    · exact Or.inl (by simpa [q18u] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q18u, hz] using c0)
      · exact Or.inl (by simpa [q18u, hm] using cm)
      · exact Or.inl (by simpa [q18u, q14a] using
          (Or.inl hv : q14a mask bank b))
  · rw [hma, qgn]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [q18u, hz] using c0)
      · exact Or.inl (by simpa [q18u, hm] using cm)
      · exact Or.inl (by simpa [q18u, mb, q14a] using
          (Or.inl hv : q14a mask bank b))
    · exact Or.inl (by simpa [q18u, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [q18u] using c0)
    · exact Or.inl (by simpa [q18u, q14a] using
        (Or.inl ha' : q14a mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [q18u, ma, q14a] using
        (Or.inl ha' : q14a mask bank a))
    · exact Or.inl (by simpa [q18u, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [q18u, q14a] using
      (Or.inl ha' : q14a mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem qfg {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, q1e7 mask w) (gate : q10r mask bank out) :
    q14a mask bank out ∨ qio mask bank out := by
  have c0 : q14a mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : q14a mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : qbo mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ qjn mask w := by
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
  · subst out; exact (q9v all false ha hb).imp id Or.inr
  · subst out; exact (q9v all true ha hb).imp id Or.inr
theorem q7z {roots values : List Nat}
    (all : ∀ w ∈ roots, q1e7 mask w) (builds : qjo mask roots values)
    (hit : qbo mask (values ++ roots) target) (p : qjn mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, q1e7 mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact qk4 all builds.1
      · exact all _ hv
    have ht : qbo mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := qvg live (qfg all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩
theorem qbl {x w : Nat} {ws : List Nat} :
    x ∈ qkh w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [qkh]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: qkh w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]
theorem q5i {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (qkh w ws).Nodup := by
  induction ws with
  | nil => simp [qkh]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: qkh w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [qbl, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩
theorem qdg (w : Nat) (ws : List Nat) :
    (qkh w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [qbl]
theorem qf1 {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
theorem q6l {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    qpy a b op keep % 4 = keep ∧
    qpy a b op keep / 4 % 3 = op ∧
    qpy a b op keep / (4 * 3 * 64) = a ∧
    qpy a b op keep / (4 * 3) % 64 = b := by
  unfold qpy
  omega
def qrc (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w
theorem qn0 {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (qrc save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem qjt (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ qrc save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem q1at {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (qrc (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [qrc, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [qrc, hw, qf1 nd, eq]
theorem qh6 {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (qrc (decide (b ∈ U)) b (qrc (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := q1at nd eq
  rw [x] at h
  exact q1at (qn0 nd _ _) h
theorem q17z {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb
theorem qj1 {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : qjn mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    ql0 mask (qpy a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, qkh (mask ^^^ x) (qrc (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := q6l (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [ql0, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, qrc]
theorem qhu {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : qjn mask (q18u d x y)) (fresh : q18u d x y ∉ ws) :
    ql0 mask (qpy a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, qkh (q18u d x y)
        (qrc (keep.testBit 1) y (qrc (keep.testBit 0) x ws)),
        (q18u d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := q6l (a := a) hb64 oh hk
  simp only [ql0, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, qrc, q18u, qjn]
def qkc (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset
def qzz (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    ql0 mask (qpy a b op keep) state = some child
theorem qeh {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, qzz mask (fuel, ws, history) child ∧ qkc mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := q17z xm
  have p := q9h tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := qrc save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, qkh (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := qj1 (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨q5i (qn0 nd save x) (fun h => fn (qjt save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (qkh (mask ^^^ x) rest).toFinset
    rw [qdg, q1at nd he]
    exact tail
theorem qad {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : q18u d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (q18u d x y) U)) :
    ∃ child, qzz mask (fuel, ws, history) child ∧ qkc mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := q17z xm
  have hy : ws.getD b 0 = y := q17z ym
  let v := q18u d x y
  have p := q9h tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := qrc saveY y (qrc saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, qkh v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := qhu (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨q5i (qn0 (qn0 nd saveX x) saveY y)
      (fun h => fn (qjt saveX x ws _ (qjt saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (qkh v rest).toFinset
    rw [qdg, qh6 nd xy he]
    exact tail
theorem qfv {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : qkc mask target state) :
    target ∈ state.2.1 ∨ ∃ child, qzz mask state child ∧ qkc mask target child := by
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
    · exact qeh nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← q17z xm, same, q17z ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact qad nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : q18u d y x ∉ insert y (insert x U) := by
        rw [qgn d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (q18u d y x) U) := by
        rw [qgn d y x]; exact tail
      exact qad nd width cap eq' xy.symm (by omega) fresh' tail'
theorem q5d (base : List Nat) (token : Nat) : (qob base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then qob ws (token >>> 1)
      else w :: qob ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem qpo (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (qob base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [qob]⟩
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
    · change (if code &&& 1 == 0 then qob ws (code >>> 1)
        else w :: qob ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem qk6 {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : qt6 i j mask)
    (all : ∀ w ∈ S, qt6 i j w) : qt6 i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [qt6, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [qt6, q18u, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem qae {i : Nat} (mt : q1e7 mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def qzw (rows : Nat) : Nat := 2 ^ rows - 1
theorem q1e1 (v : BitVec rows) : (~~~v).toNat = qzw rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem q6n {bank : List Nat} {w : Nat}
    (av : qbo mask bank w) : q10r mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩
theorem q8z (bank : List (BitVec rows)) (i : Nat) :
    qbo (qzw rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
def qqm (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => qqm m g n s ∨
    (∃ a ∈ s, qqm m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, qqm m g n (insert (q18u d a b) s))
theorem qkq {m g : Nat} {n s q} (sub : s ⊆ q) (h : qqm m g n s) : qqm m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)
abbrev qkw (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m
def q15r (m : Nat) (s : Finset (Nat)) := s.filter (qkw m)
def qf3 (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m
theorem q1ez {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (q15r m (insert a s)).card = (q15r m s).card + (if qkw m a then 1 else 0) := by
  by_cases f : qkw m a <;> simp [q15r,Finset.filter_insert,f,ha]
theorem q1f5 (m a : Nat) (s : Finset (Nat)) :
    (q15r m (insert a s)).card ≤ (q15r m s).card + (if qkw m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [q1ez old]
theorem q1f3 (m a : Nat) (s : Finset (Nat)) :
    qf3 m (insert a s) = insert (a &&& m) (qf3 m s) := Finset.image_insert ..
theorem q1eo {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem qms (m a b : Nat) (d : Bool) :
    q18u d a b &&& m = q18u d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [q18u, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem q1f2 {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    qkw m (mask ^^^ a) ↔ qkw m a := by
  unfold qkw
  rw [q1eo sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
theorem q1dg {m a b : Nat} {d : Bool} (ha : qkw m a) (hb : qkw m b) :
    qkw m (q18u d a b) := by
  unfold qkw at *
  rw [qms]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [q18u, ha, hb]
theorem qp1 {m a b : Nat} {d : Bool} (h : qkw m a ∨ qkw m b) :
    q18u d a b &&& m = 0 ∨ q18u d a b &&& m = m ∨
      q18u d a b &&& m = a &&& m ∨ q18u d a b &&& m = b &&& m := by
  rw [qms]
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
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [q18u, *, top1, top2, right1, right2]
def q9s (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (qf3 m s))
theorem qij {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ qkw m goal) :
    ∃ n, n+(q15r m s).card ≤ k ∧ qqm m (goal &&& m) n (q9s m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [q15r, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ q9s m {goal}
      simp [q9s,qf3]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [q1ez nn] at cap
    have card := q1f5 m a u
    have old : a &&& m ∈ q9s m (insert a u) := by simp [q9s,q1f3]
    have sub : q9s m u ⊆ q9s m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : qkw m a
    · have ff := (q1f2 submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,qkq ?_ built⟩
      intro w hw
      simp only [q9s,q1f3,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (q1f2 submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,qkq ?_ built⟩)⟩
      intro w hw
      simp only [q9s,q1f3,Finset.mem_insert] at hw ⊢
      rw [q1eo submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := q18u d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(q15r m (insert v u)).card ≤ k at cap
    rw [q1ez nn] at cap
    have ca := q1f5 m a (insert b u)
    have cb := q1f5 m b u
    by_cases simple : qkw m a ∨ qkw m b
    · have budget : n + (q15r m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : qkw m a <;> by_cases fb : qkw m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : qkw m v := q1dg fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,qkq ?_ built⟩
      intro w hw
      simp only [q9s,q1f3,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := qp1 (d := d) simple
        tauto
      · tauto
    · have fa : ¬qkw m a := fun h => simple (Or.inl h)
      have fb : ¬qkw m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,qkq ?_ built⟩)⟩
      · simp [q9s,q1f3]
      · simp [q9s,q1f3]
      · intro w hw
        simp only [q9s,q1f3,Finset.mem_insert] at hw ⊢
        rw [qms] at hw
        tauto
theorem q6h {mask : Nat} {bank : List Nat} {v : Nat} :
    qky mask bank v = true ↔ qbo mask bank v := by
  simp [qky, qbo, or_assoc]
theorem q8f {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : qkg mask bank v a b = true) : q10r mask bank v := by
  simp only [qkg, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, q6h] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩
theorem q0 (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : qjo mask bank (qcd mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change qjo mask bank
      (if needed.contains (w &&& mask) && !qky mask bank (w &&& mask) &&
          qkg mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: qcd mask needed recipes ((w &&& mask) :: bank)
      else qcd mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨q8f (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _
theorem qe2 (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    qm9 mask words = (q15r mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : qwj mask w = true ↔ qkw mask w := by
      simp [qwj, qkw]
    change (if qwj mask w then qm9 mask ws + 1 else qm9 mask ws) = _
    rw [List.toFinset_cons, q1ez fresh, ih nd.2]
    by_cases h : qkw mask w
    · simp [h, bool.mpr h]
    · have no : qwj mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
theorem qfw {mask : Nat} {roots first second : List Nat}
    (left : qjo mask roots first)
    (right : qjo mask (first ++ roots) second) :
    qjo mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : qjo mask bank vals) : qjo mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨qkz (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right
theorem q9z {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : qqm mask goal n pool) (supply : ∀ w ∈ pool, qbo mask bank w) :
    ∃ values, values.length ≤ n ∧ qjo mask bank values ∧
      qbo mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : q10r mask bank w)
        (tail : qqm mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ qjo mask bank values ∧
          qbo mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, qbo mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact q62 (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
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
    · apply add (w := q18u d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [q18u]⟩
theorem q43 {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : q1ex bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : qkc mask target state) :
    qit target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := qcd cut (qg2 cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - qm9 cut ws < minimum then
      if (qhe cut stock ws).length + (fuel - qm9 cut ws) < minimum then
        if (qg2 cut stock ws history).length + (fuel - qm9 cut ws) < minimum then
          (replay.length + (fuel - qm9 cut ws) < minimum) &&
            ws.all (fun w => qky cut (replay ++ stock) (w &&& cut))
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
  have pn : ¬qkw cut target := by simpa [qkw, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := qij live cut submask pn
  rw [← qe2 cut nd] at hn
  change n + qm9 cut ws ≤ k at hn
  have supply : ∀ w ∈ q9s cut ws.toFinset, qbo cut (replay ++ stock) w := by
    intro w hw
    simp only [q9s, qf3, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact q6h.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := q9z build supply
  have both := qfw (q0 cut _ history.reverse stock) built
  have hit : qbo cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact q62 (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega
theorem q3p {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (known : q1ey bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : qkc mask target state) :
    qiv target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (qit target state bound || qiv target bounds state) = false
    rw [q43 (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))
def qi3 (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem qqb (f : (Fin rows → Bool)) (i : Fin rows) :
    (qi3 f).getLsbD i.val = f i := by
  simp only [qi3, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem qnz (a b : (Fin rows → Bool)) :
    qi3 (fun i => a i && b i) = qi3 a &&& qi3 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, qqb a ⟨i, hi⟩, qqb b ⟨i, hi⟩, qqb _ ⟨i, hi⟩]
theorem qys (a b : (Fin rows → Bool)) :
    qi3 (fun i => a i || b i) = qi3 a ||| qi3 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, qqb a ⟨i, hi⟩, qqb b ⟨i, hi⟩, qqb _ ⟨i, hi⟩]
def qpe (f : (Fin rows → Bool)) : Nat := (qi3 f).toNat
def q1b9 (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  qpe fun i => word.testBit (sourceIndex i).val
theorem qlv : qpe (fun _ : Fin rows => false) = 0 := by
  have eq : qi3 (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [qqb _ ⟨i, hi⟩]
    simp
  simp [qpe, eq]
theorem qht (sourceIndex : Fin rows → Fin rows) : q1b9 sourceIndex 0 = 0 := by
  simpa [q1b9] using (qlv (rows := rows))
theorem qk5 (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1b9 sourceIndex (a &&& b) = q1b9 sourceIndex a &&& q1b9 sourceIndex b := by
  simp only [q1b9, Nat.testBit_and, qpe, qnz, BitVec.toNat_and]
theorem qol (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1b9 sourceIndex (a ||| b) = q1b9 sourceIndex a ||| q1b9 sourceIndex b := by
  simp only [q1b9, Nat.testBit_or, qpe, qys, BitVec.toNat_or]
theorem qjp (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    q1b9 sourceIndex (a ^^^ b) = q1b9 sourceIndex a ^^^ q1b9 sourceIndex b := by
  have eq : qi3 (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      qi3 (fun i => a.testBit (sourceIndex i).val) ^^^
      qi3 (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, qqb _ ⟨i, hi⟩, qqb _ ⟨i, hi⟩, qqb _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [q1b9, qpe, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem q3 (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : q1ex oldMask bank src minimum)
    (masks : q1b9 sourceIndex newMask = oldMask)
    (goal : q1b9 sourceIndex dst = src)
    (supply : ∀ w ∈ roots, qbo oldMask bank (q1b9 sourceIndex w)) :
    q1ex newMask roots dst minimum := by
  apply qx5 (q1b9 sourceIndex) (qht sourceIndex) masks
    (fun w => by rw [qjp, masks]) (qk5 sourceIndex) (qol sourceIndex) supply
  rwa [goal]
theorem qjs (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (q1b9 sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  qqb _ i
theorem q9p (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (q1b9 sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (qi3 _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)
theorem qk0 (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : q1e7 (qzw rows) a) (bb : q1e7 (qzw rows) b)
    (eq : q1b9 sourceIndex a = q1b9 sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [qjs, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, qzw, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]
theorem q1c2 (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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
theorem q1ea (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1es (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1f0 (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem q1f1 (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
def qi1 (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem qk7 {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : qi1 goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := q18u op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (qgf tail).2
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
    · exact q1c2 goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q1ea a b e i h1 h2 h3) (fun e i h1 h2 h3 => q1es a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact q1c2 goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => q1f0 a b e i h1 h2 h3) (fun e i h1 h2 h3 => q1f1 a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)
theorem qfa {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
        · exact ⟨a, Finset.mem_insert_self .., q1ea a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q1es a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., q1f0 a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            q1f1 a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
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
def qig (w : (Nat × Nat × Nat)) : Nat := w.1
def qji (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)
theorem q1u {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : qji mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    qig entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [qji, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, qt6 p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [qig, e] using hx)
    simpa [hw, qt6] using h
  have agree := qk6 live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [qt6, tp, falseBit] at agree
theorem q2q {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (qji mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map qig).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact q1u (List.all_eq_true.mp ok entry mem) sub live
theorem qdb {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : qjn mask target)
    (masked : ∀ w ∈ stock, q1e7 mask w)
    (ok : witnesses.all (qji mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : qjn cut (target &&& cut))
    (supplies : ∀ w ∈ stock, qbo cut cutStock (w &&& cut))
    (known : q1ex cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (q15r cut (witnesses.map qig).toFinset).card) :
    q1ex mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := q7z masked build hit proper
  have subW := q2q ok sub live
  have subFlat : q15r cut (witnesses.map qig).toFinset ⊆ q15r cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬qkw cut target := by simpa [qkw, qjn] using cutProper
  obtain ⟨n, budget, built⟩ := qij live cut submask pf
  have starts : ∀ w ∈ q9s cut S, qbo cut cutStock w := by
    intro w hw
    simp only [q9s, qf3, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys,len,built',out⟩ := q9z built starts
  have lower := known ys built' out
  omega
def q8l (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes
def q175 (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ q1b9 select mask = mask ∧ q1b9 select goal = goal
def q115 (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right
def qns (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true
theorem qc6 : qns (fun _ => 0) := by
  simp [qns]
theorem qh3 {f g : Nat → Nat} (hf : qns f) (hg : qns g) :
    qns (fun w => f w ||| g w) := by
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
theorem qda (mask n : Nat) : qns (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩
theorem q99 (mask n : Nat) : qns (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩
theorem qed (move : (List (Nat × Nat) × List (Nat × Nat))) : qns (q115 move) := by
  obtain ⟨left, right⟩ := move
  unfold q115
  apply qh3
  · induction left with
    | nil => exact qc6
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qh3 (qda part count) ih
  · induction right with
    | nil => exact qc6
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact qh3 (q99 part count) ih
def q18l (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (q115 step w)) move) w
theorem qil : qns id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]
theorem qe7 {f g : Nat → Nat} (hf : qns f) (hg : qns g) :
    qns (fun w => f (g w)) := by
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
theorem qcl (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : qns (q18l move) := by
  induction move with
  | nil => exact qil
  | cons op ops ih =>
    change qns (fun w => q18l ops (q115 op w))
    exact qe7 ih (qed op)
theorem qdl (select : Fin rows → Fin rows) : qns (q1b9 select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (q1b9 select w).testBit ii.val = true ↔ _
    rw [qjs]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (q1b9 select (2 ^ (select ii).val)).testBit ii.val = true
      rw [qjs, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (q1b9 select (2^j)).testBit ii.val = true at bit
      rw [qjs, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [q9p _ _ _ (Nat.le_of_not_gt inside)]
    simp [q9p _ _ _ (Nat.le_of_not_gt inside)]
theorem q1h {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : q1e7 (qzw rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q18l move (2 ^ i.val) = q1b9 select (2 ^ i.val))
    {w : Nat} (masked : q1e7 mask w) : q18l move w = q1b9 select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [qcl, qdl]
  have source {j : Nat} (bit : w.testBit j = true) :
      q18l move (2^j) = q1b9 select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, qzw, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩
theorem qft {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      q1b9 select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (q1b9 select (2 ^ j.val)).testBit pos.val = _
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
  · rw [q9p _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]
theorem q8n {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : q1e7 (qzw rows) mask)
    (gm : q1e7 mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      q18l move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : q18l move mask = mask) (sameGoal : q18l move goal = goal) :
    q175 mask goal select ∧ ∀ w, q1e7 mask w → q18l move w = q1b9 select w := by
  have agree {w : Nat} (hw : q1e7 mask w) : q18l move w = q1b9 select w :=
    q1h bm (fun i h => (basis i h).trans (qft left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [q1e7])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩
theorem qik {mask w : Nat} (bm : q1e7 (qzw rows) mask)
    (bw : q1e7 mask w) : q1e7 (qzw rows) w := by
  unfold q1e7 at *
  rw [← bw, Nat.land_assoc, bm, bw]
theorem q7e {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : q175 mask goal select) (maskBounds : q1e7 (qzw rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, q1e7 mask w) :
    LiveWord mask goal k t (S.image (q1b9 select)) := by
  let f := q1b9 select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : q1e7 mask a) (mb : q1e7 mask b) :
      f a = f b → a = b :=
    qk0 select auto.1 (qik maskBounds ma) (qik maskBounds mb)
  have proper {a : Nat} (ma : q1e7 mask a) (ha : qjn mask a) :
      qjn mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [q1e7]) (eq.trans (qht select).symm)),
      fun eq => ha.2 (inj ma (by simp [q1e7]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : q1e7 mask v)
      (ms : ∀ w ∈ S, q1e7 mask w) : f v ∉ S.image f := by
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
    have mv : q1e7 mask v := by
      apply qk4 (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, q1e7 mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change q1b9 select (mask ^^^ a) = _
      rw [qjp, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := q18u op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : q1e7 mask v := by
      apply qk4 (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, q18u]⟩
    have hnew : ∀ w ∈ insert v U, q1e7 mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = q18u op (f a) (f b) := by
      cases op
      · exact qk5 ..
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
def qez (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => qkh (q18l m w) next) ws
theorem qk3 {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, q18l m w = q1b9 select w) :
    (qez m ws).toFinset = ws.toFinset.image (q1b9 select) := by
  induction ws with
  | nil => simp [qez]
  | cons w ws ih =>
    change (qkh (q18l m w) (qez m ws)).toFinset = _
    rw [qdg, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]
def qrk (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0
def qq1 (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows
theorem qej (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (qq1 w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (qq1 w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]
def qm4 (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := qq1 w chart.val
def q185 (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (qrk chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (qrk chart (12+i.val)) = false)
def qjv (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (q185 goal c) (by unfold q185; infer_instance)
theorem qfz {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : qjv goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    q185 goal c := by
  subst chart
  unfold q185
  exact of_decide_eq_true ok
theorem qgl (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (qm4 chart w).testBit i = w.testBit (qrk chart i) := by
  exact qej w chart.val i (by rw [chart.property]; exact hi)
theorem qte {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : q185 goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (qrk chart i) = true := ok.1 ⟨i,hi⟩
theorem qqv {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : q185 goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (qrk chart (12+i)) = false := ok.2 ⟨i,hi⟩
theorem q6g {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : q185 goal chart) (nd : ws.Nodup) (kw : qi1 goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (qm4 chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (qrk chart p) (qrk chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (qm4 chart w))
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
      exact (rectangle _ _ _ _ (qte ok hp) (qte ok hp') (qqv ok hn)
        (qqv ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (qte ok (show q/12 < 12 by omega))
        (qqv ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (qte ok hp) (qqv ok hn)).2
      change (label (q/12) (q % 12)).testBit (qrk chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (qrk chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (qm4 chart w) (q/12) (q % 12) hp hn
        ((qgl chart w (by omega)).trans h.1)
        ((qgl chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw
theorem qk1 {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : q185 goal chart) (tight : ws.length = fuel + 1)
    (viable : qkc mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (qm4 chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (qgf live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact q6g ok nd (qk7 live hk)
def qg7 {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem q9g {α : Type} (word : Nat) (cont : Nat → α) :
    qg7 word cont = cont word := by cases word <;> rfl
def qdf (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => qg7 w (fun v => next (fun rest => k (v :: rest)))) words) cont
theorem q6i (words : List Nat) (cont : List Nat → Bool) :
    qdf words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change qg7 w (fun v => qdf ws (fun rest => cont (v :: rest))) = _
    rw [q9g, ih]
def q9c (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    qg7 (fuel - qm9 mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        qdf (qhe mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            qdf (qcm mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                qdf (qcd mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => qky mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)
theorem q32 (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    q9c target state bound = qit target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [q9c, qit, q6i, q9g, Nat.blt_eq]
def q9o (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => q9c target state bound || later) bounds
theorem q38 (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    q9o target bounds state = qiv target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (q9c target state bound || q9o target bounds state) =
      (qit target state bound || qiv target bounds state)
    rw [q32, ih]
def qa5 (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (qig entry))
def quc (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (qpf stock fuel token) else none
      else (previous (parent - 1)).bind (ql0 mask token)) (fuel + 1)) i
def q1ek (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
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
               | some m => saved.2.1 == qez m state.2.1
def qg6 (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      qg7 (p &&& w) (fun up =>
        qg7 (n &&& w) (fun down =>
          rest up down &&
            qg7 (p ^^^ up) (fun offP =>
              qg7 (if directed then n else n ^^^ down) (rest offP))))) ws
theorem qkf {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem qx {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : qg6 directed ws positive negative = false) :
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
      qg7 (positive &&& w) (fun up =>
        qg7 (negative &&& w) (fun down =>
          qg6 directed ws up down &&
            qg7 (positive ^^^ up) (fun offP =>
              qg7 (if directed then negative else negative ^^^ down)
                (qg6 directed ws offP))))) = false at fail
    simp only [q9g, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := qkf hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply qkf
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
theorem q55 {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : q1e7 mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    qg6 directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : qg6 directed ws goal (mask ^^^ goal) = false := by
    cases h : qg6 directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := qx openPair
  have pm := qae goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => qae goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := qk6 live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,qt6] using agree w (List.mem_toFinset.mp hw))
    simp [qt6, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := qfa live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same
def qam (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      qg7 tag.1 (fun up => qg7 tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use
theorem q6e (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    qam tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change qg7 a (fun up => qg7 b (fun down =>
      qam rest (fun tail => use ((up,down)::tail)))) = _
    simp only [q9g, ih]
def q19 (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2
def qg0 (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))
def qcr (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      qg7 (q19 directed full tag) (fun column =>
        more (fun acc =>
          qg7 (acc.1 ||| column) (fun once =>
            qg7 (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              qg7 (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use
theorem q7q (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : qcr directed full tags use =
    use (tags.foldr (fun tag acc => qg0 acc (q19 directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change qg7 (q19 directed full tag) (fun column =>
      qcr directed full tags (fun acc =>
        qg7 (acc.1 ||| column) (fun once =>
          qg7 (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            qg7 (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [q9g, ih]
    rfl
def qkd (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      qg7 (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0
def qdo (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else q19 directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else q19 directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  qg7 ((rest ||| q19 directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [q1dj sample.1 18 (qkd missing)])
def qah (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)
theorem qgi {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : q1e7 mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : qah mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := qk6 live ((qae masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, qt6] using pair)
    simp [qt6, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := qfa live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair
def qtw (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (qm4 c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !qg6 true ws goal (mask ^^^ goal)
         else !qg6 false ws goal (mask ^^^ goal))))
def qgc (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1
def qk9 (n fuel token : Nat) : Bool :=
  qgc n (token / 4 % 3) (token % 4) > (fuel-1) + 1
def q16f (ws : List Nat) (op keep x y : Nat) : List Nat :=
  qrc (op == 2 || keep.testBit 1) y (qrc (keep.testBit 0) x ws)
def qh8 (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x
def q9u (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, qkh out (q16f ws op keep x y), (out,x,y) :: history)
theorem q4i {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    q9u mask state a b op keep x y (qh8 mask op x y) =
      ql0 mask (qpy a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := q6l (a := a) hb hop hk
  simp only [ql0, keepEq, opEq, aEq, bEq]
  rfl
def qhi (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, q1dj positive width i, q1dj negative width i) :: next (i+1)) stock) 0
def qkl (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token
def qk8 (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank
def qfq (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank
def qj9 (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (qh8 mask op x.1 y.1, qh8 full op x.2.1 y.2.1, qh8 full op x.2.2 y.2.2)
  qfq tag (qk8 (op == 2 || keep.testBit 1) y.1 (qk8 (keep.testBit 0) x.1 bank))
def qfb (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then qkl root token
      else qj9 mask (qzw width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags
def qeu (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& qzw 512) ||| (tail <<< 512)) ws
def qgk (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n
def qjl (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))
def qbu (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    qg7 code (fun code =>
      qg7 (code &&& 511) (fun p =>
        qg7 (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))
theorem qhq {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (qeu ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& qzw 512) ||| (qeu ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [qzw, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, qzw, Nat.testBit_two_pow_sub_one, past, ih hi]
theorem qh9 {length i : Nat} (inside : i < length) :
    (qgk length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (qgk length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]
def q4e (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  qg7 (qeu state.2.1) (fun packed =>
    qg7 (qgk n) (fun marks =>
      qam tags (fun tags =>
    qg7 (qzw sample.2) (fun full =>
      qcr false full tags (fun normal =>
        qcr true full tags (fun tight =>
          let visit := fun a b op retains =>
            qg7 (state.2.1.getD a 0) (fun x =>
              qg7 (state.2.1.getD b 0) (fun y =>
                qg7 (qh8 mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  qg7 (qh8 full op xs.1 ys.1) (fun up =>
                    qg7 (qh8 full op xs.2 ys.2) (fun down =>
                      qma 0 retains (fun keep =>
                        let token := qpy a b op keep
                        if qk9 n state.1 token then true else
                          let directed := qgc n op keep == (state.1-1)+1
                          let pairs := qdo sample full normal tight xs ys (up,down) directed op keep
                          let erased := qjl a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if qbu mask goal packed marks erased out directed pairs then true
                          else match q9u mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => qdf ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || qtw mask goal chart cut child)))))))
          qma 0 n (fun a =>
            visit a a 2 2 && qma (a+1) (n-(a+1)) (fun b =>
              qma 0 2 (fun op => visit a b op 4)))))))))
def qkb (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)
theorem qa1 {mask : Nat} {ws : List Nat} (ok : qkb mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, q1e7 mask w := by
  simp only [qkb, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩
def qer (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => qdf ws (fun forced =>
      qkb mask forced && q4e mask goal chart cut
        (q1ek count states moves links (i+1)) (fuel, forced, history) sample (tags i))
def qc3 (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  qma 0 (2^stock.length) fun token =>
    let state := qpf stock fuel token
    !qa5 witnesses state.2.1 || qtw mask goal chart cut state || reference token state
theorem qes {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q1e7 mask goal) (chartOK : ∀ c, chart = some c → q185 goal c)
    (viable : qkc mask goal state) (noCut : cut state = false) :
    qtw mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (qgf live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [qtw, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := q55 (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (qm4 c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : qkc mask goal (fuel,ws,[]) := viable
        have ok := qk1 (chartOK c opt) tight vt
        simp [ok]
    simp [qtw, fit, hz, tight, dir, noCut, noChart]
  · have sep := q55 (directed := false) masked live (by simp)
    simp [qtw, fit, hz, tight, sep, noCut]
theorem q6z (w : Nat) (ws : List Nat) :
    (qkh w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: qkh w ws).length = _
    split <;> simp [ih]
theorem qav (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (qrc keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [qrc]
theorem qff {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : ql0 mask token state = some child)
    (wide : qk9 state.2.1.length state.1 token = true) :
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
  let rest := qrc b y (qrc a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, qkh z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, qkh z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (qkh z rest).length > fuel - 1 + 1
  rw [q6z]
  have h1 := qav a x ws
  have h2 := qav b y (qrc a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega
theorem qju {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ qrc keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [qrc, nd.mem_erase_iff, and_comm] using h
  · simpa [qrc] using h
theorem qg3 {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (qrc keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd
theorem q4 {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : qbu mask goal (qeu ws) (qgk ws.length)
      (qjl a b left right) out directed pairs = true) :
    qah mask goal directed
      (out :: qrc right (ws.getD b 0) (qrc left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [q9g, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := qju (qg3 nd left (ws.getD a 0)) later
  have leftMem := qju nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (qjl a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [qjl, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := qgk ws.length
  let signal := qeu ws
  have mark : marks.testBit (512*i) = true := qh9 inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, qhq inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ qjl a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢
theorem qgr {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : q1e7 mask goal) (viable : qkc mask goal child)
    (parent : state.2.1.Nodup) (eval : q9u mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    qbu mask goal (qeu state.2.1) (qgk state.2.1.length)
      (qjl a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (qgc state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := q4 parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := q16f ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, qkh out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,qkh out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (qgf live).2
  change (qkh out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, q6z] at size
  have same : (out::bank).toFinset = (qkh out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, qbl]
  have openBank := qgi (pairs := pairs)
    (directed := qgc ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (qgc ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := qav (keep.testBit 0) x ws
    have second := qav (op == 2 || keep.testBit 1) y (qrc (keep.testBit 0) x ws)
    change qgc ws.length op keep = (fuel-1)+1 at exactBudget
    unfold qgc at exactBudget
    dsimp only [bank, q16f] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)
theorem ql2 {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : q4e mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : ql0 mask (qpy a b op keep) state = some child)
    (masked : q1e7 mask goal) (viable : qkc mask goal child) (nd : state.2.1.Nodup)
    (openChild : qtw mask goal chart cut child = false) :
    ref (qpy a b op keep) child = true := by
  have narrow : qk9 state.2.1.length state.1 (qpy a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := qff eval h
    obtain ⟨f,w,path⟩ := child
    simp [qtw, tooMany] at openChild
  simp only [q4e, q6e, q9g, q7q,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := qgp checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := qgp unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := q4i (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := qgr masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,q6i,early,openChild,Bool.or_false] using atKeep
  · have atB := qgp binary (i := b) (by omega) (by omega)
    have atOp := qgp atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := qgp atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := q4i (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := qgr masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,q6i,early,openChild,Bool.or_false] using atKeep
theorem q9d {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : ql0 mask token state = some child)
    (masked : ∀ w ∈ state.2.1, q1e7 mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, q1e7 mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := qrc (op == 2 || keep.testBit 1) y (qrc (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, qkh z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, qkh z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : qbo mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : q1e7 mask z := by
    apply qk4 masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases qbl.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply qjt (keep.testBit 0) x ws w
    exact qjt (op == 2 || keep.testBit 1) y _ w other
def qj2 (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, q175 mask goal select ∧
      ∀ w, q1e7 mask w → q18l m w = q1b9 select w
def qyx (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray
def q1 {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& qzw width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q18l move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q18l move mask = mask ∧ q18l move goal = goal
def q84 {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& qzw width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      q18l move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    q18l move mask = mask ∧ q18l move goal = goal)
theorem q1v {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : q84 mask goal entry = true) : q1 mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold q1
  exact of_decide_eq_true ok
theorem q7c {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (q84 mask goal) = true) :
    qj2 mask goal width (qyx cert) := by
  intro i m get
  simp only [qyx, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      q1v (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, q8n left right bm gm basis mm mg⟩
theorem qld {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : q1e7 (qzw width) mask)
    (valid : qj2 mask goal width moves)
    (masked : ∀ w ∈ state.2.1, q1e7 mask w)
    (ok : q1ek count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold q1ek at ok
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
          have same : saved.2.1 = qez m state.2.1 := beq_iff_eq.mp last
          rw [same, qk3 (fun w hw => agree w (masked w hw))]
          exact q7e auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))
theorem qh1 {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : q1e7 (qzw width) mask)
    (goalMask : q1e7 mask goal)
    (chartOK : ∀ c, chart = some c → q185 goal c)
    (cutSound : ∀ s, qkc mask goal s → cut s = false)
    (autos : qj2 mask goal width moves)
    (verified : qma 0 count (qer mask goal chart cut count
      (quc mask stock fuel forest) moves links sample tags) = true):
    ∀ cap i saved, i < count → quc mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := quc mask stock fuel forest
    change states i = some s at stateEq
    have checked := qgp verified (Nat.zero_le i) (by simpa using iBound)
    change qer mask goal chart cut count states moves links sample tags i = true at checked
    simp only [qer, stateEq, q6i, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := qa1 checked.1
    have ok := checked.2
    have viable : qkc mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [q4e, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases qfv wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := ql2 ok ha legal eval goalMask cv nd (qes goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := q9d eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      qld maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail
theorem qwp {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : q1e7 (qzw width) mask)
    (goalMask : q1e7 mask goal) (proper : qjn mask goal)
    (chartOK : ∀ c, chart = some c → q185 goal c)
    (autos : qj2 mask goal width moves)
    (stockMasked : ∀ w ∈ stock, q1e7 mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (qji mask goal stock) = true)
    (known : q1ey bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : qc3 mask goal chart (q9o goal bounds) witnesses
      (q1ek count (quc mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : qma 0 count (qer mask goal chart (q9o goal bounds)
      count (quc mask stock fuel forest) moves links sample tags) = true) :
    q1ex mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := q7z stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := qpo stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := qpf stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : qkc mask goal state := by
    refine ⟨(q5d stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : qkc mask goal s) : q9o goal bounds s = false := by
    rw [q38]
    exact q3p known submasks h
  have openRoot := qes goalMask chartOK v (cutOpen _ v)
  have allowed : qa5 witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact q1u (List.all_eq_true.mp essential entry mem) sub live
  have checked := qgp rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!qa5 witnesses state.2.1 || qtw mask goal chart (q9o goal bounds) state ||
    q1ek count (quc mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := qh1 maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, q1e7 mask w := by
    intro w hw
    exact stockMasked _ ((q5d stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := qld maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan
def qac (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := q1dj index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := q1dj data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)
def q75 (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices
theorem q2 {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, q1e7 mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
theorem q5o {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => qky oldMask old (rename w)) = true) :
    ∀ w ∈ new, qbo oldMask old (rename w) := by
  intro w hw
  exact q6h.mp (List.all_eq_true.mp h w hw)
def qku {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def q129 {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [qku bank g]
theorem qjq {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem qp2 {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem qqr {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem qjw {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (qku bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [qku, PEqualNP.CircuitLowerBounds.GateOp.eval, qp2, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qjq bank i.val k
  · simp only [qku, PEqualNP.CircuitLowerBounds.GateOp.eval, qqr, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact qjq bank i.val k
  · simp only [qku, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, qjq]
theorem qhk {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl q129 bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (q129 bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [q129, List.map_append, List.map_cons, List.map_nil,
        qjw bank i g (hfan g List.mem_cons_self).1]
    rw [ih (q129 bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
theorem qhw {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    q10r (qzw rows) (bank.map BitVec.toNat) (qku bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : qbo (qzw rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : qbo (qzw rows) (bank.map BitVec.toNat) (qzw rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact q6n (by simpa [qku, qzw] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact q6n (by simpa [qku] using q8z bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, q8z bank a, q8z bank b,
            Or.inl (by simp [qku, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact q6n (by simpa [qku] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact q6n (by simpa [qku] using q8z bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, q8z bank a, q8z bank b,
            Or.inr (by simp [qku, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [qku] using q1e1 (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, q8z bank a, by simpa [qku] using q1e1 (bank.getD a 0)⟩
theorem qm2 {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ qjo (qzw rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl q129 bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := qku bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (q129 bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (q129 bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [q129, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨qhw bank g hg.1 hg.2, qfs ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem qkx {m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : q1ex m1 b1 g1 min) : q1ex m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h
theorem qim {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl q129 raw).getD C.output 0 = goal := by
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
  have hbits := qhk raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← qjq]
theorem qfy {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : q1ex (qzw (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := qm2 raw C.gates hfan
  let eb := C.gates.foldl q129 raw
  have same : eb.getD C.output 0 = goal := qim raw goal A hRaw hGoal C hfan hrep
  have av : qbo (qzw (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega
theorem q1q {mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : q1ex mask stock goal min) : q1ex mask raw goal min := by
  have hs : ∀ w ∈ raw, qbo mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  intro values built available
  exact bound values (qfs hs built) (q62 (by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact Or.inr (Or.inr (List.mem_append_left _ h))
    · exact q62 (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (hs w h)
  ) available)
def q1f4 : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
def q1ew : Nat := 0x1a6c36396
def q1ev : Nat := 0x618
abbrev q1dr : Nat := q1ew &&& q1ev
abbrev qgo : List Nat := q75 q1ev q1f4 [0, 9, 10, 1]
def q1et : (Nat × List Nat × Nat × Nat) := (q1ev, qgo, 3, q1dr)
def q1e3 : List (Nat × List Nat × Nat × Nat) := []
def q1as : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[4, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def qwi : (Nat × Nat) := (0x50240604, 2)
def qhv := q8l qgo []
def q11n : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x4 0x78a8a83 6 3 4 2 1 3
def q1dw : (Nat → Nat × Nat) := fun i => qkv 3 7 0xc141418 i
def q1e8 := qfb q1ev 2 (qhi qgo 0x99 0xa5 2) 2 q1dw
def qzt := quc q1ev qgo 2 q1dw
def qjm : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q1ad := qyx qjm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q146 : qj2 q1ev q1dr 36 q1ad := q7c (by decide +kernel)
def q17s := qer q1ev q1dr q1as (q9o q1dr q1e3) 4 qzt q1ad q11n qwi q1e8
def qxu (token : Nat) : Bool :=
  let s := qpf qgo 2 token
  !qa5 qhv s.2.1 || qtw q1ev q1dr q1as (q9o q1dr q1e3) s ||
  q1ek 4 qzt q1ad q11n 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgm : qma 0 16 qxu = true := by decide +kernel
theorem q154 : qc3 q1ev q1dr q1as (q9o q1dr q1e3) qhv (q1ek 4 qzt q1ad q11n 0) qgo 2 = true := qgm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10w : qma 0 4 q17s = true := by decide +kernel
theorem qwf : qma 0 4 q17s = true := q10w
theorem q166 : q1ey q1e3 := show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q176 : q1ex q1ev qgo q1dr 3 := by
  apply qwp _ _ _ _ q146 _ _ _ q166 _ q154 qwf
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qgo; decide +kernel
  · decide +kernel
  · simp only [q1e3, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def q1dt : Nat := 0x18600
abbrev q1du : Nat := q1ew &&& q1dt
abbrev qg1 : List Nat := q75 q1dt q1f4 [1, 9, 10, 2]
def q1ep : (Nat × List Nat × Nat × Nat) := (q1dt, qg1, 3, q1du)
def q1eg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d65544d244e34c2c81cf4061440c9282040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1am : q1ex q1dt qg1 q1du 3 := by
  apply q3 q1eg q176
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1dz : Nat := 0x28a00
abbrev q1eq : Nat := q1ew &&& q1dz
abbrev qfd : List Nat := q75 q1dz q1f4 [1, 9, 11, 2]
def q1e4 : (Nat × List Nat × Nat × Nat) := (q1dz, qfd, 3, q1eq)
def q1e0 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d65544d240e34c2881cf4461440c92c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q19q : q1ex q1dz qfd q1eq 3 := by
  apply q3 q1e0 q176
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1ds : Nat := 0x480480
abbrev q1dl : Nat := q1ew &&& q1ds
abbrev qf6 : List Nat := q75 q1ds q1f4 [1, 7, 10, 3]
def q1dv : (Nat × List Nat × Nat × Nat) := (q1ds, qf6, 3, q1dl)
def q1e2 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d55124503ce34c2c92135861440c7282040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18t : q1ex q1ds qf6 q1dl 3 := by
  apply q3 q1e2 q176
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1en : Nat := 0x600600
abbrev q1er : Nat := q1ew &&& q1en
abbrev qfl : List Nat := q75 q1en q1f4 [1, 9, 10, 3]
def q1ei : (Nat × List Nat × Nat × Nat) := (q1en, qfl, 3, q1er)
def q1dq (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d44d24503ce34c2c81d55861440c9282040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1cs : q1ex q1en qfl q1er 3 := by
  apply q3 q1dq q176
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1eh : Nat := 0x30000030
abbrev q1dm : Nat := q1ew &&& q1eh
abbrev qg8 : List Nat := q75 q1eh q1f4 [0, 10, 11, 4]
def q1do : (Nat × List Nat × Nat × Nat) := (q1eh, qg8, 3, q1dm)
def q1dn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de6da6585d65544d24503ce34c2ca25c7481c60c4142040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q125 : q1ex q1eh qg8 q1dm 3 := by
  apply q3 q1dn q176
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1ej : Nat := 0x69a
abbrev q1ed : Nat := q1ew &&& q1ej
abbrev qgg : List Nat := q75 q1ej q1f4 [0, 7, 9, 10, 1]
def q1dh : (Nat × List Nat × Nat × Nat) := (q1ej, qgg, 4, q1ed)
def q1e5 : List (Nat × List Nat × Nat × Nat) := [q1et]
def q14p : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 4, 7, 9, 1, 1, 1, 1, 1, 1, 1, 1, 3, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def qxf : (Nat × Nat) := (0x50240609050100601, 4)
def qip := q8l qgg []
def q12y : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x2 0x2e0d 4 2 5 1 1 2
def q1e6 : (Nat → Nat × Nat) := fun i => qkv 1 5 0x1a i
def q1di := qfb q1ej 4 (qhi qgg 0xc2c13 0xaa505 4) 3 q1e6
def q10o := quc q1ej qgg 3 q1e6
def qkn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d65544d24503ce34c2c31080461492821c0 6 i.val)
def q97 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d65544d24503ce34c2c31080461492821c0 6 i.val)
def qkp : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffff965, 0), (0x10, 5), (0x2, 6), (0x8, 7)], [(0x200, 5), (0x80, 6), (0x400, 7)])], qkn, q97)]
def q1c4 := qyx qkp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1be : qj2 q1ej q1ed 36 q1c4 := q7c (by decide +kernel)
def q1c8 := qer q1ej q1ed q14p (q9o q1ed q1e5) 1 q10o q1c4 q12y qxf q1di
def qv5 (token : Nat) : Bool :=
  let s := qpf qgg 3 token
  !qa5 qip s.2.1 || qtw q1ej q1ed q14p (q9o q1ed q1e5) s ||
  q1ek 1 q10o q1c4 q12y 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qgj : qma 0 32 qv5 = true := by decide +kernel
theorem q12d : qc3 q1ej q1ed q14p (q9o q1ed q1e5) qip (q1ek 1 q10o q1c4 q12y 0) qgg 3 = true := qgj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qve : qma 0 1 q1c8 = true := by decide +kernel
theorem qqy : qma 0 1 q1c8 = true := qve
theorem q1co : q1ey q1e5 := qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) q176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14c : q1ex q1ej qgg q1ed 4 := by
  apply qwp _ _ _ _ q1be _ _ _ q1co _ q12d qqy
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qgg; decide +kernel
  · decide +kernel
  · simp only [q1e5, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1el : Nat := 0x71c
abbrev q1dy : Nat := q1ew &&& q1el
abbrev qgb : List Nat := q75 q1el q1f4 [0, 8, 9, 10, 1]
def q1df (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d65544d24503ce34c2ca2472061440c1080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1bd : q1ex q1el qgb q1dy 4 := by
  apply q3 q1df q14c
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1dx : Nat := 0x18618
abbrev q1eb : Nat := q1ew &&& q1dx
abbrev qey : List Nat := q75 q1dx q1f4 [0, 1, 9, 10, 2]
def q1eu : (Nat × List Nat × Nat × Nat) := (q1dx, qey, 4, q1eb)
def q1ee : List (Nat × List Nat × Nat × Nat) := [q1et, q1ep]
def q1b2 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[9, 4, 16, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3, 10, 15, 3, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def qtz : (Nat × Nat) := (0x78401410078241409, 4)
def qhz := q8l qey []
def q14e : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x3 0xb8d06 4 2 4 2 1 2
def q1e9 : (Nat → Nat × Nat) := fun i => qkv 2 6 0x38a18 i
def q1em := qfb q1dx 4 (qhi qey 0xcc330 0xa5a50 4) 3 q1e9
def q101 := quc q1dx qey 3 q1e9
def qj5 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def q17j := qyx qj5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16g : qj2 q1dx q1eb 36 q17j := q7c (by decide +kernel)
def q172 := qer q1dx q1eb q1b2 (q9o q1eb q1ee) 3 q101 q17j q14e qtz q1em
def quv (token : Nat) : Bool :=
  let s := qpf qey 3 token
  !qa5 qhz s.2.1 || qtw q1dx q1eb q1b2 (q9o q1eb q1ee) s ||
  q1ek 3 q101 q17j q14e 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qen : qma 0 32 quv = true := by decide +kernel
theorem q1bw : qc3 q1dx q1eb q1b2 (q9o q1eb q1ee) qhz (q1ek 3 q101 q17j q14e 0) qey 3 = true := qen
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx2 : qma 0 3 q172 = true := by decide +kernel
theorem q100 : qma 0 3 q172 = true := qx2
theorem q17t : q1ey q1ee := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) q1am) q176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1cy : q1ex q1dx qey q1eb 4 := by
  apply qwp _ _ _ _ q16g _ _ _ q17t _ q1bw q100
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qey; decide +kernel
  · decide +kernel
  · simp only [q1ee, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1ec : Nat := 0x1a680
abbrev q1dk : Nat := q1ew &&& q1ec
abbrev qf2 : List Nat := q75 q1ec q1f4 [1, 7, 9, 10, 2]
def q1ef : (Nat × List Nat × Nat × Nat) := (q1ec, qf2, 4, q1dk)
def q1dp (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d65544d244e30b20614f4043430892811c0 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1cj : q1ex q1ec qf2 q1dk 4 := by
  apply q3 q1dp q14c
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q150 : Nat := 0x2aa80
abbrev q162 : Nat := q1ew &&& q150
abbrev qc5 : List Nat := q75 q150 q1f4 [1, 7, 9, 11, 2]
def q1bx : (Nat × List Nat × Nat × Nat) := (q150, qc5, 4, q162)
def q199 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d65544d240e30a20614f4443430892c11c0 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtp : q1ex q150 qc5 q162 4 := by
  apply q3 q199 q14c
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q151 : Nat := 0x38e00
abbrev q1bh : Nat := q1ew &&& q151
abbrev qby : List Nat := q75 q151 q1f4 [1, 9, 10, 11, 2]
def q18e : (Nat × List Nat × Nat × Nat) := (q151, qby, 4, q1bh)
def q1az (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d65544d23912cd3081cf2461440d0282040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsd : q1ex q151 qby q1bh 4 := by
  apply q3 q1az q1cy
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q11b : Nat := 0x480492
abbrev q17x : Nat := q1ew &&& q11b
abbrev qaf : List Nat := q75 q11b q1f4 [0, 1, 7, 10, 3]
def q19m : (Nat × List Nat × Nat × Nat) := (q11b, qaf, 4, q17x)
def q1ce (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d55124503ce34c2c92131c60450d6282100 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qut : q1ex q11b qaf q17x 4 := by
  apply q3 q1ce q14c
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q15c : Nat := 0x492480
abbrev q13a : Nat := q1ew &&& q15c
abbrev qd5 : List Nat := q75 q15c q1f4 [1, 2, 7, 10, 3]
def q132 : (Nat × List Nat × Nat × Nat) := (q15c, qd5, 4, q13a)
def q14z (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d551244f38c2c92061531c4343096281400 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy4 : q1ex q15c qd5 q13a 4 := by
  apply q3 q14z q14c
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1d5 : Nat := 0x600618
abbrev q1aq : Nat := q1ew &&& q1d5
abbrev qcp : List Nat := q75 q1d5 q1f4 [0, 1, 9, 10, 3]
def q182 : (Nat × List Nat × Nat × Nat) := (q1d5, qcp, 4, q1aq)
def q1b7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d44d24503d654e34c2ca2481c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsn : q1ex q1d5 qcp q1aq 4 := by
  apply q3 q1b7 q1cy
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q16i : Nat := 0x680680
abbrev q15i : Nat := q1ew &&& q16i
abbrev qbz : List Nat := q75 q16i q1f4 [1, 7, 9, 10, 3]
def q1bb : (Nat × List Nat × Nat × Nat) := (q16i, qbz, 4, q15i)
def q17h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d449140f38954d30b20a5861440c74c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtl : q1ex q16i qbz q15i 4 := by
  apply q3 q17h q1cy
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q11d : Nat := 0x8a2022
abbrev q121 : Nat := q1ew &&& q11d
abbrev qdc : List Nat := q75 q11d q1f4 [0, 2, 7, 11, 3]
def q171 : (Nat × List Nat × Nat × Nat) := (q11d, qdc, 4, q121)
def q13h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da65859551240f38c2ca2481d30463440d7142440 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzn : q1ex q11d qdc q121 4 := by
  apply q3 q13h q14c
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q18p : Nat := 0x8a2880
abbrev q19u : Nat := q1ew &&& q18p
abbrev qci : List Nat := q75 q18p q1f4 [1, 2, 7, 11, 3]
def q188 : (Nat × List Nat × Nat × Nat) := (q18p, qci, 4, q19u)
def q19t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da65859551240f38c2892061531c43430972c1440 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrh : q1ex q18p qci q19u 4 := by
  apply q3 q19t q14c
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q16h : Nat := 0x980026
abbrev q1ac : Nat := q1ew &&& q16h
abbrev qb8 : List Nat := q75 q16h q1f4 [0, 7, 8, 11, 3]
def q170 : (Nat × List Nat × Nat × Nat) := (q16h, qb8, 4, q1ac)
def q145 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da65859549140f38250d30b2855c92071814c40c0 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q102 : q1ex q16h qb8 q1ac 4 := by
  apply q3 q145 q1cy
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q12v : Nat := 0x980980
abbrev q17v : Nat := q1ew &&& q12v
abbrev qee : List Nat := q75 q12v q1f4 [1, 7, 8, 11, 3]
def q169 : (Nat × List Nat × Nat × Nat) := (q12v, qee, 4, q17v)
def q12a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da65859549140f38850d30a24b5c61440c74c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qze : q1ex q12v qee q17v 4 := by
  apply q3 q12a q1cy
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1cr : Nat := 0xc80032
abbrev q15p : Nat := q1ew &&& q1cr
abbrev qd7 : List Nat := q75 q1cr q1f4 [0, 7, 10, 11, 3]
def q18g : (Nat × List Nat × Nat × Nat) := (q1cr, qd7, 4, q15p)
def q118 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da65855449140f38d30b2892135c75860c1142100 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvf : q1ex q1cr qd7 q15p 4 := by
  apply q3 q118 q14c
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q13x : Nat := 0xc80c80
abbrev q123 : Nat := q1ew &&& q13x
abbrev qdu : List Nat := q75 q13x q1f4 [1, 7, 10, 11, 3]
def q17e : (Nat × List Nat × Nat × Nat) := (q13x, qdu, 4, q123)
def q130 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da65855449140f3972cd3092131c61440d6282040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv2 : q1ex q13x qdu q123 4 := by
  apply q3 q130 q1cy
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q19e : Nat := 0xd00d00
abbrev q11t : Nat := q1ew &&& q19e
abbrev qdj : List Nat := q75 q19e q1f4 [1, 8, 10, 11, 3]
def q1cz : (Nat × List Nat × Nat × Nat) := (q19e, qdj, 4, q11t)
def q173 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da65855349140f3972cd3091d42061440d6282040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv6 : q1ex q19e qdj q11t 4 := by
  apply q3 q173 q1cy
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q16x : Nat := 0xe00e00
abbrev q18k : Nat := q1ew &&& q16x
abbrev qcj : List Nat := q75 q16x q1f4 [1, 9, 10, 11, 3]
def q136 : (Nat × List Nat × Nat × Nat) := (q16x, qcj, 4, q18k)
def q12q (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da65851349140f3972cd3081d52461440d6282040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyj : q1ex q16x qcj q18k 4 := by
  apply q3 q12q q1cy
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q135 : Nat := 0x12480012
abbrev q1by : Nat := q1ew &&& q135
abbrev qe4 : List Nat := q75 q135 q1f4 [0, 3, 7, 10, 4]
def q1cd : (Nat × List Nat × Nat × Nat) := (q135, qe4, 4, q1by)
def q181 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75b6985d55124503ce34c2ca2481dc5861050d94c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsa : q1ex q135 qe4 q1by 4 := by
  apply q3 q181 q14c
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1b6 : Nat := 0x22880022
abbrev q13d : Nat := q1ew &&& q1b6
abbrev qb9 : List Nat := q75 q1b6 q1f4 [0, 3, 7, 11, 4]
def q196 : (Nat × List Nat × Nat × Nat) := (q1b6, qb9, 4, q13d)
def q18j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de71b6985955124503ce34c2ca2481d30466440d7142740 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwr : q1ex q1b6 qb9 q13d 4 := by
  apply q3 q18j q14c
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1ct : Nat := 0x30c00030
abbrev q1br : Nat := q1ew &&& q1ct
abbrev qeg : List Nat := q75 q1ct q1f4 [0, 3, 10, 11, 4]
def q1aa : (Nat × List Nat × Nat × Nat) := (q1ct, qeg, 4, q1br)
def q16a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de6da6585544d24503ce34c2ca2481dc10658309d1415c0 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyd : q1ex q1ct qeg q1br 4 := by
  apply q3 q16a q14c
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q18b : Nat := 0x32000032
abbrev q117 : Nat := q1ew &&& q18b
abbrev qea : List Nat := q75 q18b q1f4 [0, 7, 10, 11, 4]
def q19v : (Nat × List Nat × Nat × Nat) := (q18b, qea, 4, q117)
def q15o (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de6da61759551349140f38d30b28921c7476460c4142040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzq : q1ex q18b qea q117 4 := by
  apply q3 q15o q14c
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1bp : Nat := 0x32c80000
abbrev q17g : Nat := q1ew &&& q1bp
abbrev qaw : List Nat := q75 q1bp q1f4 [3, 7, 10, 11, 4]
def q18d : (Nat × List Nat × Nat × Nat) := (q1bp, qaw, 4, q17g)
def q1d7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de6da6155124503ce34c2ca2481c615c6447430964c15c0 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qum : q1ex q1bp qaw q17g 4 := by
  apply q3 q1d7 q14c
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q13j : Nat := 0xc80c80000
abbrev q17w : Nat := q1ew &&& q13j
abbrev qat : List Nat := q75 q13j q1f4 [3, 7, 10, 11, 5]
def q16e : (Nat × List Nat × Nat × Nat) := (q13j, qat, 4, q17w)
def q148 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x86079d71b6996155124503ce34c2d78ca2481d37c61440d6882040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr4 : q1ex q13j qat q17w 4 := by
  apply q3 q148 q1cy
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q12b : Nat := 0x79e
abbrev q16z : Nat := q1ew &&& q12b
abbrev qbi : List Nat := q75 q12b q1f4 [0, 7, 8, 9, 10, 1]
def qgt := q8l qbi []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxt : q1ex q12b qbi q16z 4 := by
  apply qdb (witnesses := qgt) (cut := q1el)
  · unfold qjn; decide +kernel
  · exact q2 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qjn; decide +kernel
  · exact q5o (old := qgb) (by decide +kernel)
  · exact q1bd
  · decide +kernel
def q193 : Nat := 0x3ae80
abbrev q131 : Nat := q1ew &&& q193
abbrev qbx : List Nat := q75 q193 q1f4 [1, 7, 9, 10, 11, 2]
def q16o : List (Nat × List Nat × Nat × Nat) := [q1bx, q18e]
def qrt : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 9, 13, 16, 17, 7, 7, 7, 7, 7, 7, 7, 10, 11, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def qoa : (Nat × Nat) := (0x0, 0)
def qeo := q8l qbx []
def qtk : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q11q : (Nat → Nat × Nat) := fun _ => (0,0)
def q12m := qfb q193 0 (qhi qbx 0x0 0x0 0) 4 q11q
def qop := quc q193 qbx 4 q11q
def qix : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def quq := qyx qix
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw5 : qj2 q193 q131 36 quq := q7c (by decide +kernel)
def qxm := qer q193 q131 qrt (q9o q131 q16o) 0 qop quq qtk qoa q12m
def qlg (token : Nat) : Bool :=
  let s := qpf qbx 4 token
  !qa5 qeo s.2.1 || qtw q193 q131 qrt (q9o q131 q16o) s ||
  q1ek 0 qop quq qtk 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbh : qma 0 64 qlg = true := by decide +kernel
theorem qym : qc3 q193 q131 qrt (q9o q131 q16o) qeo (q1ek 0 qop quq qtk 0) qbx 4 = true := qbh
theorem qqn : qma 0 0 qxm = true := rfl
theorem qt8 : q1ey q16o := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qsd) qtp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxb : q1ex q193 qbx q131 5 := by
  apply qwp _ _ _ _ qw5 _ _ _ qt8 _ qym qqn
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qbx; decide +kernel
  · decide +kernel
  · simp only [q16o, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q12l : Nat := 0x492492
abbrev q15j : Nat := q1ew &&& q12l
abbrev qc0 : List Nat := q75 q12l q1f4 [0, 1, 2, 7, 10, 3]
def q11j : (Nat × List Nat × Nat × Nat) := (q12l, qc0, 4, q15j)
def q18n (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d551244f38c2c92061531cd043096290100 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzi : q1ex q12l qc0 q15j 4 := by
  apply q3 q18n qxt
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1c5 : Nat := 0x8a28a2
abbrev q1ak : Nat := q1ew &&& q1c5
abbrev qcg : List Nat := q75 q1c5 q1f4 [0, 1, 2, 7, 11, 3]
def q14u : (Nat × List Nat × Nat × Nat) := (q1c5, qcg, 5, q1ak)
def q19x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da65859551240f1c14ce34c2c55ca449206103080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwb : q1ex q1c5 qcg q1ak 5 := by
  apply q3 q19x qxb
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q11i : Nat := 0xd80036
abbrev q1ba : Nat := q1ew &&& q11i
abbrev qb0 : List Nat := q75 q11i q1f4 [0, 7, 8, 10, 11, 3]
def q1d6 : (Nat × List Nat × Nat × Nat) := (q11i, qb0, 5, q1ba)
def q116 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585524503ce08114d10c5135cb58a2481c60c0 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu7 : q1ex q11i qb0 q1ba 5 := by
  apply q3 q116 qxb
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q14n : Nat := 0xd80d80
abbrev q14s : Nat := q1ew &&& q14n
abbrev qcv : List Nat := q75 q14n q1f4 [1, 7, 8, 10, 11, 3]
def q13p : (Nat × List Nat × Nat × Nat) := (q14n, qcv, 5, q14s)
def q1al : List (Nat × List Nat × Nat × Nat) := [q169, q17e, q1cz]
def qz8 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 8, 22, 23, 7, 7, 7, 7, 7, 7, 7, 7, 10, 11, 19, 20, 10, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def qou : (Nat × Nat) := (0x0, 0)
def qep := q8l qcv []
def qyh : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q11o : (Nat → Nat × Nat) := fun _ => (0,0)
def q11e := qfb q14n 0 (qhi qcv 0x0 0x0 0) 4 q11o
def qo4 := quc q14n qcv 4 q11o
def qi9 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qzb := qyx qi9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt2 : qj2 q14n q14s 36 qzb := q7c (by decide +kernel)
def qyi := qer q14n q14s qz8 (q9o q14s q1al) 0 qo4 qzb qyh qou q11e
def qo9 (token : Nat) : Bool :=
  let s := qpf qcv 4 token
  !qa5 qep s.2.1 || qtw q14n q14s qz8 (q9o q14s q1al) s ||
  q1ek 0 qo4 qzb qyh 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qd3 : qma 0 64 qo9 = true := by decide +kernel
theorem quj : qc3 q14n q14s qz8 (q9o q14s q1al) qep (q1ek 0 qo4 qzb qyh 0) qcv 4 = true := qd3
theorem qlu : qma 0 0 qyi = true := rfl
theorem q10v : q1ey q1al := qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qv6) qv2) qze
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt0 : q1ex q14n qcv q14s 5 := by
  apply qwp _ _ _ _ qt2 _ _ _ q10v _ quj qlu
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qcv; decide +kernel
  · decide +kernel
  · simp only [q1al, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q11x : Nat := 0x19659
abbrev q1ao : Nat := q1ew &&& q11x
abbrev qay : List Nat := q75 q11x q1f4 [0, 1, 6, 9, 10, 2]
def qfk := q8l qay []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs2 : q1ex q11x qay q1ao 4 := by
  apply qdb (witnesses := qfk) (cut := q1dx)
  · unfold qjn; decide +kernel
  · exact q2 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qjn; decide +kernel
  · exact q5o (old := qey) (by decide +kernel)
  · exact q1cy
  · decide +kernel
def q17p : Nat := 0x1a69a
abbrev q186 : Nat := q1ew &&& q17p
abbrev qbt : List Nat := q75 q17p q1f4 [0, 1, 7, 9, 10, 2]
def q12o : List (Nat × List Nat × Nat × Nat) := [q1dh, q1eu, q1ef]
def qv1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 9, 4, 13, 16, 1, 1, 1, 1, 1, 1, 3, 10, 15, 3, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def ql9 : (Nat × Nat) := (0x78401410078341e09050241407, 6)
def qgd := q8l qbt []
def qt3 : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x61 0x59311a 4 2 5 2 1 2
def q15z : (Nat → Nat × Nat) := fun i => qkv 2 7 0x1962e8 i
def q11y := qfb q17p 6 (qhi qbt 0xe301891c0 0xb13b004c0 6) 4 q15z
def qla := quc q17p qbt 4 q15z
def qhj : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qrj := qyx qhj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsl : qj2 q17p q186 36 qrj := q7c (by decide +kernel)
def qrm := qer q17p q186 qv1 (q9o q186 q12o) 3 qla qrj qt3 ql9 q11y
def qo2 (token : Nat) : Bool :=
  let s := qpf qbt 4 token
  !qa5 qgd s.2.1 || qtw q17p q186 qv1 (q9o q186 q12o) s ||
  q1ek 3 qla qrj qt3 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbm : qma 0 64 qo2 = true := by decide +kernel
theorem qxx : qc3 q17p q186 qv1 (q9o q186 q12o) qgd (q1ek 3 qla qrj qt3 0) qbt 4 = true := qbm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qoi : qma 0 3 qrm = true := by decide +kernel
theorem qmz : qma 0 3 qrm = true := qoi
theorem qss : q1ey q12o := qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) q1cj) q1cy) q14c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quh : q1ex q17p qbt q186 5 := by
  apply qwp _ _ _ _ qsl _ _ _ qss _ qxx qmz
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qbt; decide +kernel
  · decide +kernel
  · simp only [q12o, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q177 : Nat := 0x38e38
abbrev q1a0 : Nat := q1ew &&& q177
abbrev qef : List Nat := q75 q177 q1f4 [0, 1, 9, 10, 11, 2]
def q158 : List (Nat × List Nat × Nat × Nat) := [q1eu, q18e, q1et, q1e4]
def qy5 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[9, 4, 16, 17, 9, 9, 9, 9, 9, 9, 9, 9, 3, 10, 5, 11, 15, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def qmt : (Nat × Nat) := (0x78441611028441e10050401e09058241409018241e04058101404028100604, 14)
def qfu := q8l qef []
def qxr : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0xbc400b8400b4400b06930000098c00765c1001b164800001720000054941000004c4003d00f 0x740a1b01c5c041701c664d18328580713620b8c50e008064b3462a518a52628858831329b4c51101d34020e01c38c70f62a340a8b0282807273291c078301c0c074532910078201c0404b503ef00f5c03bb00e9a039a40de0036a00d5502f400b8c02d2407c801b1805c000f 10 4 12 5 1 4
def q1cc : (Nat → Nat × Nat) := fun i => qkv 5 17 0xa3a076001cd81c824d2c651601cb80e580bc0c5316209b1444076205c062a698e380a9a05a0028500e2807c0036001e380b80ca4203c101d180e04048201e0 i
def q14x := qfb q177 14 (qhi qef 0xf803800187c1e0078001f 0x944188a09125314b30823 14) 5 q1cc
def qmk := quc q177 qef 5 q1cc
def qgx (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d65544d211028e34c0cf2481c61512c2040 6 i.val)
def q5a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d65544d211028e34c0cf2481c61512c2040 6 i.val)
def qi7 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xffffd73e7, 0), (0x400, 5), (0x8, 8), (0x10, 13)], [(0x8000, 5), (0x800, 8), (0x20000, 13)])], qgx, q5a)]
def qup := qyx qi7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwx : qj2 q177 q1a0 36 qup := q7c (by decide +kernel)
def qri := qer q177 q1a0 qy5 (q9o q1a0 q158) 30 qmk qup qxr qmt q14x
def qpa (token : Nat) : Bool :=
  let s := qpf qef 5 token
  !qa5 qfu s.2.1 || qtw q177 q1a0 qy5 (q9o q1a0 q158) s ||
  q1ek 30 qmk qup qxr 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qe3 : qma 0 64 qpa = true := by decide +kernel
theorem quy : qc3 q177 q1a0 qy5 (q9o q1a0 q158) qfu (q1ek 30 qmk qup qxr 0) qef 5 = true := qe3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qom : qma 0 16 qri = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql1 : qma 16 14 qri = true := by decide +kernel
theorem qhy : qma 0 30 qri = true := (@q5n 0 16 14 qri qom ql1)
theorem qne : qma 0 30 qri = true := qhy
theorem qvd : q1ey q158 := qic (qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) q19q) q176) qsd) q1cy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10h : q1ex q177 qef q1a0 6 := by
  apply qwp _ _ _ _ qwx _ _ _ qvd _ quy qne
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qef; decide +kernel
  · decide +kernel
  · simp only [q158, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def q16r : Nat := 0x4c04d3
abbrev q11p : Nat := q1ew &&& q16r
abbrev qd1 : List Nat := q75 q16r q1f4 [0, 1, 6, 7, 10, 3]
def q13s : (Nat × List Nat × Nat × Nat) := (q16r, qd1, 5, q11p)
def q160 : List (Nat × List Nat × Nat × Nat) := [q19m]
def qsw : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 4, 22, 1, 1, 1, 1, 1, 1, 1, 1, 0, 6, 10, 18, 19, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def qn6 : (Nat × Nat) := (0x985824160505800160981c0c07050102601, 8)
def qf8 := q8l qd1 []
def qrz : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x3 0x7ab91b 4 2 6 1 1 2
def q1c1 : (Nat → Nat × Nat) := fun i => qkv 2 8 0xe86c i
def q14q := qfb q16r 8 (qhi qd1 0xf0f20d000c03 0xc92289542610 8) 4 q1c1
def qo8 := quc q16r qd1 4 q1c1
def qh5 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585c75542864503ce34c2d32485921410c2100 6 i.val)
def q7s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585c75542864503ce34c2d32485921410c2100 6 i.val)
def qhl : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffb3fb2d, 0), (0x2, 3), (0x400, 9), (0x40, 12), (0x80, 15)], [(0x10, 3), (0x80000, 9), (0x40000, 12), (0x400000, 15)])], qh5, q7s)]
def qs1 := qyx qhl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxd : qj2 q16r q11p 36 qs1 := q7c (by decide +kernel)
def qs9 := qer q16r q11p qsw (q9o q11p q160) 2 qo8 qs1 qrz qn6 q14q
def qnw (token : Nat) : Bool :=
  let s := qpf qd1 4 token
  !qa5 qf8 s.2.1 || qtw q16r q11p qsw (q9o q11p q160) s ||
  q1ek 2 qo8 qs1 qrz 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qd0 : qma 0 64 qnw = true := by decide +kernel
theorem q10e : qc3 q16r q11p qsw (q9o q11p q160) qf8 (q1ek 2 qo8 qs1 qrz 0) qd1 4 = true := qd0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qlx : qma 0 2 qs9 = true := by decide +kernel
theorem qno : qma 0 2 qs9 = true := qlx
theorem qvw : q1ey q160 := qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qut
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q105 : q1ex q16r qd1 q11p 5 := by
  apply qwp _ _ _ _ qxd _ _ _ qvw _ q10e qno
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qd1; decide +kernel
  · decide +kernel
  · simp only [q160, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def q1bg : Nat := 0x4d34c0
abbrev q15m : Nat := q1ew &&& q1bg
abbrev qdp : List Nat := q75 q1bg q1f4 [1, 2, 6, 7, 10, 3]
def q14h : (Nat × List Nat × Nat × Nat) := (q1bg, qdp, 5, q15m)
def q12g (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d65544d244f38b24814a1031c609004034c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxe : q1ex q1bg qdp q15m 5 := by
  apply q3 q12g q105
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q16j : Nat := 0x580596
abbrev q1au : Nat := q1ew &&& q16j
abbrev qbw : List Nat := q75 q16j q1f4 [0, 1, 7, 8, 10, 3]
def q1d4 : (Nat × List Nat × Nat × Nat) := (q16j, qbw, 5, q1au)
def q1c7 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d549140f38850d08c2ca5891061474c3040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzv : q1ex q16j qbw q1au 5 := by
  apply q3 q1c7 quh
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q119 : Nat := 0x596580
abbrev q1d9 : Nat := q1ew &&& q119
abbrev qec : List Nat := q75 q119 q1f4 [1, 2, 7, 8, 10, 3]
def q19w : (Nat × List Nat × Nat × Nat) := (q119, qec, 5, q1d9)
def q19o (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d54913cc2c850938614a5844030874c1340 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxa : q1ex q119 qec q1d9 5 := by
  apply q3 q19o quh
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q18a : Nat := 0x640659
abbrev q18v : Nat := q1ew &&& q18a
abbrev qdq : List Nat := q75 q18a q1f4 [0, 1, 6, 9, 10, 3]
def q1a6 : (Nat × List Nat × Nat × Nat) := (q18a, qdq, 4, q18v)
def q19r (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d44d140f39654d3122ca2481c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwo : q1ex q18a qdq q18v 4 := by
  apply q3 q19r qs2
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q18z : Nat := 0x68069a
abbrev q16b : Nat := q1ew &&& q18z
abbrev qag : List Nat := q75 q18z q1f4 [0, 1, 7, 9, 10, 3]
def q1cb : (Nat × List Nat × Nat × Nat) := (q18z, qag, 6, q16b)
def q1cg : List (Nat × List Nat × Nat × Nat) := [q1dh, q19m, q182, q1bb, q1dv, q1ei]
def qwd : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 9, 4, 22, 1, 1, 1, 1, 1, 1, 1, 3, 10, 19, 21, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def qqc : (Nat × Nat) := (0x2a16098581416018582a090502406090981c1407050100604098040601, 13)
def qev := q8l qag []
def qti : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x2210021178c007440068c00644000018100000589510000050513000f20000f 0x2c0716020c6345d8e2a0a13c418e29499422044f0386010281a120a0505028111d8e8c0a84051131d0815680fae07aa03b401d5a0e6806f1836801a9c0bcd05c582d200f8606c102e000f 10 4 11 5 1 4
def q14g : (Nat → Nat × Nat) := fun i => qkv 5 16 0xc6956395021605150760c413651102310740038f05e005c0020c05a00689050903e063a40544022505040360054202e001e0 i
def q1d8 := qfb q18z 13 (qhi qag 0x3c01e0c0e000cc3e000f 0x32444989a2a088930245 13) 5 q14g
def qmu := quc q18z qag 5 q14g
def qhg (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585c95540d24503ce34c2ca5881061474c2040 6 i.val)
def q5k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585c95540d24503ce34c2ca5881061474c2040 6 i.val)
def qiw : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfffb7fd67, 0), (0x10, 3), (0x200, 13), (0x8, 16)], [(0x80, 3), (0x400000, 13), (0x80000, 16)])], qhg, q5k)]
def qz3 := qyx qiw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsc : qj2 q18z q16b 36 qz3 := q7c (by decide +kernel)
def qvu := qer q18z q16b qwd (q9o q16b q1cg) 25 qmu qz3 qti qqc q1d8
def qm5 (token : Nat) : Bool :=
  let s := qpf qag 5 token
  !qa5 qev s.2.1 || qtw q18z q16b qwd (q9o q16b q1cg) s ||
  q1ek 25 qmu qz3 qti 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qck : qma 0 64 qm5 = true := by decide +kernel
theorem qrl : qc3 q18z q16b qwd (q9o q16b q1cg) qev (q1ek 25 qmu qz3 qti 0) qag 5 = true := qck
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqg : qma 0 16 qvu = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qiz : qma 16 9 qvu = true := by decide +kernel
theorem qgu : qma 0 25 qvu = true := (@q5n 0 16 9 qvu qqg qiz)
theorem qnq : qma 0 25 qvu = true := qgu
theorem qyk : q1ey q1cg := qic (qic (qic (qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) q1cs) q18t) qtl) qsn) qut) q14c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs4 : q1ex q18z qag q16b 6 := by
  apply qwp _ _ _ _ qsc _ _ _ qyk _ qrl qnq
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qag; decide +kernel
  · decide +kernel
  · simp only [q1cg, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q152 : Nat := 0x8e3023
abbrev q1d2 : Nat := q1ew &&& q152
abbrev qe5 : List Nat := q75 q152 q1f4 [0, 2, 6, 7, 11, 3]
def q159 : (Nat × List Nat × Nat × Nat) := (q152, qe5, 5, q1d2)
def q113 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585975544d240f38b2892051c60401110c234c 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzd : q1ex q152 qe5 q1d2 5 := by
  apply q3 q113 q105
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q190 : Nat := 0x9809a6
abbrev q1bz : Nat := q1ew &&& q190
abbrev qdt : List Nat := q75 q190 q1f4 [0, 1, 7, 8, 11, 3]
def q138 : (Nat × List Nat × Nat × Nat) := (q190, qdt, 4, q1bz)
def qfi := q8l qdt []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu8 : q1ex q190 qdt q1bz 4 := by
  apply qdb (witnesses := qfi) (cut := q12v)
  · unfold qjn; decide +kernel
  · exact q2 (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold qjn; decide +kernel
  · exact q5o (old := qee) (by decide +kernel)
  · exact qze
  · decide +kernel
def q11h : Nat := 0x9a6026
abbrev q126 : Nat := q1ew &&& q11h
abbrev qap : List Nat := q75 q11h q1f4 [0, 2, 7, 8, 11, 3]
def q15w : (Nat × List Nat × Nat × Nat) := (q11h, qap, 5, q126)
def q1cu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585954903cc2c250a3892055c74461014c3340 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyw : q1ex q11h qap q126 5 := by
  apply q3 q1cu quh
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q18x : Nat := 0x9a6980
abbrev q180 : Nat := q1ew &&& q18x
abbrev qb1 : List Nat := q75 q18x q1f4 [1, 2, 7, 8, 11, 3]
def q192 : (Nat × List Nat × Nat × Nat) := (q18x, qb1, 5, q180)
def q16y (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585954903cc28850938614b5c44430874c1340 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs6 : q1ex q18x qb1 q180 5 := by
  apply q3 q16y quh
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q17b : Nat := 0xc80cb2
abbrev q174 : Nat := q1ew &&& q17b
abbrev qai : List Nat := q75 q17b q1f4 [0, 1, 7, 10, 11, 3]
def q184 : (Nat × List Nat × Nat × Nat) := (q17b, qai, 6, q174)
def q15a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585472d42924503ce34c2535c85860c1142100 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10g : q1ex q17b qai q174 6 := by
  apply q3 q15a qs4
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1dd : Nat := 0xcb2c80
abbrev q167 : Nat := q1ew &&& q1dd
abbrev qe8 : List Nat := q75 q1dd q1f4 [1, 2, 7, 10, 11, 3]
def q13l : (Nat × List Nat × Nat × Nat) := (q1dd, qe8, 5, q167)
def q16t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da65855448f38c2572c84461531c4343096281400 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrb : q1ex q1dd qe8 q167 5 := by
  apply q3 q16t quh
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q11s : Nat := 0xd00d34
abbrev q179 : Nat := q1ew &&& q11s
abbrev qe9 : List Nat := q75 q11s q1f4 [0, 1, 8, 10, 11, 3]
def q1b5 : (Nat × List Nat × Nat × Nat) := (q11s, qe9, 6, q179)
def q110 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585482d32924503ce34c2545c75860c2141100 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzr : q1ex q11s qe9 q179 6 := by
  apply q3 q110 qs4
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1c3 : Nat := 0xe00e38
abbrev q153 : Nat := q1ew &&& q1c3
abbrev qdx : List Nat := q75 q1c3 q1f4 [0, 1, 9, 10, 11, 3]
def q12i : (Nat × List Nat × Nat × Nat) := (q1c3, qdx, 6, q153)
def q1ah (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da65851349140f5d654e34c2ca2481c61440c2040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxi : q1ex q1c3 qdx q153 6 := by
  apply q3 q1ah q10h
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q17d : Nat := 0x134c0013
abbrev q1bu : Nat := q1ew &&& q17d
abbrev qd6 : List Nat := q75 q17d q1f4 [0, 3, 6, 7, 10, 4]
def q15d : (Nat × List Nat × Nat × Nat) := (q17d, qd6, 5, q1bu)
def q17n (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75b69755445940f71838d30b2892131c65921410c2100 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxh : q1ex q17d qd6 q1bu 5 := by
  apply q3 q17n q105
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q14b : Nat := 0x238c0023
abbrev q13v : Nat := q1ew &&& q14b
abbrev qdz : List Nat := q75 q14b q1f4 [0, 3, 6, 7, 11, 4]
def q187 : (Nat × List Nat × Nat × Nat) := (q14b, qdz, 5, q13v)
def q14t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de71b69655445740f4d238d30b2892051c604011d0c2658 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxo : q1ex q14b qdz q13v 5 := by
  apply q3 q14t q105
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q18h : Nat := 0x31c40031
abbrev q14d : Nat := q1ew &&& q18h
abbrev qbn : List Nat := q75 q18h q1f4 [0, 3, 6, 10, 11, 4]
def q12u : (Nat × List Nat × Nat × Nat) := (q18h, qbn, 5, q14d)
def q1cn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de6da65551345d40f71838d30b2892051c61000d7081592 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsk : q1ex q18h qbn q14d 5 := by
  apply q3 q1cn q105
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q133 : Nat := 0x32c80032
abbrev q19s : Nat := q1ew &&& q133
abbrev qcf : List Nat := q75 q133 q1f4 [0, 3, 7, 10, 11, 4]
def q1de : (Nat × List Nat × Nat × Nat) := (q133, qcf, 6, q19s)
def q19a : List (Nat × List Nat × Nat × Nat) := [q1cd, q196, q1aa, q19v, q18d, q1do]
def qrf : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 4, 22, 23, 25, 29, 1, 1, 1, 1, 1, 1, 19, 5, 28, 19, 19, 19, 19, 19, 19, 19, 19, 19], rfl⟩
def qnn : (Nat × Nat) := (0x381d0287438190986426170285c3816098583804028100a01, 11)
def qfm := q8l qcf []
def qsi : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x506440088bc8000f 0x18282b9a0507018384b28040e4c0f8607a903b801d090e5606ee036301ab40bd885c202d080f9006c082e000f 9 4 10 3 4 4
def q15y : (Nat → Nat × Nat) := fun i => qkv 3 9 0x519caf871b897078 i
def q19k := qfb q133 11 (qhi qcf 0x3c066003c6043c007 0x28a223a2832064223 11) 5 q15y
def qm0 := quc q133 qcf 5 q15y
def qgw (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de5d36da5987595547124503ce34c2ca2481c61410c2100 6 i.val)
def q7t (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de5d36da5987595547124503ce34c2ca2481c61410c2100 6 i.val)
def qhn (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de65c6da7580445541524503ce34c2ca2481c64d60c25c0 6 i.val)
def q7r (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de65c6da7580445541524503ce34c2ca2481c64d60c25c0 6 i.val)
def qh4 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de5936da5d81015541524503ce34c2ca2481c67190c2740 6 i.val)
def q6d (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de0456da11865d5547124503ce34c2ca2481c64d70c2580 6 i.val)
def qhc (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de6536da0587575541524503ce34c2ca2481c67160c2100 6 i.val)
def q77 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de5c56da7585845547124503ce34c2ca2481c64c10c2640 6 i.val)
def qid (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de59c6da1185dd5541524503ce34c2ca2481c64d90c2040 6 i.val)
def q5v (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de59c6da1185dd5541524503ce34c2ca2481c64d90c2040 6 i.val)
def qhf (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de7456da5d86415544d24503ce34c2ca2481c67040c2580 6 i.val)
def q8u (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de7456da5d86415544d24503ce34c2ca2481c67040c2580 6 i.val)
def qih (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de11c6da5980595544d24503ce34c2ca2481c615d0c25c0 6 i.val)
def q7a (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de11c6da5980595544d24503ce34c2ca2481c615d0c25c0 6 i.val)
def qgv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de0536da6581165547124503ce34c2ca2481c61570c2740 6 i.val)
def q82 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de0536da6581165547124503ce34c2ca2481c61570c2740 6 i.val)
def qi8 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de0456da11865d5547124503ce34c2ca2481c64d70c2580 6 i.val)
def q8p (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de5936da5d81015541524503ce34c2ca2481c67190c2740 6 i.val)
def qgz : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfcd37ffed, 0), (0x400002, 3), (0x800000, 6), (0x80000, 9)], [(0x2000010, 3), (0x20000000, 6), (0x10000000, 9)])], qgw, q7t), ([([(0xfdd37ffcd, 0), (0x2000000, 4), (0x20, 14), (0x10, 18), (0x2, 22)], [(0x20000000, 4), (0x80000, 14), (0x400000, 18), (0x800000, 22)])], qhn, q7r), ([([(0xfcd37ffcd, 0), (0x800000, 2), (0x400000, 7), (0x80000, 9), (0x20, 14), (0x10, 19), (0x2, 21)], [(0x2000000, 21), (0x10000000, 23), (0x20000000, 28)])], qh4, q6d), ([([(0xfcd37ffcd, 0), (0x2000000, 4), (0x80000, 9), (0x20, 14), (0x2, 24)], [(0x800000, 1), (0x10, 3), (0x20000000, 6), (0x400000, 18), (0x10000000, 23)])], qhc, q77), ([([(0xfddb7ffcf, 0), (0x400000, 7), (0x20, 14), (0x10, 21)], [(0x20000000, 7), (0x80000, 14), (0x2000000, 21)])], qid, q5v), ([([(0xfed3fffdd, 0), (0x800000, 2), (0x2, 21), (0x20, 23)], [(0x2000000, 2), (0x400000, 21), (0x10000000, 23)])], qhf, q8u), ([([(0xfdd3fffed, 0), (0x400000, 3), (0x2, 22), (0x10, 25)], [(0x2000000, 3), (0x800000, 22), (0x20000000, 25)])], qih, q7a), ([([(0xfcf77ffed, 0), (0x80000, 9), (0x10, 19), (0x2, 28)], [(0x10000000, 9), (0x800000, 19), (0x20000000, 28)])], qgv, q82), ([([(0xfcd37ffcd, 0), (0x10, 21), (0x20, 23), (0x2, 28)], [(0x2000000, 2), (0x20000000, 7), (0x10000000, 9), (0x80000, 14), (0x800000, 19), (0x400000, 21)])], qi8, q8p)]
def qrs := qyx qgz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qza : qj2 q133 q19s 36 qrs := q7c (by decide +kernel)
def quz := qer q133 q19s qrf (q9o q19s q19a) 7 qm0 qrs qsi qnn q19k
def qoh (token : Nat) : Bool :=
  let s := qpf qcf 5 token
  !qa5 qfm s.2.1 || qtw q133 q19s qrf (q9o q19s q19a) s ||
  q1ek 7 qm0 qrs qsi 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qax : qma 0 64 qoh = true := by decide +kernel
theorem qzy : qc3 q133 q19s qrf (q9o q19s q19a) qfm (q1ek 7 qm0 qrs qsi 0) qcf 5 = true := qax
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq6 : qma 0 7 quz = true := by decide +kernel
theorem qnp : qma 0 7 quz = true := qq6
theorem q10p : q1ey q19a := qic (qic (qic (qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) q125) qum) qzq) qyd) qwr) qsa
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrv : q1ex q133 qcf q19s 6 := by
  apply qwp _ _ _ _ qza _ _ _ q10p _ qzy qnp
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qcf; decide +kernel
  · decide +kernel
  · simp only [q19a, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q14o : Nat := 0x32c80c80
abbrev q17l : Nat := q1ew &&& q14o
abbrev qd8 : List Nat := q75 q14o q1f4 [1, 3, 7, 10, 11, 4]
def q157 : (Nat × List Nat × Nat × Nat) := (q14o, qd8, 6, q17l)
def q19i (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de6da61551245629070f38d3092061531c46430972c1740 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qro : q1ex q14o qd8 q17l 6 := by
  apply q3 q19i qs4
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1cl : Nat := 0x680680680
abbrev q12s : Nat := q1ew &&& q1cl
abbrev qc9 : List Nat := q75 q1cl q1f4 [1, 3, 7, 9, 10, 5]
def q17y : (Nat × List Nat × Nat × Nat) := (q1cl, qc9, 6, q12s)
def q15l (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e079d71b6996175124503ce34c7c74cb20688a585103849542040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwn : q1ex q1cl qc9 q12s 6 := by
  apply q3 q15l q10h
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q12k : Nat := 0xa80a80a80
abbrev q124 : Nat := q1ew &&& q12k
abbrev qch : List Nat := q75 q12k q1f4 [1, 3, 7, 9, 11, 5]
def q114 : (Nat × List Nat × Nat × Nat) := (q12k, qch, 6, q124)
def q183 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8a079d71b6996165124503ce34c7c74ca2068cb5c5103849542040 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrx : q1ex q12k qch q124 6 := by
  apply q3 q183 q10h
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q13b : Nat := 0x6c06db
abbrev q17c : Nat := q1ew &&& q13b
abbrev qan : List Nat := q75 q13b q1f4 [0, 1, 6, 7, 9, 10, 3]
def q178 : List (Nat × List Nat × Nat × Nat) := [q1cb, q13s, q19m, q182, q1a6]
def q10m : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 9, 4, 22, 1, 1, 1, 1, 1, 1, 1, 0, 6, 3, 10, 18, 19, 21, 0, 0, 0, 0, 0], rfl⟩
def qn9 : (Nat × Nat) := (0xa8582616090581416018582a09050240c090182426070501c0c070501000040a8042601018040001, 18)
def qf4 := q8l qan []
def quf : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x9a33040000092600240c440010c610800000001db800742e4400381000dc4000006a4a3400262000944000000009051880000062cb88002c2544a0800000000000000000007a80000000025804 0x1a1943332868c68cccd1880e310286d280d5901919a3002854c689cca15c962a6205265490c51100ea00122c0109cca0f8082433444c68818d0f80e03c385d26ab64b1631b286344c66c94c75198a120360206a840a4f0091500834650580a0d194163280a0680b0e0e4961b6363266c60c74b98a150361806a50074980912008120501c07030140501c1325821880398a060290a010430e07b148e6201a66a30c50581b0a029080500c0481008810085e0f6741e8883c8003b 11 4 12 6 1 4
def q19n : (Nat → Nat × Nat) := fun i => qkv 6 18 0x25030640c18d33334cccd30028c40a3007b024d5e92c798d9e92ca5882932aa58d1e3289ccd9e31d78cd24314798d22029798d1f01c7c049e07a024b1263648ca1a33648c75231448ca16036480752012480212079030e0162905880133504c501036040a4192c158805314140a45008140a01012040441008040ec0 i
def q12p := qfb q13b 18 (qhi qan 0x3e000f80c01e000073c000007f00003f 0x3910c12282320a404108451133802213 18) 6 q19n
def qow := quc q13b qan 6 q19n
def qgy : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qyv := qyx qgy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy0 : qj2 q13b q17c 36 qyv := q7c (by decide +kernel)
def qzx := qer q13b q17c q10m (q9o q17c q178) 55 qow qyv quf qn9 q12p
def qlh (token : Nat) : Bool :=
  let s := qpf qan 6 token
  !qa5 qf4 s.2.1 || qtw q13b q17c q10m (q9o q17c q178) s ||
  q1ek 55 qow qyv quf 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qce : qma 0 64 qlh = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9r : qma 64 64 qlh = true := by decide +kernel
theorem q6t : qma 0 128 qlh = true := (@q5n 0 64 64 qlh qce q9r)
theorem qqq : qc3 q13b q17c q10m (q9o q17c q178) qf4 (q1ek 55 qow qyv quf 0) qan 6 = true := q6t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpp : qma 0 16 qzx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qks : qma 16 16 qzx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qjy : qma 32 16 qzx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qja : qma 48 7 qzx = true := by decide +kernel
theorem qi4 : qma 0 55 qzx = true := (@q5n 0 32 23 qzx (@q5n 0 16 16 qzx qpp qks) (@q5n 32 16 7 qzx qjy qja))
theorem qpz : qma 0 55 qzx = true := qi4
theorem qwz : q1ey q178 := qic (qic (qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qwo) qsn) qut) q105) qs4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqu : q1ex q13b qan q17c 7 := by
  apply qwp _ _ _ _ qy0 _ _ _ qwz _ qqq qpz
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qan; decide +kernel
  · decide +kernel
  · simp only [q178, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1cp : Nat := 0xcb2cb2
abbrev q1b8 : Nat := q1ew &&& q1cp
abbrev qdd : List Nat := q75 q1cp q1f4 [0, 1, 2, 7, 10, 11, 3]
def q16w : (Nat × List Nat × Nat × Nat) := (q1cp, qdd, 7, q1b8)
def q15k : List (Nat × List Nat × Nat × Nat) := [q184, q14u, q13l, q132, q171, q188, q18g, q17e, q11j]
def qwq : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 13, 4, 16, 17, 22, 23, 1, 1, 1, 1, 10, 5, 11, 19, 10, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def qn2 : (Nat × Nat) := (0x985c16170505c0a17098580a16058440a1105040260d0503426070581c1407098101404028102601050040a01, 20)
def qgq := q8l qdd []
def qv8 : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x2c9581ae200000552001504005319ad304004b192520638c6180cfc5e93b2742e09b8b52000cc8003215e600000000000ad0002a10000014880050285c000003e45680000000048c001112023886880018228823004 0xe4c71a00e3831c6c050e64d1c31a3633069268f3101dca03a63c6e638d40a1980e3002861258c70e1780e1d028380386c0a15c962631e4862884078c80e1001230038a58d0b8141601c1e02080041349a1f01026020918a090082262440020818a10c9a173303e0206d880d18c950122601060ca0ab141331c3b258718a8cb14173252c03a500489004109341e050b70e1649b2a93450c629cca5298f233143c03c4407070090a92c0c63c10078431a030100d268080401808036280926808040661c0b936132681d8c4298f0101e640f6b81cc68358005b 11 4 12 6 1 4
def q1a2 : (Nat → Nat × Nat) := fun i => qkv 6 18 0x31033940cd8f33934e18d3831ccccc36028ce4d3401ccc1ec0c38be4b3001cbc1cc0c383a4d8e92cae4d0e634a58c4e3293a4d2631e398a243143989229347d8a200107c078e92c498a9262068c65a62848ca1832548075262854049231c4c021201c3a4d0f0283c048e06b030e01936064b0a934058d08631064d0631e064d026280c040201e0416c0 i
def q15b := qfb q1cp 20 (qhi qdd 0xfc000f30000c838007c703e00001c00003f 0x885245708920a52885240000062ad215009 20) 6 q1a2
def qls := quc q1cp qdd 6 q1a2
def qi6 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qyz := qyx qi6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxv : qj2 q1cp q1b8 36 qyz := q7c (by decide +kernel)
def qt4 := qer q1cp q1b8 qwq (q9o q1b8 q15k) 61 qls qyz qv8 qn2 q15b
def qmi (token : Nat) : Bool :=
  let s := qpf qdd 6 token
  !qa5 qgq s.2.1 || qtw q1cp q1b8 qwq (q9o q1b8 q15k) s ||
  q1ek 61 qls qyz qv8 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qdi : qma 0 64 qmi = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa0 : qma 64 64 qmi = true := by decide +kernel
theorem q88 : qma 0 128 qmi = true := (@q5n 0 64 64 qmi qdi qa0)
theorem qty : qc3 q1cp q1b8 qwq (q9o q1b8 q15k) qgq (q1ek 61 qls qyz qv8 0) qdd 6 = true := q88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qox : qma 0 16 qt4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qjk : qma 16 16 qt4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qjc : qma 32 16 qt4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qke : qma 48 13 qt4 = true := by decide +kernel
theorem qi5 : qma 0 61 qt4 = true := (@q5n 0 32 29 qt4 (@q5n 0 16 16 qt4 qox qjk) (@q5n 32 16 13 qt4 qjc qke))
theorem qp7 : qma 0 61 qt4 = true := qi5
theorem qzh : q1ey q15k := qic (qic (qic (qic (qic (qic (qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qzi) qv2) qvf) qrh) qzn) qy4) qrb) qwb) q10g
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv0 : q1ex q1cp qdd q1b8 7 := by
  apply qwp _ _ _ _ qxv _ _ _ qzh _ qty qp7
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qdd; decide +kernel
  · decide +kernel
  · simp only [q15k, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q17i : Nat := 0xcc0cf3
abbrev q18s : Nat := q1ew &&& q17i
abbrev qd4 : List Nat := q75 q17i q1f4 [0, 1, 6, 7, 10, 11, 3]
def q1af : (Nat × List Nat × Nat × Nat) := (q17i, qd4, 7, q18s)
def q1ae (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585472d42864503ce34c2535c85920c1142100 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyp : q1ex q17i qd4 q18s 7 := by
  apply q3 q1ae qqu
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1ck : Nat := 0xd34d34
abbrev q14l : Nat := q1ew &&& q1ck
abbrev qdw : List Nat := q75 q1ck q1f4 [0, 1, 2, 8, 10, 11, 3]
def q1ax : (Nat × List Nat × Nat × Nat) := (q1ck, qdw, 7, q14l)
def q168 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d65535124503cd38c2ca2472061440c1080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwe : q1ex q1ck qdw q14l 7 := by
  apply q3 q168 qv0
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q13g : Nat := 0xd40d75
abbrev q17q : Nat := q1ew &&& q13g
abbrev qbe : List Nat := q75 q13g q1f4 [0, 1, 6, 8, 10, 11, 3]
def q15h : (Nat × List Nat × Nat × Nat) := (q13g, qbe, 7, q17q)
def q19h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585482d32864503ce34c2545c75920c2141100 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvy : q1ex q13g qbe q17q 7 := by
  apply q3 q19h qqu
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1ap : Nat := 0xd80db6
abbrev q19y : Nat := q1ew &&& q1ap
abbrev qb6 : List Nat := q75 q1ap q1f4 [0, 1, 7, 8, 10, 11, 3]
def q13e : (Nat × List Nat × Nat × Nat) := (q1ap, qb6, 7, q19y)
def q165 : List (Nat × List Nat × Nat × Nat) := [q184, q1b5, q1d6, q13p, q1d4, q170, q169, q138]
def qsp : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 2, 8, 4, 22, 23, 1, 1, 1, 1, 1, 10, 5, 11, 19, 20, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def qmd : (Nat × Nat) := (0x28170585c0a170a0581416058201408050100a040a0080a02, 11)
def qfj := q8l qb6 []
def qw0 : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0xa40000844 0x14e09c4e67c8b8833 6 3 7 3 1 3
def q111 : (Nat → Nat × Nat) := fun i => qkv 3 10 0x39798e438838598 i
def q16d := qfb q1ap 11 (qhi qb6 0x1f03800cc0660001800f 0x1209928589040013c105 11) 6 q111
def qp3 := quc q1ap qb6 6 q111
def qif : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qse := qyx qif
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwt : qj2 q1ap q19y 36 qse := q7c (by decide +kernel)
def qz5 := qer q1ap q19y qsp (q9o q19y q165) 6 qp3 qse qw0 qmd q16d
def qlr (token : Nat) : Bool :=
  let s := qpf qb6 6 token
  !qa5 qfj s.2.1 || qtw q1ap q19y qsp (q9o q19y q165) s ||
  q1ek 6 qp3 qse qw0 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb4 : qma 0 64 qlr = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa8 : qma 64 64 qlr = true := by decide +kernel
theorem q8b : qma 0 128 qlr = true := (@q5n 0 64 64 qlr qb4 qa8)
theorem qwl : qc3 q1ap q19y qsp (q9o q19y q165) qfj (q1ek 6 qp3 qse qw0 0) qb6 6 = true := q8b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq3 : qma 0 6 qz5 = true := by decide +kernel
theorem qmp : qma 0 6 qz5 = true := qq3
theorem q10i : q1ey q165 := qic (qic (qic (qic (qic (qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qu8) qze) q102) qzv) qt0) qu7) qzr) q10g
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvs : q1ex q1ap qb6 q19y 7 := by
  apply qwp _ _ _ _ qwt _ _ _ q10i _ qwl qmp
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qb6; decide +kernel
  · decide +kernel
  · simp only [q165, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q127 : Nat := 0xe80eba
abbrev q1bc : Nat := q1ew &&& q127
abbrev qbg : List Nat := q75 q127 q1f4 [0, 1, 7, 9, 10, 11, 3]
def q13t : (Nat × List Nat × Nat × Nat) := (q127, qbg, 7, q1bc)
def q16n : List (Nat × List Nat × Nat × Nat) := [q184, q12i]
def qsj : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 9, 4, 22, 23, 1, 1, 1, 1, 1, 1, 3, 10, 5, 11, 19, 21, 3, 3, 3, 3, 3, 3], rfl⟩
def qme : (Nat × Nat) := (0x0, 0)
def qem := q8l qbg []
def qst : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q13c : (Nat → Nat × Nat) := fun _ => (0,0)
def q18r := qfb q127 0 (qhi qbg 0x0 0x0 0) 6 q13c
def qo0 := quc q127 qbg 6 q13c
def qiq : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qz7 := qyx qiq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrg : qj2 q127 q1bc 36 qz7 := q7c (by decide +kernel)
def qtu := qer q127 q1bc qsj (q9o q1bc q16n) 0 qo0 qz7 qst qme q18r
def qph (token : Nat) : Bool :=
  let s := qpf qbg 6 token
  !qa5 qem s.2.1 || qtw q127 q1bc qsj (q9o q1bc q16n) s ||
  q1ek 0 qo0 qz7 qst 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qc2 : qma 0 64 qph = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa6 : qma 64 64 qph = true := by decide +kernel
theorem q68 : qma 0 128 qph = true := (@q5n 0 64 64 qph qc2 qa6)
theorem qtm : qc3 q127 q1bc qsj (q9o q1bc q16n) qem (q1ek 0 qo0 qz7 qst 0) qbg 6 = true := q68
theorem qpd : qma 0 0 qtu = true := rfl
theorem qwh : q1ey q16n := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qxi) q10g
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx9 : q1ex q127 qbg q1bc 7 := by
  apply qwp _ _ _ _ qrg _ _ _ qwh _ qtm qpd
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qbg; decide +kernel
  · decide +kernel
  · simp only [q16n, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1a5 : Nat := 0xebae80
abbrev q1ar : Nat := q1ew &&& q1a5
abbrev qc8 : List Nat := q75 q1a5 q1f4 [1, 2, 7, 9, 10, 11, 3]
def q17o : (Nat × List Nat × Nat × Nat) := (q1a5, qc8, 7, q1ar)
def q134 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da65824750b29238c2061445530d75823cd051400 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtv : q1ex q1a5 qc8 q1ar 7 := by
  apply q3 q134 qvs
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1ab : Nat := 0xf00f3c
abbrev q189 : Nat := q1ew &&& q1ab
abbrev qc1 : List Nat := q75 q1ab q1f4 [0, 1, 8, 9, 10, 11, 3]
def q11v : (Nat × List Nat × Nat × Nat) := (q1ab, qc1, 7, q189)
def q14f (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d65535124503ce34c2ca2472061440c1080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvn : q1ex q1ab qc1 q189 7 := by
  apply q3 q14f qx9
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q13i : Nat := 0x32c80cb2
abbrev q15g : Nat := q1ew &&& q13i
abbrev qcw : List Nat := q75 q13i q1f4 [0, 1, 3, 7, 10, 11, 4]
def q16l : (Nat × List Nat × Nat × Nat) := (q13i, qcw, 7, q15g)
def q1a7 : List (Nat × List Nat × Nat × Nat) := [q1de, q157]
def q10j : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 4, 22, 23, 25, 29, 1, 1, 1, 1, 1, 19, 10, 5, 11, 28, 19, 19, 19, 19, 19, 19, 19], rfl⟩
def qpn : (Nat × Nat) := (0x0, 0)
def qek := q8l qcw []
def qxq : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q1d0 : (Nat → Nat × Nat) := fun _ => (0,0)
def q161 := qfb q13i 0 (qhi qcw 0x0 0x0 0) 6 q1d0
def qo5 := quc q13i qcw 6 q1d0
def qha : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qyq := qyx qha
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qua : qj2 q13i q15g 36 qyq := q7c (by decide +kernel)
def qy7 := qer q13i q15g q10j (q9o q15g q1a7) 0 qo5 qyq qxq qpn q161
def qlz (token : Nat) : Bool :=
  let s := qpf qcw 6 token
  !qa5 qek s.2.1 || qtw q13i q15g q10j (q9o q15g q1a7) s ||
  q1ek 0 qo5 qyq qxq 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qd2 : qma 0 64 qlz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9j : qma 64 64 qlz = true := by decide +kernel
theorem q5u : qma 0 128 qlz = true := (@q5n 0 64 64 qlz qd2 q9j)
theorem qzl : qc3 q13i q15g q10j (q9o q15g q1a7) qek (q1ek 0 qo5 qyq qxq 0) qcw 6 = true := q5u
theorem qqk : qma 0 0 qy7 = true := rfl
theorem qya : q1ey q1a7 := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qro) qrv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qre : q1ex q13i qcw q15g 7 := by
  apply qwp _ _ _ _ qua _ _ _ qya _ qzl qqk
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qcw; decide +kernel
  · decide +kernel
  · simp only [q1a7, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q12t : Nat := 0x33cc0033
abbrev q1b1 : Nat := q1ew &&& q12t
abbrev qdv : List Nat := q75 q12t q1f4 [0, 3, 6, 7, 10, 11, 4]
def q112 : (Nat × List Nat × Nat × Nat) := (q12t, qdv, 7, q1b1)
def q1bj : List (Nat × List Nat × Nat × Nat) := [q1de, q15d, q187, q12u]
def qz1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 4, 22, 23, 25, 29, 1, 1, 1, 1, 1, 1, 0, 18, 19, 5, 24, 28, 0, 0, 0, 0, 0, 0], rfl⟩
def qpb : (Nat × Nat) := (0xe074301d0287438190c06426190985c24170285c38160985824160e0100a04000102601028040001, 18)
def qf7 := q8l qdv []
def qui : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x796a5300002604 0x18ca0d63414041c94050c70403448c751314080d690126404410080c1ee007a201e4003b 8 3 12 3 3 3
def q1ai : (Nat → Nat × Nat) := fun i => qkv 3 13 0x651810a1a41ec06a40821d8 i
def q11u := qfb q12t 18 (qhi qdv 0x3f000e380001f81c01c000003f00003f 0x361202084a412006211244907310821b 18) 6 q1ai
def qoo := quc q12t qdv 6 q1ai
def qho (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de5d36da5927595547184503ce34c2ca2481c61410c2100 6 i.val)
def q6k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de5d36da5927595547184503ce34c2ca2481c61410c2100 6 i.val)
def qie (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de65c6da7580445541404503ce34c2ca2481c64d60c25d2 6 i.val)
def q70 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de65c6da7580445541404503ce34c2ca2481c64d60c25d2 6 i.val)
def qii (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de5936da5d21015541404503ce34c2ca2481c67190c2758 6 i.val)
def q5h (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de0456da10065d5547184503ce34c2ca2481c64d70c2592 6 i.val)
def qin (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de0456da10065d5547184503ce34c2ca2481c64d70c2592 6 i.val)
def q5s (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de5936da5d21015541404503ce34c2ca2481c67190c2758 6 i.val)
def qiu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de1056da0405975544d24503ce34c2ca2481c671d0c2658 6 i.val)
def q7j (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de1056da0405975544d24503ce34c2ca2481c671d0c2658 6 i.val)
def qia : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := [([([(0xfcc33ffed, 0), (0x400002, 3), (0x840000, 6), (0x80000, 9)], [(0x2000010, 3), (0x21000000, 6), (0x10000000, 9)])], qho, q6k), ([([(0xfdd33ffcc, 0), (0x2000000, 4), (0x20, 14), (0x11, 18), (0x2, 22)], [(0x20000000, 4), (0x80000, 14), (0x440000, 18), (0x800000, 22)])], qie, q70), ([([(0xfcc33ffcc, 0), (0x800000, 2), (0x40000, 6), (0x400000, 7), (0x80000, 9), (0x20, 14), (0x1, 18), (0x10, 19), (0x2, 21)], [(0x2000000, 21), (0x10000000, 23), (0x1000000, 24), (0x20000000, 28)])], qii, q5h), ([([(0xfcc33ffcc, 0), (0x10, 21), (0x20, 23), (0x1, 24), (0x2, 28)], [(0x2000000, 2), (0x1000000, 6), (0x20000000, 7), (0x10000000, 9), (0x80000, 14), (0x40000, 18), (0x800000, 19), (0x400000, 21)])], qin, q5s), ([([(0xfcc3fffcc, 0), (0x400000, 1), (0x20, 23), (0x3, 24), (0x10, 25)], [(0x800000, 1), (0x10000000, 23), (0x3000000, 24), (0x20000000, 25)])], qiu, q7j)]
def q109 := qyx qia
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr2 : qj2 q12t q1b1 36 q109 := q7c (by decide +kernel)
def q10k := qer q12t q1b1 qz1 (q9o q1b1 q1bj) 7 qoo q109 qui qpb q11u
def qnb (token : Nat) : Bool :=
  let s := qpf qdv 6 token
  !qa5 qf7 s.2.1 || qtw q12t q1b1 qz1 (q9o q1b1 q1bj) s ||
  q1ek 7 qoo q109 qui 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbk : qma 0 64 qnb = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qaa : qma 64 64 qnb = true := by decide +kernel
theorem q8s : qma 0 128 qnb = true := (@q5n 0 64 64 qnb qbk qaa)
theorem qyn : qc3 q12t q1b1 qz1 (q9o q1b1 q1bj) qf7 (q1ek 7 qoo q109 qui 0) qdv 6 = true := q8s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qll : qma 0 7 q10k = true := by decide +kernel
theorem qov : qma 0 7 q10k = true := qll
theorem que : q1ey q1bj := qic (qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qsk) qxo) qxh) qrv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu0 : q1ex q12t qdv q1b1 7 := by
  apply qwp _ _ _ _ qr2 _ _ _ que _ qyn qov
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qdv; decide +kernel
  · decide +kernel
  · simp only [q1bj, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def q18o : Nat := 0x33cc0cc0
abbrev q1bm : Nat := q1ew &&& q18o
abbrev qbf : List Nat := q75 q18o q1f4 [1, 3, 6, 7, 10, 11, 4]
def q15x : (Nat × List Nat × Nat × Nat) := (q18o, qbf, 7, q1bm)
def q1bv (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de6da5544503c728e2c634c2481440d35825d2059700758 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvj : q1ex q18o qbf q1bm 7 := by
  apply q3 q1bv qqu
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1c0 : Nat := 0x34d00d34
abbrev q1ch : Nat := q1ew &&& q1c0
abbrev qaz : List Nat := q75 q1c0 q1f4 [0, 1, 3, 8, 10, 11, 4]
def q16m : (Nat × List Nat × Nat × Nat) := (q1c0, qaz, 7, q1ch)
def q14v (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6d96985d65535124503ce34c2ca2472061440c1080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qqw : q1ex q1c0 qaz q1ch 7 := by
  apply q3 q14v qre
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q11m : Nat := 0x36d80d80
abbrev q140 : Nat := q1ew &&& q11m
abbrev qds : List Nat := q75 q11m q1f4 [1, 3, 7, 8, 10, 11, 4]
def q13k : (Nat × List Nat × Nat × Nat) := (q11m, qds, 7, q140)
def q12x (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de6d85524505973d44ce34c24614428b0c81c271d05a640 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsf : q1ex q11m qds q140 7 := by
  apply q3 q12x qvs
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q17r : Nat := 0xcc0cc0033
abbrev q164 : Nat := q1ew &&& q17r
abbrev qb5 : List Nat := q75 q17r q1f4 [0, 3, 6, 7, 10, 11, 5]
def q19f : (Nat × List Nat × Nat × Nat) := (q17r, qb5, 7, q164)
def q18y (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x86075c6da6585544503df8ce89e34c2ca2481d35c65920c1142100 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr6 : q1ex q17r qb5 q164 7 := by
  apply q3 q18y qqu
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q13o : Nat := 0xe80e8003a
abbrev q16s : Nat := q1ew &&& q13o
abbrev qdr : List Nat := q75 q13o q1f4 [0, 3, 7, 9, 10, 11, 5]
def q15v : (Nat × List Nat × Nat × Nat) := (q13o, qdr, 7, q16s)
def q17k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x81e75c6da6585124503df8ce8a134c2ca2481d35c6595081140103 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quu : q1ex q13o qdr q16s 7 := by
  apply q3 q17k qqu
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q18i : Nat := 0xe80e80e80
abbrev q14m : Nat := q1ew &&& q18i
abbrev qca : List Nat := q75 q18i q1f4 [1, 3, 7, 9, 10, 11, 5]
def q1b4 : (Nat × List Nat × Nat × Nat) := (q18i, qca, 7, q14m)
def q11a : List (Nat × List Nat × Nat × Nat) := [q17y, q114, q17e, q136, q16e]
def qzj : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 9, 22, 23, 31, 7, 7, 7, 7, 7, 7, 7, 19, 21, 10, 11, 33, 34, 35, 19, 19, 19, 19, 19], rfl⟩
def qn7 : (Nat × Nat) := (0x1187c421f0987c46170585c2a160985842090a82416090981c1407, 12)
def qgh := q8l qca []
def qvk : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x79000071620000520000422404 0x649a258a0a63a301c2b1a08070665020113b1499880863e101e5827a8139009a000f 8 3 12 4 1 3
def q1b3 : (Nat → Nat × Nat) := fun i => qkv 4 16 0x934c04f004e0628904d062916201634531f13282011201e100f0 i
def q16p := qfb q18i 12 (qhi qca 0xe0018006001ce031e001f 0xd1098400145822226a085 12) 6 q1b3
def qnh := quc q18i qca 6 q1b3
def qhb : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qu4 := qyx qhb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quw : qj2 q18i q14m 36 qu4 := q7c (by decide +kernel)
def qww := qer q18i q14m qzj (q9o q14m q11a) 13 qnh qu4 qvk qn7 q16p
def qqh (token : Nat) : Bool :=
  let s := qpf qca 6 token
  !qa5 qgh s.2.1 || qtw q18i q14m qzj (q9o q14m q11a) s ||
  q1ek 13 qnh qu4 qvk 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qdn : qma 0 64 qqh = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qab : qma 64 64 qqh = true := by decide +kernel
theorem q6b : qma 0 128 qqh = true := (@q5n 0 64 64 qqh qdn qab)
theorem qtj : qc3 q18i q14m qzj (q9o q14m q11a) qgh (q1ek 13 qnh qu4 qvk 0) qca 6 = true := q6b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn4 : qma 0 13 qww = true := by decide +kernel
theorem qn1 : qma 0 13 qww = true := qn4
theorem q10d : q1ey q11a := qic (qic (qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qr4) qyj) qv2) qrx) qwn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw8 : q1ex q18i qca q14m 7 := by
  apply qwp _ _ _ _ quw _ _ _ q10d _ qtj qn1
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qca; decide +kernel
  · decide +kernel
  · simp only [q11a, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q13z : Nat := 0xdc0df7
abbrev q1ay : Nat := q1ew &&& q13z
abbrev qal : List Nat := q75 q13z q1f4 [0, 1, 6, 7, 8, 10, 11, 3]
def q14k : List (Nat × List Nat × Nat × Nat) := [q15h, q13e]
def qvb : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 2, 8, 4, 22, 23, 1, 1, 1, 1, 1, 0, 6, 10, 5, 11, 18, 19, 20, 0, 0, 0, 0], rfl⟩
def qmq : (Nat × Nat) := (0x0, 0)
def qfh := q8l qal []
def q10s : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q12f : (Nat → Nat × Nat) := fun _ => (0,0)
def q1cf := qfb q13z 0 (qhi qal 0x0 0x0 0) 7 q12f
def qm8 := quc q13z qal 7 q12f
def qi2 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qvh := qyx qi2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu5 : qj2 q13z q1ay 36 qvh := q7c (by decide +kernel)
def qx3 := qer q13z q1ay qvb (q9o q1ay q14k) 0 qm8 qvh q10s qmq q1cf
def qor (token : Nat) : Bool :=
  let s := qpf qal 7 token
  !qa5 qfh s.2.1 || qtw q13z q1ay qvb (q9o q1ay q14k) s ||
  q1ek 0 qm8 qvh q10s 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbp : qma 0 64 qor = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa7 : qma 64 64 qor = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6f : qma 128 64 qor = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6r : qma 192 64 qor = true := by decide +kernel
theorem q8d : qma 0 256 qor = true := (@q5n 0 128 128 qor (@q5n 0 64 64 qor qbp qa7) (@q5n 128 64 64 qor q6f q6r))
theorem qrn : qc3 q13z q1ay qvb (q9o q1ay q14k) qfh (q1ek 0 qm8 qvh q10s 0) qal 7 = true := q8d
theorem qpv : qma 0 0 qx3 = true := rfl
theorem qxj : q1ey q14k := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qvs) qvy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs0 : q1ex q13z qal q1ay 8 := by
  apply qwp _ _ _ _ qu5 _ _ _ qxj _ qrn qpv
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qal; decide +kernel
  · decide +kernel
  · simp only [q14k, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1aj : Nat := 0xec0efb
abbrev q1cv : Nat := q1ew &&& q1aj
abbrev qbd : List Nat := q75 q1aj q1f4 [0, 1, 6, 7, 9, 10, 11, 3]
def q15e : (Nat × List Nat × Nat × Nat) := (q1aj, qbd, 8, q1cv)
def q14j : List (Nat × List Nat × Nat × Nat) := [q1af, q13t]
def qta : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 9, 4, 22, 23, 1, 1, 1, 1, 1, 1, 0, 6, 3, 10, 5, 11, 18, 19, 21, 0, 0, 0], rfl⟩
def qlw : (Nat × Nat) := (0x0, 0)
def qg9 := q8l qbd []
def qu3 : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q1c9 : (Nat → Nat × Nat) := fun _ => (0,0)
def q10z := qfb q1aj 0 (qhi qbd 0x0 0x0 0) 7 q1c9
def qml := quc q1aj qbd 7 q1c9
def qhp : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qtg := qyx qhp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10c : qj2 q1aj q1cv 36 qtg := q7c (by decide +kernel)
def qry := qer q1aj q1cv qta (q9o q1cv q14j) 0 qml qtg qu3 qlw q10z
def qpl (token : Nat) : Bool :=
  let s := qpf qbd 7 token
  !qa5 qg9 s.2.1 || qtw q1aj q1cv qta (q9o q1cv q14j) s ||
  q1ek 0 qml qtg qu3 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qe0 : qma 0 64 qpl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9i : qma 64 64 qpl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q78 : qma 128 64 qpl = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q74 : qma 192 64 qpl = true := by decide +kernel
theorem q76 : qma 0 256 qpl = true := (@q5n 0 128 128 qpl (@q5n 0 64 64 qpl qe0 q9i) (@q5n 128 64 64 qpl q78 q74))
theorem qqs : qc3 q1aj q1cv qta (q9o q1cv q14j) qg9 (q1ek 0 qml qtg qu3 0) qbd 7 = true := q76
theorem qof : qma 0 0 qry = true := rfl
theorem qva : q1ey q14j := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qx9) qyp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10n : q1ex q1aj qbd q1cv 8 := by
  apply qwp _ _ _ _ q10c _ _ _ qva _ qqs qof
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qbd; decide +kernel
  · decide +kernel
  · simp only [q14j, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q16c : Nat := 0xf80fbe
abbrev q18f : Nat := q1ew &&& q16c
abbrev qco : List Nat := q75 q16c q1f4 [0, 1, 7, 8, 9, 10, 11, 3]
def q18w : (Nat × List Nat × Nat × Nat) := (q16c, qco, 8, q18f)
def q1bl : List (Nat × List Nat × Nat × Nat) := [q13e, q13t, q11v]
def qr3 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 2, 8, 9, 4, 22, 23, 1, 1, 1, 1, 3, 10, 5, 11, 19, 20, 21, 3, 3, 3, 3, 3], rfl⟩
def qqi : (Nat × Nat) := (0x0, 0)
def qga := q8l qco []
def q10t : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q142 : (Nat → Nat × Nat) := fun _ => (0,0)
def q15t := qfb q16c 0 (qhi qco 0x0 0x0 0) 7 q142
def qna := quc q16c qco 7 q142
def qi0 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qr9 := qyx qi0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvl : qj2 q16c q18f 36 qr9 := q7c (by decide +kernel)
def qv3 := qer q16c q18f qr3 (q9o q18f q1bl) 0 qna qr9 q10t qqi q15t
def qpg (token : Nat) : Bool :=
  let s := qpf qco 7 token
  !qa5 qga s.2.1 || qtw q16c q18f qr3 (q9o q18f q1bl) s ||
  q1ek 0 qna qr9 q10t 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qe1 : qma 0 64 qpg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q91 : qma 64 64 qpg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8e : qma 128 64 qpg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7i : qma 192 64 qpg = true := by decide +kernel
theorem q71 : qma 0 256 qpg = true := (@q5n 0 128 128 qpg (@q5n 0 64 64 qpg qe1 q91) (@q5n 128 64 64 qpg q8e q7i))
theorem qyy : qc3 q16c q18f qr3 (q9o q18f q1bl) qga (q1ek 0 qna qr9 q10t 0) qco 7 = true := q71
theorem qq0 : qma 0 0 qv3 = true := rfl
theorem qvp : q1ey q1bl := qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qvn) qx9) qvs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quo : q1ex q16c qco q18f 8 := by
  apply qwp _ _ _ _ qvl _ _ _ qvp _ qyy qq0
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qco; decide +kernel
  · decide +kernel
  · simp only [q1bl, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q19d : Nat := 0xf80f8003e
abbrev q19j : Nat := q1ew &&& q19d
abbrev qbj : List Nat := q75 q19d q1f4 [0, 3, 7, 8, 9, 10, 11, 5]
def q128 : (Nat × List Nat × Nat × Nat) := (q19d, qbj, 8, q19j)
def q11k (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x79d71b6996124503ce5d63544d530b2892078e21a07e1144002043 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsv : q1ex q19d qbj q19j 8 := by
  apply q3 q11k qs0
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1da : Nat := 0xcf3cf3
abbrev q13u : Nat := q1ew &&& q1da
abbrev qbs : List Nat := q75 q1da q1f4 [0, 1, 2, 6, 7, 10, 11, 3]
def q1aw : (Nat × List Nat × Nat × Nat) := (q1da, qbs, 8, q13u)
def q143 : List (Nat × List Nat × Nat × Nat) := [q16w, q1af, q14u, q14h, q159, q132]
def qx8 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 13, 4, 16, 17, 22, 23, 1, 1, 1, 1, 0, 6, 12, 10, 5, 11, 18, 19, 0, 0, 0, 0], rfl⟩
def qpj : (Nat × Nat) := (0x26170905c16170285c2616090581811058440a1105040260d05834140d0283426070581c14070301c1404028100004098040001, 23)
def qf5 := q8l qbs []
def qqz : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x40400000038800d160ac400a1002443001 0xe6245b20298d1188040341008100d04020df446321258f4ec406342298f0c108203c00f3 9 4 12 4 1 4
def q1bn : (Nat → Nat × Nat) := fun i => qkv 4 16 0x624ef4416421640a634a63d1c4086201342131e103440421010201e10f30 i
def q141 := qfb q1da 23 (qhi qbs 0xfc0001e700003100e001fe300000007f800000f000001f 0xcc2204632a200122844110246004a0400008567808420d 23) 7 q1bn
def qo6 := quc q1da qbs 7 q1bn
def qhm : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qs5 := qyx qhm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q104 : qj2 q1da q13u 36 qs5 := q7c (by decide +kernel)
def qrd := qer q1da q13u qx8 (q9o q13u q143) 15 qo6 qs5 qqz qpj q141
def qmx (token : Nat) : Bool :=
  let s := qpf qbs 7 token
  !qa5 qf5 s.2.1 || qtw q1da q13u qx8 (q9o q13u q143) s ||
  q1ek 15 qo6 qs5 qqz 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbv : qma 0 64 qmx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q98 : qma 64 64 qmx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q61 : qma 128 64 qmx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q79 : qma 192 64 qmx = true := by decide +kernel
theorem q5t : qma 0 256 qmx = true := (@q5n 0 128 128 qmx (@q5n 0 64 64 qmx qbv q98) (@q5n 128 64 64 qmx q61 q79))
theorem q10q : qc3 q1da q13u qx8 (q9o q13u q143) qf5 (q1ek 15 qo6 qs5 qqz 0) qbs 7 = true := q5t
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql3 : qma 0 15 qrd = true := by decide +kernel
theorem qlq : qma 0 15 qrd = true := ql3
theorem qvo : q1ey q143 := qic (qic (qic (qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qy4) qzd) qxe) qwb) qyp) qv0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxy : q1ex q1da qbs q13u 8 := by
  apply qwp _ _ _ _ q104 _ _ _ qvo _ q10q qlq
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qbs; decide +kernel
  · decide +kernel
  · simp only [q143, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q147 : Nat := 0xd75d75
abbrev q12c : Nat := q1ew &&& q147
abbrev qcb : List Nat := q75 q147 q1f4 [0, 1, 2, 6, 8, 10, 11, 3]
def q137 : (Nat × List Nat × Nat × Nat) := (q147, qcb, 8, q12c)
def q1ci (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6da6585d65535124503cd38c2ca2472061440c1080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvt : q1ex q147 qcb q12c 8 := by
  apply q3 q1ci qxy
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1bt : Nat := 0xdb6db6
abbrev q122 : Nat := q1ew &&& q1bt
abbrev qdm : List Nat := q75 q1bt q1f4 [0, 1, 2, 7, 8, 10, 11, 3]
def q155 : (Nat × List Nat × Nat × Nat) := (q1bt, qdm, 8, q122)
def q1bk : List (Nat × List Nat × Nat × Nat) := [q16w, q1ax, q13e, q1d6, q13p, q19w, q15w, q192]
def qun : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 13, 2, 8, 14, 4, 16, 17, 22, 23, 1, 10, 5, 11, 19, 20, 10, 10, 10, 10, 10, 10, 10], rfl⟩
def qng : (Nat × Nat) := (0x28170585c0a170a05816110284414100a03816080501c1404028100a01, 13)
def qfx := q8l qdm []
def qvq : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x1d6400121c1 0x30282028392d292c5c394c38101c00e3 6 2 12 3 1 2
def q11z : (Nat → Nat × Nat) := fun i => qkv 3 15 0x30e4e1c192d525880708718 i
def q1d1 := qfb q1bt 13 (qhi qdm 0xf00760048c0300048780030007 0x910364c09922000000012b8483 13) 7 q11z
def qmj := quc q1bt qdm 7 q11z
def qis : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qz9 := qyx qis
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw4 : qj2 q1bt q122 36 qz9 := q7c (by decide +kernel)
def qtt := qer q1bt q122 qun (q9o q122 q1bk) 6 qmj qz9 qvq qng q1d1
def qnx (token : Nat) : Bool :=
  let s := qpf qdm 7 token
  !qa5 qfx s.2.1 || qtw q1bt q122 qun (q9o q122 q1bk) s ||
  q1ek 6 qmj qz9 qvq 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbb : qma 0 64 qnx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q94 : qma 64 64 qnx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7g : qma 128 64 qnx = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7n : qma 192 64 qnx = true := by decide +kernel
theorem q8q : qma 0 256 qnx = true := (@q5n 0 128 128 qnx (@q5n 0 64 64 qnx qbb q94) (@q5n 128 64 64 qnx q7g q7n))
theorem qyr : qc3 q1bt q122 qun (q9o q122 q1bk) qfx (q1ek 6 qmj qz9 qvq 0) qdm 7 = true := q8q
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qlf : qma 0 6 qtt = true := by decide +kernel
theorem qoz : qma 0 6 qtt = true := qlf
theorem qsu : q1ey q1bk := qic (qic (qic (qic (qic (qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qs6) qyw) qxa) qt0) qu7) qvs) qwe) qv0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw6 : q1ex q1bt qdm q122 8 := by
  apply qwp _ _ _ _ qw4 _ _ _ qsu _ qyr qoz
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qdm; decide +kernel
  · decide +kernel
  · simp only [q1bk, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def q1bf : Nat := 0xebaeba
abbrev q1a3 : Nat := q1ew &&& q1bf
abbrev qao : List Nat := q75 q1bf q1f4 [0, 1, 2, 7, 9, 10, 11, 3]
def q1cx : (Nat × List Nat × Nat × Nat) := (q1bf, qao, 8, q1a3)
def q15n : List (Nat × List Nat × Nat × Nat) := [q13t, q17o]
def qw3 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 13, 9, 4, 16, 17, 22, 23, 1, 1, 1, 3, 15, 10, 5, 11, 19, 21, 3, 3, 3, 3, 3], rfl⟩
def qp4 : (Nat × Nat) := (0x0, 0)
def qet := q8l qao []
def qsr : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q1dc : (Nat → Nat × Nat) := fun _ => (0,0)
def q1bo := qfb q1bf 0 (qhi qao 0x0 0x0 0) 7 q1dc
def qmr := quc q1bf qao 7 q1dc
def qh0 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qub := qyx qh0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzo : qj2 q1bf q1a3 36 qub := q7c (by decide +kernel)
def qwm := qer q1bf q1a3 qw3 (q9o q1a3 q15n) 0 qmr qub qsr qp4 q1bo
def qli (token : Nat) : Bool :=
  let s := qpf qao 7 token
  !qa5 qet s.2.1 || qtw q1bf q1a3 qw3 (q9o q1a3 q15n) s ||
  q1ek 0 qmr qub qsr 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qas : qma 0 64 qli = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa4 : qma 64 64 qli = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6a : qma 128 64 qli = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5p : qma 192 64 qli = true := by decide +kernel
theorem q5f : qma 0 256 qli = true := (@q5n 0 128 128 qli (@q5n 0 64 64 qli qas qa4) (@q5n 128 64 64 qli q6a q5p))
theorem qs7 : qc3 q1bf q1a3 qw3 (q9o q1a3 q15n) qet (q1ek 0 qmr qub qsr 0) qao 7 = true := q5f
theorem qoy : qma 0 0 qwm = true := rfl
theorem qvc : q1ey q15n := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qtv) qx9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsb : q1ex q1bf qao q1a3 8 := by
  apply qwp _ _ _ _ qzo _ _ _ qvc _ qs7 qoy
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qao; decide +kernel
  · decide +kernel
  · simp only [q15n, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q16u : Nat := 0x33cc0cf3
abbrev q198 : Nat := q1ew &&& q16u
abbrev qb7 : List Nat := q75 q16u q1f4 [0, 1, 3, 6, 7, 10, 11, 4]
def q197 : List (Nat × List Nat × Nat × Nat) := [q112, q15x]
def qyt : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 4, 22, 23, 25, 29, 1, 1, 1, 1, 1, 0, 6, 18, 19, 10, 5, 11, 24, 28, 0, 0, 0], rfl⟩
def qnu : (Nat × Nat) := (0x0, 0)
def qge := q8l qb7 []
def qr7 : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q17m : (Nat → Nat × Nat) := fun _ => (0,0)
def q11f := qfb q16u 0 (qhi qb7 0x0 0x0 0) 7 q17m
def qny := quc q16u qb7 7 q17m
def qh7 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qwc := qyx qh7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy1 : qj2 q16u q198 36 qwc := q7c (by decide +kernel)
def qxg := qer q16u q198 qyt (q9o q198 q197) 0 qny qwc qr7 qnu q11f
def qqj (token : Nat) : Bool :=
  let s := qpf qb7 7 token
  !qa5 qge s.2.1 || qtw q16u q198 qyt (q9o q198 q197) s ||
  q1ek 0 qny qwc qr7 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qdk : qma 0 64 qqj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9b : qma 64 64 qqj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6y : qma 128 64 qqj = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q89 : qma 192 64 qqj = true := by decide +kernel
theorem q8m : qma 0 256 qqj = true := (@q5n 0 128 128 qqj (@q5n 0 64 64 qqj qdk q9b) (@q5n 128 64 64 qqj q6y q89))
theorem qwv : qc3 q16u q198 qyt (q9o q198 q197) qge (q1ek 0 qny qwc qr7 0) qb7 7 = true := q8m
theorem qle : qma 0 0 qxg = true := rfl
theorem qu1 : q1ey q197 := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qvj) qu0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qzg : q1ex q16u qb7 q198 8 := by
  apply qwp _ _ _ _ qy1 _ _ _ qu1 _ qwv qle
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qb7; decide +kernel
  · decide +kernel
  · simp only [q197, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q11c : Nat := 0x35d40d75
abbrev q1an : Nat := q1ew &&& q11c
abbrev qct : List Nat := q75 q11c q1f4 [0, 1, 3, 6, 8, 10, 11, 4]
def q14r : (Nat × List Nat × Nat × Nat) := (q11c, qct, 8, q1an)
def q13q (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e28607de75c6d96985d65535124503ce34c2ca2472061440c1080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quk : q1ex q11c qct q1an 8 := by
  apply q3 q13q qzg
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1a8 : Nat := 0x36d80db6
abbrev q14i : Nat := q1ew &&& q1a8
abbrev qei : List Nat := q75 q1a8 q1f4 [0, 1, 3, 7, 8, 10, 11, 4]
def q11r : (Nat × List Nat × Nat × Nat) := (q1a8, qei, 8, q14i)
def q19c : List (Nat × List Nat × Nat × Nat) := [q13e, q16l, q16m, q13k]
def qqx : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 2, 8, 4, 22, 23, 25, 26, 29, 1, 1, 19, 20, 10, 5, 11, 28, 19, 19, 19, 19, 19, 19], rfl⟩
def qmh : (Nat × Nat) := (0x0, 0)
def qfn := q8l qei []
def qqt : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q1bi : (Nat → Nat × Nat) := fun _ => (0,0)
def q15u := qfb q1a8 0 (qhi qei 0x0 0x0 0) 7 q1bi
def qmg := quc q1a8 qei 7 q1bi
def qhd : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qw2 := qyx qhd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyl : qj2 q1a8 q14i 36 qw2 := q7c (by decide +kernel)
def qv4 := qer q1a8 q14i qqx (q9o q14i q19c) 0 qmg qw2 qqt qmh q15u
def qlt (token : Nat) : Bool :=
  let s := qpf qei 7 token
  !qa5 qfn s.2.1 || qtw q1a8 q14i qqx (q9o q14i q19c) s ||
  q1ek 0 qmg qw2 qqt 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcq : qma 0 64 qlt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q90 : qma 64 64 qlt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q67 : qma 128 64 qlt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q65 : qma 192 64 qlt = true := by decide +kernel
theorem q6x : qma 0 256 qlt = true := (@q5n 0 128 128 qlt (@q5n 0 64 64 qlt qcq q90) (@q5n 128 64 64 qlt q67 q65))
theorem qsg : qc3 q1a8 q14i qqx (q9o q14i q19c) qfn (q1ek 0 qmg qw2 qqt 0) qei 7 = true := q6x
theorem qq2 : qma 0 0 qv4 = true := rfl
theorem qxs : q1ey q19c := qic (qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qsf) qqw) qre) qvs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsx : q1ex q1a8 qei q14i 8 := by
  apply qwp _ _ _ _ qyl _ _ _ qxs _ qsg qq2
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qei; decide +kernel
  · decide +kernel
  · simp only [q19c, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def q163 : Nat := 0xe80e80eba
abbrev q19g : Nat := q1ew &&& q163
abbrev qau : List Nat := q75 q163 q1f4 [0, 1, 3, 7, 9, 10, 11, 5]
def q13f : (Nat × List Nat × Nat × Nat) := (q163, qau, 8, q19g)
def q1a4 : List (Nat × List Nat × Nat × Nat) := [q15v, q1b4]
def qrw : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 9, 4, 22, 23, 31, 1, 1, 1, 1, 1, 19, 3, 21, 10, 5, 11, 33, 34, 35, 19, 19, 19], rfl⟩
def qpm : (Nat × Nat) := (0x0, 0)
def qfp := q8l qau []
def qru : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q17u : (Nat → Nat × Nat) := fun _ => (0,0)
def q17a := qfb q163 0 (qhi qau 0x0 0x0 0) 7 q17u
def qmm := quc q163 qau 7 q17u
def qir : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qtb := qyx qir
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qtr : qj2 q163 q19g 36 qtb := q7c (by decide +kernel)
def qus := qer q163 q19g qrw (q9o q19g q1a4) 0 qmm qtb qru qpm q17a
def qnk (token : Nat) : Bool :=
  let s := qpf qau 7 token
  !qa5 qfp s.2.1 || qtw q163 q19g qrw (q9o q19g q1a4) s ||
  q1ek 0 qmm qtb qru 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qc7 : qma 0 64 qnk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa2 : qma 64 64 qnk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q83 : qma 128 64 qnk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5e : qma 192 64 qnk = true := by decide +kernel
theorem q5x : qma 0 256 qnk = true := (@q5n 0 128 128 qnk (@q5n 0 64 64 qnk qc7 qa2) (@q5n 128 64 64 qnk q83 q5e))
theorem qul : qc3 q163 q19g qrw (q9o q19g q1a4) qfp (q1ek 0 qmm qtb qru 0) qau 7 = true := q5x
theorem qqe : qma 0 0 qus = true := rfl
theorem qxn : q1ey q1a4 := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qw8) quu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qwg : q1ex q163 qau q19g 8 := by
  apply qwp _ _ _ _ qtr _ _ _ qxn _ qul qqe
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qau; decide +kernel
  · decide +kernel
  · simp only [q1a4, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q19p : Nat := 0xf00f00f3c
abbrev q1ca : Nat := q1ew &&& q19p
abbrev qde : List Nat := q75 q19p q1f4 [0, 1, 3, 8, 9, 10, 11, 5]
def q16q : (Nat × List Nat × Nat × Nat) := (q19p, qde, 8, q1ca)
def q15q (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e285f81e75c6da6585d65535124503ce34c2ca2472061440c1080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxc : q1ex q19p qde q1ca 8 := by
  apply q3 q15q qwg
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q12e : Nat := 0xdf7df7
abbrev q13w : Nat := q1ew &&& q12e
abbrev qaq : List Nat := q75 q12e q1f4 [0, 1, 2, 6, 7, 8, 10, 11, 3]
def q1a9 : List (Nat × List Nat × Nat × Nat) := [q137, q155]
def qu9 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 13, 2, 8, 14, 4, 16, 17, 22, 23, 1, 0, 6, 12, 10, 5, 11, 18, 19, 20, 0, 0, 0], rfl⟩
def qmn : (Nat × Nat) := (0x0, 0)
def qf9 := q8l qaq []
def qxz : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q12j : (Nat → Nat × Nat) := fun _ => (0,0)
def q1d3 := qfb q12e 0 (qhi qaq 0x0 0x0 0) 8 q12j
def qqo := quc q12e qaq 8 q12j
def qhs : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qzc := qyx qhs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyo : qj2 q12e q13w 36 qzc := q7c (by decide +kernel)
def qt5 := qer q12e q13w qu9 (q9o q13w q1a9) 0 qqo qzc qxz qmn q1d3
def qp6 (token : Nat) : Bool :=
  let s := qpf qaq 8 token
  !qa5 qf9 s.2.1 || qtw q12e q13w qu9 (q9o q13w q1a9) s ||
  q1ek 0 qqo qzc qxz 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcx : qma 0 64 qp6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8v : qma 64 64 qp6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6j : qma 128 64 qp6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7m : qma 192 64 qp6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8a : qma 256 64 qp6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6u : qma 320 64 qp6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5l : qma 384 64 qp6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7h : qma 448 64 qp6 = true := by decide +kernel
theorem q6o : qma 0 512 qp6 = true := (@q5n 0 256 256 qp6 (@q5n 0 128 128 qp6 (@q5n 0 64 64 qp6 qcx q8v) (@q5n 128 64 64 qp6 q6j q7m)) (@q5n 256 128 128 qp6 (@q5n 256 64 64 qp6 q8a q6u) (@q5n 384 64 64 qp6 q5l q7h)))
theorem qso : qc3 q12e q13w qu9 (q9o q13w q1a9) qf9 (q1ek 0 qqo qzc qxz 0) qaq 8 = true := q6o
theorem qqd : qma 0 0 qt5 = true := rfl
theorem qud : q1ey q1a9 := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qw6) qvt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qyg : q1ex q12e qaq q13w 9 := by
  apply qwp _ _ _ _ qyo _ _ _ qud _ qso qqd
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qaq; decide +kernel
  · decide +kernel
  · simp only [q1a9, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1av : Nat := 0xefbefb
abbrev q12w : Nat := q1ew &&& q1av
abbrev qaj : List Nat := q75 q1av q1f4 [0, 1, 2, 6, 7, 9, 10, 11, 3]
def q1cq : (Nat × List Nat × Nat × Nat) := (q1av, qaj, 9, q12w)
def q1a1 : List (Nat × List Nat × Nat × Nat) := [q1aw, q1cx]
def qy6 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 13, 9, 4, 16, 17, 22, 23, 1, 1, 1, 0, 6, 12, 3, 15, 10, 5, 11, 18, 19, 21, 0], rfl⟩
def qpi : (Nat × Nat) := (0x0, 0)
def qfo := q8l qaj []
def qra : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q18c : (Nat → Nat × Nat) := fun _ => (0,0)
def q15f := qfb q1av 0 (qhi qaj 0x0 0x0 0) 8 q18c
def qnv := quc q1av qaj 8 q18c
def qhx : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qts := qyx qhx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qux : qj2 q1av q12w 36 qts := q7c (by decide +kernel)
def qvz := qer q1av q12w qy6 (q9o q12w q1a1) 0 qnv qts qra qpi q15f
def qlk (token : Nat) : Bool :=
  let s := qpf qaj 8 token
  !qa5 qfo s.2.1 || qtw q1av q12w qy6 (q9o q12w q1a1) s ||
  q1ek 0 qnv qts qra 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbc : qma 0 64 qlk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q96 : qma 64 64 qlk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5b : qma 128 64 qlk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7f : qma 192 64 qlk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q64 : qma 256 64 qlk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7u : qma 320 64 qlk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5j : qma 384 64 qlk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8t : qma 448 64 qlk = true := by decide +kernel
theorem q7o : qma 0 512 qlk = true := (@q5n 0 256 256 qlk (@q5n 0 128 128 qlk (@q5n 0 64 64 qlk qbc q96) (@q5n 128 64 64 qlk q5b q7f)) (@q5n 256 128 128 qlk (@q5n 256 64 64 qlk q64 q7u) (@q5n 384 64 64 qlk q5j q8t)))
theorem qtn : qc3 q1av q12w qy6 (q9o q12w q1a1) qfo (q1ek 0 qnv qts qra 0) qaj 8 = true := q7o
theorem qpc : qma 0 0 qvz = true := rfl
theorem qzf : q1ey q1a1 := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qsb) qxy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q107 : q1ex q1av qaj q12w 9 := by
  apply qwp _ _ _ _ qux _ _ _ qzf _ qtn qpc
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qaj; decide +kernel
  · decide +kernel
  · simp only [q1a1, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q191 : Nat := 0x37dc0df7
abbrev q11w : Nat := q1ew &&& q191
abbrev qba : List Nat := q75 q191 q1f4 [0, 1, 3, 6, 7, 8, 10, 11, 4]
def q195 : List (Nat × List Nat × Nat × Nat) := [q14r, q11r]
def q103 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 2, 8, 4, 22, 23, 25, 26, 29, 1, 1, 0, 6, 18, 19, 20, 10, 5, 11, 24, 28, 0, 0], rfl⟩
def qpw : (Nat × Nat) := (0x0, 0)
def qfe := q8l qba []
def qx0 : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q19b : (Nat → Nat × Nat) := fun _ => (0,0)
def q156 := qfb q191 0 (qhi qba 0x0 0x0 0) 8 q19b
def qlj := quc q191 qba 8 q19b
def qiy : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qvx := qyx qiy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10x : qj2 q191 q11w 36 qvx := q7c (by decide +kernel)
def qvv := qer q191 q11w q103 (q9o q11w q195) 0 qlj qvx qx0 qpw q156
def qlp (token : Nat) : Bool :=
  let s := qpf qba 8 token
  !qa5 qfe s.2.1 || qtw q191 q11w q103 (q9o q11w q195) s ||
  q1ek 0 qlj qvx qx0 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qeb : qma 0 64 qlp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9x : qma 64 64 qlp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7p : qma 128 64 qlp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6w : qma 192 64 qlp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8i : qma 256 64 qlp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q72 : qma 320 64 qlp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7l : qma 384 64 qlp = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6v : qma 448 64 qlp = true := by decide +kernel
theorem q8o : qma 0 512 qlp = true := (@q5n 0 256 256 qlp (@q5n 0 128 128 qlp (@q5n 0 64 64 qlp qeb q9x) (@q5n 128 64 64 qlp q7p q6w)) (@q5n 256 128 128 qlp (@q5n 256 64 64 qlp q8i q72) (@q5n 384 64 64 qlp q7l q6v)))
theorem qs3 : qc3 q191 q11w q103 (q9o q11w q195) qfe (q1ek 0 qlj qvx qx0 0) qba 8 = true := q8o
theorem qqa : qma 0 0 qvv = true := rfl
theorem qv7 : q1ey q195 := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qsx) quk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qsh : q1ex q191 qba q11w 9 := by
  apply qwp _ _ _ _ q10x _ _ _ qv7 _ qs3 qqa
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qba; decide +kernel
  · decide +kernel
  · simp only [q195, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q1db : Nat := 0xec0ec0efb
abbrev q1cw : Nat := q1ew &&& q1db
abbrev qe6 : List Nat := q75 q1db q1f4 [0, 1, 3, 6, 7, 9, 10, 11, 5]
def q1b0 : (Nat × List Nat × Nat × Nat) := (q1db, qe6, 9, q1cw)
def q13r : List (Nat × List Nat × Nat × Nat) := [q15e, q13f, q19f]
def qx7 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 9, 4, 22, 23, 31, 1, 1, 1, 1, 1, 0, 6, 18, 19, 3, 21, 10, 5, 11, 30, 33, 34], rfl⟩
def qpk : (Nat × Nat) := (0x0, 0)
def qew := q8l qe6 []
def qv9 : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q1c6 : (Nat → Nat × Nat) := fun _ => (0,0)
def q19l := qfb q1db 0 (qhi qe6 0x0 0x0 0) 8 q1c6
def qq9 := quc q1db qe6 8 q1c6
def qib : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qyu := qyx qib
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr8 : qj2 q1db q1cw 36 qyu := q7c (by decide +kernel)
def qtf := qer q1db q1cw qx7 (q9o q1cw q13r) 0 qq9 qyu qv9 qpk q19l
def qqf (token : Nat) : Bool :=
  let s := qpf qe6 8 token
  !qa5 qew s.2.1 || qtw q1db q1cw qx7 (q9o q1cw q13r) s ||
  q1ek 0 qq9 qyu qv9 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qak : qma 0 64 qqf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q93 : qma 64 64 qqf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8c : qma 128 64 qqf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5m : qma 192 64 qqf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7v : qma 256 64 qqf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5c : qma 320 64 qqf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5y : qma 384 64 qqf = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q80 : qma 448 64 qqf = true := by decide +kernel
theorem q7b : qma 0 512 qqf = true := (@q5n 0 256 256 qqf (@q5n 0 128 128 qqf (@q5n 0 64 64 qqf qak q93) (@q5n 128 64 64 qqf q8c q5m)) (@q5n 256 128 128 qqf (@q5n 256 64 64 qqf q7v q5c) (@q5n 384 64 64 qqf q5y q80)))
theorem qrp : qc3 q1db q1cw qx7 (q9o q1cw q13r) qew (q1ek 0 qq9 qyu qv9 0) qe6 8 = true := q7b
theorem qmv : qma 0 0 qtf = true := rfl
theorem qt7 : q1ey q13r := qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qr6) qwg) q10n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy3 : q1ex q1db qe6 q1cw 9 := by
  apply qwp _ _ _ _ qr8 _ _ _ qt7 _ qrp qmv
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qe6; decide +kernel
  · decide +kernel
  · simp only [q13r, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def q16k : Nat := 0xefbec0ec0
abbrev q13m : Nat := q1ew &&& q16k
abbrev qdy : List Nat := q75 q16k q1f4 [1, 3, 4, 6, 7, 9, 10, 11, 5]
def q1bq : (Nat × List Nat × Nat × Nat) := (q16k, qdy, 9, q13m)
def q194 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8a38607de6944503ce59754d4d23081440c228b2411c671d6c0658 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qxp : q1ex q16k qdy q13m 9 := by
  apply q3 q194 qy3
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q149 : Nat := 0xf80f80fbe
abbrev q144 : Nat := q1ew &&& q149
abbrev qcs : List Nat := q75 q149 q1f4 [0, 1, 3, 7, 8, 9, 10, 11, 5]
def q1ag : (Nat × List Nat × Nat × Nat) := (q149, qcs, 9, q144)
def q19z : List (Nat × List Nat × Nat × Nat) := [q18w, q128, q13f, q16q]
def qr1 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 2, 8, 9, 4, 22, 23, 31, 32, 1, 1, 19, 20, 3, 21, 10, 5, 11, 33, 34, 35, 19, 19], rfl⟩
def qnt : (Nat × Nat) := (0x0, 0)
def qeq := q8l qcs []
def qsy : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q13n : (Nat → Nat × Nat) := fun _ => (0,0)
def q18m := qfb q149 0 (qhi qcs 0x0 0x0 0) 8 q13n
def qos := quc q149 qcs 8 q13n
def qh2 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qxl := qyx qh2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qvm : qj2 q149 q144 36 qxl := q7c (by decide +kernel)
def qx6 := qer q149 q144 qr1 (q9o q144 q19z) 0 qos qxl qsy qnt q18m
def qoq (token : Nat) : Bool :=
  let s := qpf qcs 8 token
  !qa5 qeq s.2.1 || qtw q149 q144 qr1 (q9o q144 q19z) s ||
  q1ek 0 qos qxl qsy 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qcc : qma 0 64 qoq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9w : qma 64 64 qoq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q60 : qma 128 64 qoq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6q : qma 192 64 qoq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5r : qma 256 64 qoq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8r : qma 320 64 qoq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7d : qma 384 64 qoq = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7k : qma 448 64 qoq = true := by decide +kernel
theorem q87 : qma 0 512 qoq = true := (@q5n 0 256 256 qoq (@q5n 0 128 128 qoq (@q5n 0 64 64 qoq qcc q9w) (@q5n 128 64 64 qoq q60 q6q)) (@q5n 256 128 128 qoq (@q5n 256 64 64 qoq q5r q8r) (@q5n 384 64 64 qoq q7d q7k)))
theorem q10b : qc3 q149 q144 qr1 (q9o q144 q19z) qeq (q1ek 0 qos qxl qsy 0) qcs 8 = true := q87
theorem qnm : qma 0 0 qx6 = true := rfl
theorem qy8 : q1ey q19z := qic (qic (qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qxc) qwg) qsv) quo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qx1 : q1ex q149 qcs q144 9 := by
  apply qwp _ _ _ _ qvm _ _ _ qy8 _ q10b qnm
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qcs; decide +kernel
  · decide +kernel
  · simp only [q19z, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def q18q : Nat := 0xf80fbe03e
abbrev q11g : Nat := q1ew &&& q18q
abbrev qbq : List Nat := q75 q18q q1f4 [0, 2, 3, 7, 8, 9, 10, 11, 5]
def q12z : (Nat × List Nat × Nat × Nat) := (q18q, qbq, 9, q11g)
def q11l (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x79d71b69961230b2895d62144d54501ce34f8e21a07e1144002043 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qth : q1ex q18q qbq q11g 9 := by
  apply q3 q11l qyg
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q120 : Nat := 0xfbef8003e
abbrev q14w : Nat := q1ew &&& q120
abbrev qcy : List Nat := q75 q120 q1f4 [0, 3, 4, 7, 8, 9, 10, 11, 5]
def q14y : (Nat × List Nat × Nat × Nat) := (q120, qcy, 9, q14w)
def q12n (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x79849140f75c39a65b5d63544d530b2892078e21a07e1144002043 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qrr : q1ex q120 qcy q14w 9 := by
  apply q3 q12n qsh
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q16v : Nat := 0xfbef80f80
abbrev q13y : Nat := q1ew &&& q16v
abbrev qb3 : List Nat := q75 q16v q1f4 [1, 3, 4, 7, 8, 9, 10, 11, 5]
def q12r : (Nat × List Nat × Nat × Nat) := (q16v, qb3, 9, q13y)
def q139 (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8a38607de6124503ce5975544cd3061440c228b2481c171d6da640 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu2 : q1ex q16v qb3 q13y 9 := by
  apply q3 q139 qx1
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q1cm : Nat := 0xec0efbefb
abbrev q17f : Nat := q1ew &&& q1cm
abbrev qcz : List Nat := q75 q1cm q1f4 [0, 1, 2, 3, 6, 7, 9, 10, 11, 5]
def q15s : List (Nat × List Nat × Nat × Nat) := [q1cq, q1b0]
def qug : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 13, 9, 4, 16, 22, 17, 23, 31, 1, 1, 0, 6, 12, 18, 19, 3, 15, 21, 10, 5, 11, 30], rfl⟩
def qn8 : (Nat × Nat) := (0x0, 0)
def qg5 := q8l qcz []
def qzu : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q12h : (Nat → Nat × Nat) := fun _ => (0,0)
def q1bs := qfb q1cm 0 (qhi qcz 0x0 0x0 0) 9 q12h
def qpx := quc q1cm qcz 9 q12h
def qhh : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qtd := qyx qhh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu6 : qj2 q1cm q17f 36 qtd := q7c (by decide +kernel)
def qy9 := qer q1cm q17f qug (q9o q17f q15s) 0 qpx qtd qzu qn8 q1bs
def qm6 (token : Nat) : Bool :=
  let s := qpf qcz 9 token
  !qa5 qg5 s.2.1 || qtw q1cm q17f qug (q9o q17f q15s) s ||
  q1ek 0 qpx qtd qzu 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qbr : qma 0 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9n : qma 64 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8g : qma 128 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6m : qma 192 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q66 : qma 256 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q85 : qma 320 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7y : qma 384 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q69 : qma 448 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q73 : qma 512 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5z : qma 576 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6s : qma 640 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8j : qma 704 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5q : qma 768 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8k : qma 832 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q63 : qma 896 64 qm6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7x : qma 960 64 qm6 = true := by decide +kernel
theorem q8h : qma 0 1024 qm6 = true := (@q5n 0 512 512 qm6 (@q5n 0 256 256 qm6 (@q5n 0 128 128 qm6 (@q5n 0 64 64 qm6 qbr q9n) (@q5n 128 64 64 qm6 q8g q6m)) (@q5n 256 128 128 qm6 (@q5n 256 64 64 qm6 q66 q85) (@q5n 384 64 64 qm6 q7y q69))) (@q5n 512 256 256 qm6 (@q5n 512 128 128 qm6 (@q5n 512 64 64 qm6 q73 q5z) (@q5n 640 64 64 qm6 q6s q8j)) (@q5n 768 128 128 qm6 (@q5n 768 64 64 qm6 q5q q8k) (@q5n 896 64 64 qm6 q63 q7x))))
theorem qsm : qc3 q1cm q17f qug (q9o q17f q15s) qg5 (q1ek 0 qpx qtd qzu 0) qcz 9 = true := q8h
theorem qp5 : qma 0 0 qy9 = true := rfl
theorem qz4 : q1ey q15s := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qy3) q107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr5 : q1ex q1cm qcz q17f 10 := by
  apply qwp _ _ _ _ qu6 _ _ _ qz4 _ qsm qp5
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qcz; decide +kernel
  · decide +kernel
  · simp only [q15s, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qxw : Nat := 0xefbec0efb
abbrev qy2 : Nat := q1ew &&& qxw
abbrev q9k : List Nat := q75 qxw q1f4 [0, 1, 3, 4, 6, 7, 9, 10, 11, 5]
def qw1 : List (Nat × List Nat × Nat × Nat) := [q1b0, q1bq]
def qlb : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 25, 9, 4, 22, 23, 29, 31, 1, 1, 1, 0, 6, 18, 24, 19, 3, 21, 27, 10, 28, 5, 11], rfl⟩
def qj8 : (Nat × Nat) := (0x0, 0)
def qc4 := q8l q9k []
def qq8 : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def qs8 : (Nat → Nat × Nat) := fun _ => (0,0)
def q10u := qfb qxw 0 (qhi q9k 0x0 0x0 0) 9 qs8
def qka := quc qxw q9k 9 qs8
def qex : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qlc := qyx qex
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp9 : qj2 qxw qy2 36 qlc := q7c (by decide +kernel)
def qnc := qer qxw qy2 qlb (q9o qy2 qw1) 0 qka qlc qq8 qj8 q10u
def qjz (token : Nat) : Bool :=
  let s := qpf q9k 9 token
  !qa5 qc4 s.2.1 || qtw qxw qy2 qlb (q9o qy2 qw1) s ||
  q1ek 0 qka qlc qq8 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9y : qma 0 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6c : qma 64 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2j : qma 128 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q51 : qma 192 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4c : qma 256 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3l : qma 320 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q40 : qma 384 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4r : qma 448 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4x : qma 512 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q41 : qma 576 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4f : qma 640 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2v : qma 704 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2x : qma 768 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3a : qma 832 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q53 : qma 896 64 qjz = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3t : qma 960 64 qjz = true := by decide +kernel
theorem q44 : qma 0 1024 qjz = true := (@q5n 0 512 512 qjz (@q5n 0 256 256 qjz (@q5n 0 128 128 qjz (@q5n 0 64 64 qjz q9y q6c) (@q5n 128 64 64 qjz q2j q51)) (@q5n 256 128 128 qjz (@q5n 256 64 64 qjz q4c q3l) (@q5n 384 64 64 qjz q40 q4r))) (@q5n 512 256 256 qjz (@q5n 512 128 128 qjz (@q5n 512 64 64 qjz q4x q41) (@q5n 640 64 64 qjz q4f q2v)) (@q5n 768 128 128 qjz (@q5n 768 64 64 qjz q2x q3a) (@q5n 896 64 64 qjz q53 q3t))))
theorem qod : qc3 qxw qy2 qlb (q9o qy2 qw1) qc4 (q1ek 0 qka qlc qq8 0) q9k 9 = true := q44
theorem qjd : qma 0 0 qnc = true := rfl
theorem qn3 : q1ey qw1 := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qxp) qy3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qnr : q1ex qxw q9k qy2 10 := by
  apply qwp _ _ _ _ qp9 _ _ _ qn3 _ qod qjd
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold q9k; decide +kernel
  · decide +kernel
  · simp only [qw1, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qx4 : Nat := 0xf40f7df7d
abbrev qz2 : Nat := q1ew &&& qx4
abbrev qa3 : List Nat := q75 qx4 q1f4 [0, 1, 2, 3, 6, 8, 9, 10, 11, 5]
def qvr : (Nat × List Nat × Nat × Nat) := (qx4, qa3, 10, qz2)
def qto (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e285f81e75c6da6585d65535124503cd38c2ca2472061440c1080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qps : q1ex qx4 qa3 qz2 10 := by
  apply q3 qto qr5
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def qtq : Nat := 0xf7df40f7d
abbrev qtx : Nat := q1ew &&& qtq
abbrev q95 : List Nat := q75 qtq q1f4 [0, 1, 3, 4, 6, 8, 9, 10, 11, 5]
def q10a : (Nat × List Nat × Nat × Nat) := (qtq, q95, 10, qtx)
def qwy (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8e285f81e75c6d96985d65535124503ce34c2ca2472061440c1080 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql8 : q1ex qtq q95 qtx 10 := by
  apply q3 qwy qnr
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def q108 : Nat := 0xf80fbefbe
abbrev qwk : Nat := q1ew &&& q108
abbrev q9a : List Nat := q75 q108 q1f4 [0, 1, 2, 3, 7, 8, 9, 10, 11, 5]
def qvi : (Nat × List Nat × Nat × Nat) := (q108, q9a, 10, qwk)
def qt9 : List (Nat × List Nat × Nat × Nat) := [q1ag, q12z]
def qlo : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 13, 2, 8, 14, 9, 4, 16, 22, 17, 23, 19, 20, 3, 15, 21, 10, 5, 11, 33, 34, 35, 19], rfl⟩
def qkt : (Nat × Nat) := (0x0, 0)
def qdh := q8l q9a []
def qnf : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def q10f : (Nat → Nat × Nat) := fun _ => (0,0)
def qsq := qfb q108 0 (qhi q9a 0x0 0x0 0) 9 q10f
def qkr := quc q108 q9a 9 q10f
def qgs : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qmc := qyx qgs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp8 : qj2 q108 qwk 36 qmc := q7c (by decide +kernel)
def qq7 := qer q108 qwk qlo (q9o qwk qt9) 0 qkr qmc qnf qkt qsq
def qk2 (token : Nat) : Bool :=
  let s := qpf q9a 9 token
  !qa5 qdh s.2.1 || qtw q108 qwk qlo (q9o qwk qt9) s ||
  q1ek 0 qkr qmc qnf 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q92 : qma 0 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5g : qma 64 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q36 : qma 128 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q37 : qma 192 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4y : qma 256 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q49 : qma 320 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2p : qma 384 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3b : qma 448 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4w : qma 512 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4p : qma 576 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4v : qma 640 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q52 : qma 704 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2u : qma 768 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q31 : qma 832 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3w : qma 896 64 qk2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3y : qma 960 64 qk2 = true := by decide +kernel
theorem q4m : qma 0 1024 qk2 = true := (@q5n 0 512 512 qk2 (@q5n 0 256 256 qk2 (@q5n 0 128 128 qk2 (@q5n 0 64 64 qk2 q92 q5g) (@q5n 128 64 64 qk2 q36 q37)) (@q5n 256 128 128 qk2 (@q5n 256 64 64 qk2 q4y q49) (@q5n 384 64 64 qk2 q2p q3b))) (@q5n 512 256 256 qk2 (@q5n 512 128 128 qk2 (@q5n 512 64 64 qk2 q4w q4p) (@q5n 640 64 64 qk2 q4v q52)) (@q5n 768 128 128 qk2 (@q5n 768 64 64 qk2 q2u q31) (@q5n 896 64 64 qk2 q3w q3y))))
theorem ql4 : qc3 q108 qwk qlo (q9o qwk qt9) qdh (q1ek 0 qkr qmc qnf 0) q9a 9 = true := q4m
theorem qjr : qma 0 0 qq7 = true := rfl
theorem qql : q1ey qt9 := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qth) qx1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq4 : q1ex q108 q9a qwk 10 := by
  apply qwp _ _ _ _ qp8 _ _ _ qql _ ql4 qjr
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold q9a; decide +kernel
  · decide +kernel
  · simp only [qt9, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qrq : Nat := 0xfbef80fbe
abbrev qtc : Nat := q1ew &&& qrq
abbrev q8x : List Nat := q75 qrq q1f4 [0, 1, 3, 4, 7, 8, 9, 10, 11, 5]
def qyc : (Nat × List Nat × Nat × Nat) := (qrq, q8x, 10, qtc)
def qye : List (Nat × List Nat × Nat × Nat) := [q14y, q12r]
def qnl : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 25, 2, 8, 26, 9, 4, 22, 23, 29, 31, 19, 20, 3, 21, 27, 10, 28, 5, 11, 33, 34, 35], rfl⟩
def qkk : (Nat × Nat) := (0x0, 0)
def qb2 := q8l q8x []
def qp0 : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def qwa : (Nat → Nat × Nat) := fun _ => (0,0)
def q10y := qfb qrq 0 (qhi q8x 0x0 0x0 0) 9 qwa
def qjx := quc qrq q8x 9 qwa
def qfr : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qoc := qyx qfr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qpt : qj2 qrq qtc 36 qoc := q7c (by decide +kernel)
def qok := qer qrq qtc qnl (q9o qtc qye) 0 qjx qoc qp0 qkk q10y
def qjg (token : Nat) : Bool :=
  let s := qpf q8x 9 token
  !qa5 qb2 s.2.1 || qtw qrq qtc qnl (q9o qtc qye) s ||
  q1ek 0 qjx qoc qp0 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9t : qma 0 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7w : qma 64 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3z : qma 128 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4d : qma 192 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3n : qma 256 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3u : qma 320 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2l : qma 384 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q45 : qma 448 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3m : qma 512 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q57 : qma 576 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q58 : qma 640 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q30 : qma 704 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q35 : qma 768 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3j : qma 832 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2n : qma 896 64 qjg = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4t : qma 960 64 qjg = true := by decide +kernel
theorem q3o : qma 0 1024 qjg = true := (@q5n 0 512 512 qjg (@q5n 0 256 256 qjg (@q5n 0 128 128 qjg (@q5n 0 64 64 qjg q9t q7w) (@q5n 128 64 64 qjg q3z q4d)) (@q5n 256 128 128 qjg (@q5n 256 64 64 qjg q3n q3u) (@q5n 384 64 64 qjg q2l q45))) (@q5n 512 256 256 qjg (@q5n 512 128 128 qjg (@q5n 512 64 64 qjg q3m q57) (@q5n 640 64 64 qjg q58 q30)) (@q5n 768 128 128 qjg (@q5n 768 64 64 qjg q35 q3j) (@q5n 896 64 64 qjg q2n q4t))))
theorem qpu : qc3 qrq qtc qnl (q9o qtc qye) qb2 (q1ek 0 qjx qoc qp0 0) q8x 9 = true := q3o
theorem qj7 : qma 0 0 qok = true := rfl
theorem qpr : q1ey qye := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qu2) qrr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo7 : q1ex qrq q8x qtc 10 := by
  apply qwp _ _ _ _ qpt _ _ _ qpr _ qpu qj7
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold q8x; decide +kernel
  · decide +kernel
  · simp only [qye, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qzp : Nat := 0xfc0ffffff
abbrev qz6 : Nat := q1ew &&& qzp
abbrev q8w : List Nat := q75 qzp q1f4 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 5]
def qyb : List (Nat × List Nat × Nat × Nat) := [qvr, qvi]
def ql7 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 13, 2, 8, 14, 9, 4, 16, 22, 17, 23, 0, 6, 12, 18, 19, 20, 3, 15, 21, 10, 5, 11], rfl⟩
def qj0 : (Nat × Nat) := (0x0, 0)
def qcn := q8l q8w []
def qpq : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def qr0 : (Nat → Nat × Nat) := fun _ => (0,0)
def qxk := qfb qzp 0 (qhi q8w 0x0 0x0 0) 10 qr0
def qko := quc qzp q8w 10 qr0
def qf0 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qo3 := qyx qf0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmy : qj2 qzp qz6 36 qo3 := q7c (by decide +kernel)
def qmb := qer qzp qz6 ql7 (q9o qz6 qyb) 0 qko qo3 qpq qj0 qxk
def qj6 (token : Nat) : Bool :=
  let s := qpf q8w 10 token
  !qa5 qcn s.2.1 || qtw qzp qz6 ql7 (q9o qz6 qyb) s ||
  q1ek 0 qko qo3 qpq 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9l : qma 0 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6p : qma 64 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2o : qma 128 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3v : qma 192 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q48 : qma 256 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2z : qma 320 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4b : qma 384 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3s : qma 448 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2m : qma 512 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q56 : qma 576 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4z : qma 640 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q59 : qma 704 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2k : qma 768 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3c : qma 832 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2t : qma 896 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3r : qma 960 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2f : qma 1024 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qg : qma 1088 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2e : qma 1152 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qi : qma 1216 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1o : qma 1280 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q21 : qma 1344 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q6 : qma 1408 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1x : qma 1472 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1t : qma 1536 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5 : qma 1600 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qb : qma 1664 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qs : qma 1728 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q28 : qma 1792 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1g : qma 1856 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q16 : qma 1920 64 qj6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q11 : qma 1984 64 qj6 = true := by decide +kernel
theorem q3e : qma 0 2048 qj6 = true := (@q5n 0 1024 1024 qj6 (@q5n 0 512 512 qj6 (@q5n 0 256 256 qj6 (@q5n 0 128 128 qj6 (@q5n 0 64 64 qj6 q9l q6p) (@q5n 128 64 64 qj6 q2o q3v)) (@q5n 256 128 128 qj6 (@q5n 256 64 64 qj6 q48 q2z) (@q5n 384 64 64 qj6 q4b q3s))) (@q5n 512 256 256 qj6 (@q5n 512 128 128 qj6 (@q5n 512 64 64 qj6 q2m q56) (@q5n 640 64 64 qj6 q4z q59)) (@q5n 768 128 128 qj6 (@q5n 768 64 64 qj6 q2k q3c) (@q5n 896 64 64 qj6 q2t q3r)))) (@q5n 1024 512 512 qj6 (@q5n 1024 256 256 qj6 (@q5n 1024 128 128 qj6 (@q5n 1024 64 64 qj6 q2f qg) (@q5n 1152 64 64 qj6 q2e qi)) (@q5n 1280 128 128 qj6 (@q5n 1280 64 64 qj6 q1o q21) (@q5n 1408 64 64 qj6 q6 q1x))) (@q5n 1536 256 256 qj6 (@q5n 1536 128 128 qj6 (@q5n 1536 64 64 qj6 q1t q5) (@q5n 1664 64 64 qj6 qb qs)) (@q5n 1792 128 128 qj6 (@q5n 1792 64 64 qj6 q28 q1g) (@q5n 1920 64 64 qj6 q16 q11)))))
theorem qm7 : qc3 qzp qz6 ql7 (q9o qz6 qyb) qcn (q1ek 0 qko qo3 qpq 0) q8w 10 = true := q3e
theorem qjh : qma 0 0 qmb = true := rfl
theorem qlm : q1ey qyb := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qq4) qps
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qot : q1ex qzp q8w qz6 11 := by
  apply qwp _ _ _ _ qmy _ _ _ qlm _ qm7 qjh
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold q8w; decide +kernel
  · decide +kernel
  · simp only [qyb, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qqp : Nat := 0xffffc0fff
abbrev qur : Nat := q1ew &&& qqp
abbrev q9q : List Nat := q75 qqp q1f4 [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def qz0 : (Nat × List Nat × Nat × Nat) := (qqp, q9q, 11, qur)
def q10l : List (Nat × List Nat × Nat × Nat) := [q10a, qyc]
def qon : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 25, 2, 8, 26, 9, 4, 22, 23, 29, 31, 0, 6, 18, 24, 19, 20, 3, 21, 27, 10, 28, 5], rfl⟩
def qj3 : (Nat × Nat) := (0x0, 0)
def qar := q8l q9q []
def ql5 : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def qyf : (Nat → Nat × Nat) := fun _ => (0,0)
def qzm := qfb qqp 0 (qhi q9q 0x0 0x0 0) 10 qyf
def qkj := quc qqp q9q 10 qyf
def qg4 : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qmf := qyx qg4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qmw : qj2 qqp qur 36 qmf := q7c (by decide +kernel)
def qo1 := qer qqp qur qon (q9o qur q10l) 0 qkj qmf ql5 qj3 qzm
def qje (token : Nat) : Bool :=
  let s := qpf q9q 10 token
  !qa5 qar s.2.1 || qtw qqp qur qon (q9o qur q10l) s ||
  q1ek 0 qkj qmf ql5 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9e : qma 0 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q86 : qma 64 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4a : qma 128 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4u : qma 192 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q42 : qma 256 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q39 : qma 320 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4o : qma 384 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4h : qma 448 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3i : qma 512 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3g : qma 576 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4q : qma 640 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q47 : qma 704 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2s : qma 768 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3d : qma 832 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4k : qma 896 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4j : qma 960 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql : qma 1024 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2g : qma 1088 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q20 : qma 1152 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qw : qma 1216 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q26 : qma 1280 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2i : qma 1344 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q13 : qma 1408 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2d : qma 1472 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq : qma 1536 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1l : qma 1600 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qa : qma 1664 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q17 : qma 1728 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q12 : qma 1792 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qm : qma 1856 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qk : qma 1920 64 qje = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q7 : qma 1984 64 qje = true := by decide +kernel
theorem q34 : qma 0 2048 qje = true := (@q5n 0 1024 1024 qje (@q5n 0 512 512 qje (@q5n 0 256 256 qje (@q5n 0 128 128 qje (@q5n 0 64 64 qje q9e q86) (@q5n 128 64 64 qje q4a q4u)) (@q5n 256 128 128 qje (@q5n 256 64 64 qje q42 q39) (@q5n 384 64 64 qje q4o q4h))) (@q5n 512 256 256 qje (@q5n 512 128 128 qje (@q5n 512 64 64 qje q3i q3g) (@q5n 640 64 64 qje q4q q47)) (@q5n 768 128 128 qje (@q5n 768 64 64 qje q2s q3d) (@q5n 896 64 64 qje q4k q4j)))) (@q5n 1024 512 512 qje (@q5n 1024 256 256 qje (@q5n 1024 128 128 qje (@q5n 1024 64 64 qje ql q2g) (@q5n 1152 64 64 qje q20 qw)) (@q5n 1280 128 128 qje (@q5n 1280 64 64 qje q26 q2i) (@q5n 1408 64 64 qje q13 q2d))) (@q5n 1536 256 256 qje (@q5n 1536 128 128 qje (@q5n 1536 64 64 qje qq q1l) (@q5n 1664 64 64 qje qa q17)) (@q5n 1792 128 128 qje (@q5n 1792 64 64 qje q12 qm) (@q5n 1920 64 64 qje qk q7)))))
theorem qm1 : qc3 qqp qur qon (q9o qur q10l) qar (q1ek 0 qkj qmf ql5 0) q9q 10 = true := q34
theorem qjj : qma 0 0 qo1 = true := rfl
theorem qnd : q1ey q10l := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qo7) ql8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ql6 : q1ex qqp q9q qur 11 := by
  apply qwp _ _ _ _ qmw _ _ _ qnd _ qm1 qjj
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold q9q; decide +kernel
  · decide +kernel
  · simp only [q10l, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def qzs : Nat := 0xfffffffc0
abbrev q106 : Nat := q1ew &&& qzs
abbrev q9f : List Nat := q75 qzs q1f4 [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def qw7 : (Nat × List Nat × Nat × Nat) := (qzs, q9f, 11, q106)
def qwu (i : Fin 36) : Fin 36 := Fin.ofNat 36 (q1dj 0x8a38607de1440c20405975544d24113ce34c28b2481c671d6da658 6 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qq5 : q1ex qzs q9f q106 11 := by
  apply q3 qwu qot
  · decide +kernel
  · decide +kernel
  · exact q5o (by decide +kernel)
def qt1 : Nat := 0xfffffffff
abbrev qsz : Nat := q1ew &&& qt1
abbrev qa9 : List Nat := q75 qt1 q1f4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 5]
def qws : List (Nat × List Nat × Nat × Nat) := [qz0, qw7]
def qog : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 7, 13, 25, 2, 8, 14, 26, 9, 4, 16, 22, 0, 6, 12, 18, 24, 19, 20, 3, 15, 21, 27, 10], rfl⟩
def qjf : (Nat × Nat) := (0x0, 0)
def qcu := q8l qa9 []
def qmo : (Nat → Nat → Option (Nat × Nat)) :=
  qac 0x0 0x0 2 1 1 1 1 1
def qw9 : (Nat → Nat × Nat) := fun _ => (0,0)
def qzk := qfb qt1 0 (qhi qa9 0x0 0x0 0) 11 qw9
def qj4 := quc qt1 qa9 11 qw9
def qfc : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 36 → Fin 36) × (Fin 36 → Fin 36))) := []
def qnj := qyx qfc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qm3 : qj2 qt1 qsz 36 qnj := q7c (by decide +kernel)
def qoj := qer qt1 qsz qog (q9o qsz qws) 0 qj4 qnj qmo qjf qzk
def qkm (token : Nat) : Bool :=
  let s := qpf qa9 11 token
  !qa5 qcu s.2.1 || qtw qt1 qsz qog (q9o qsz qws) s ||
  q1ek 0 qj4 qnj qmo 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8y : qma 0 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q5w : qma 64 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3h : qma 128 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3q : qma 192 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q50 : qma 256 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4g : qma 320 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2r : qma 384 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3x : qma 448 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3f : qma 512 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q3k : qma 576 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q54 : qma 640 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4l : qma 704 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2w : qma 768 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q46 : qma 832 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2y : qma 896 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q33 : qma 960 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qe : qma 1024 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1j : qma 1088 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qt : qma 1152 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q10 : qma 1216 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qd : qma 1280 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q23 : qma 1344 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q22 : qma 1408 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q25 : qma 1472 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qo : qma 1536 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1p : qma 1600 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1s : qma 1664 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qj : qma 1728 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1b : qma 1792 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qv : qma 1856 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2a : qma 1920 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr : qma 1984 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1m : qma 2048 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qc : qma 2112 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q18 : qma 2176 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1z : qma 2240 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qn : qma 2304 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1i : qma 2368 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1a : qma 2432 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1k : qma 2496 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qp : qma 2560 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q24 : qma 2624 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2b : qma 2688 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1n : qma 2752 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q8 : qma 2816 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1y : qma 2880 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qz : qma 2944 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q15 : qma 3008 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qf : qma 3072 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2c : qma 3136 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1f : qma 3200 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1e : qma 3264 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q9 : qma 3328 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qy : qma 3392 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1w : qma 3456 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1r : qma 3520 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q2h : qma 3584 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q29 : qma 3648 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qh : qma 3712 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q27 : qma 3776 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qu : qma 3840 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q14 : qma 3904 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1d : qma 3968 64 qkm = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q1c : qma 4032 64 qkm = true := by decide +kernel
theorem q4s : qma 0 4096 qkm = true := (@q5n 0 2048 2048 qkm (@q5n 0 1024 1024 qkm (@q5n 0 512 512 qkm (@q5n 0 256 256 qkm (@q5n 0 128 128 qkm (@q5n 0 64 64 qkm q8y q5w) (@q5n 128 64 64 qkm q3h q3q)) (@q5n 256 128 128 qkm (@q5n 256 64 64 qkm q50 q4g) (@q5n 384 64 64 qkm q2r q3x))) (@q5n 512 256 256 qkm (@q5n 512 128 128 qkm (@q5n 512 64 64 qkm q3f q3k) (@q5n 640 64 64 qkm q54 q4l)) (@q5n 768 128 128 qkm (@q5n 768 64 64 qkm q2w q46) (@q5n 896 64 64 qkm q2y q33)))) (@q5n 1024 512 512 qkm (@q5n 1024 256 256 qkm (@q5n 1024 128 128 qkm (@q5n 1024 64 64 qkm qe q1j) (@q5n 1152 64 64 qkm qt q10)) (@q5n 1280 128 128 qkm (@q5n 1280 64 64 qkm qd q23) (@q5n 1408 64 64 qkm q22 q25))) (@q5n 1536 256 256 qkm (@q5n 1536 128 128 qkm (@q5n 1536 64 64 qkm qo q1p) (@q5n 1664 64 64 qkm q1s qj)) (@q5n 1792 128 128 qkm (@q5n 1792 64 64 qkm q1b qv) (@q5n 1920 64 64 qkm q2a qr))))) (@q5n 2048 1024 1024 qkm (@q5n 2048 512 512 qkm (@q5n 2048 256 256 qkm (@q5n 2048 128 128 qkm (@q5n 2048 64 64 qkm q1m qc) (@q5n 2176 64 64 qkm q18 q1z)) (@q5n 2304 128 128 qkm (@q5n 2304 64 64 qkm qn q1i) (@q5n 2432 64 64 qkm q1a q1k))) (@q5n 2560 256 256 qkm (@q5n 2560 128 128 qkm (@q5n 2560 64 64 qkm qp q24) (@q5n 2688 64 64 qkm q2b q1n)) (@q5n 2816 128 128 qkm (@q5n 2816 64 64 qkm q8 q1y) (@q5n 2944 64 64 qkm qz q15)))) (@q5n 3072 512 512 qkm (@q5n 3072 256 256 qkm (@q5n 3072 128 128 qkm (@q5n 3072 64 64 qkm qf q2c) (@q5n 3200 64 64 qkm q1f q1e)) (@q5n 3328 128 128 qkm (@q5n 3328 64 64 qkm q9 qy) (@q5n 3456 64 64 qkm q1w q1r))) (@q5n 3584 256 256 qkm (@q5n 3584 128 128 qkm (@q5n 3584 64 64 qkm q2h q29) (@q5n 3712 64 64 qkm qh q27)) (@q5n 3840 128 128 qkm (@q5n 3840 64 64 qkm qu q14) (@q5n 3968 64 64 qkm q1d q1c))))))
theorem qoe : qc3 qt1 qsz qog (q9o qsz qws) qcu (q1ek 0 qj4 qnj qmo 0) qa9 11 = true := q4s
theorem qki : qma 0 0 qoj = true := rfl
theorem qn5 : q1ey qws := qic (qic (show q1ey [] from fun _ h => False.elim (List.not_mem_nil h)) qq5) ql6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qln : q1ex qt1 qa9 qsz 12 := by
  apply qwp _ _ _ _ qm3 _ _ _ qn5 _ qoe qki
  · unfold q1e7; decide +kernel
  · unfold q1e7; decide +kernel
  · unfold qjn; decide +kernel
  · exact qfz (by decide +kernel)
  · exact q2 (by decide +kernel)
  · unfold qa9; decide +kernel
  · decide +kernel
  · simp only [qws, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def q9m : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [10, 16]⟩, ⟨.and, [11, 14]⟩, ⟨.not, [3]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [13, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [18, 22]⟩], 23⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qjb : PEqualNP.MetaComplexity.FanInTwo q9m := by
  intro g hg
  simp only [q9m, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem q4n : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 q9m := by
  have h : ∀ j : Fin q9m.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt q9m j.val).inputs, i < 12 + j.val := by
    decide
  intro j hj
  exact h ⟨j, hj⟩
end PEqualNP.Outside.V_meta_125188__k12_aux
open PEqualNP.Outside.V_meta_125188__k12_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125188__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7092790166 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7092790166 (6 * i.val + j.val)) C →
  12 ≤ C.size) := by
  constructor
  · refine ⟨q9m, qjb, q4n, by decide, ?_⟩
    decide +kernel
  · intro C hfan _ hrep
    by_contra hlt
    have hle : C.size ≤ 11 := Nat.le_of_lt_succ (Nat.lt_of_not_le hlt)
    let raw : List (BitVec (6 * 6)) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
    let target : BitVec (6 * 6) := 0x1a6c36396
    let stock : List Nat := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820, 0xfc0000000]
    have checked : q1ex (qzw (6 * 6)) stock target.toNat 12 :=
      qkx (by decide +kernel) (by decide +kernel) (by decide +kernel) qln
    have root := q1q (raw := raw.map BitVec.toNat) (by decide +kernel) checked
    exact qfy raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel)
      ⟨C, hfan, hle, hrep⟩
