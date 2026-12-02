import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128120__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)

def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)

def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'


def w0 : Nat := 0xc0c0c0c

def w1 : Nat := 0xf000f00

def w2 : Nat := 0xf0f0000

def w3 : Nat := 0x33003300

def w4 : Nat := 0x33330000

def w5 : Nat := 0xcccccccc

def w6 : Nat := 0xfcfcfcfc

def w7 : Nat := 0xff000000

def w8 : Nat := 0xff00ff00

def w9 : Nat := 0xff30ff30

def w10 : Nat := 0xffccffcc

def w11 : Nat := 0xfff0f0f0

def w12 : Nat := 0xfff0fff0

def w13 : Nat := 0xffff0000

def w14 : Nat := 0xc0c0c0c0c0c

def w15 : Nat := 0xf000f000f00

def w16 : Nat := 0xeeeeeeeeeeee

def w17 : Nat := 0xff00ff00ff00

def w18 : Nat := 0xff330000ff30

def w19 : Nat := 0xfff0fff0fff0

def w20 : Nat := 0xa000a000a000a

def w21 : Nat := 0xaa00aa00aa00aa

def w22 : Nat := 0xcc00cc00cc00cc

def w23 : Nat := 0xccffff00000000

def w24 : Nat := 0xfc00fc00fc00fc

def w25 : Nat := 0xff000000ff0000

def w26 : Nat := 0xff00f000f000f0

def w27 : Nat := 0xff00ff00000000

def w28 : Nat := 0xff00ff00f000f0

def w29 : Nat := 0xff00ff0ff00ff0

def w30 : Nat := 0xffffff00cccccc

def w31 : Nat := 0xffffff00f0f0f0

def w32 : Nat := 0x300030003000300

def w33 : Nat := 0x303000003030000

def w34 : Nat := 0xa0a0a0a0a0a0a0a

def w35 : Nat := 0xaaa0aaa0aaa0aaa

def w36 : Nat := 0xc0c0c0c0c0c0c0c

def w37 : Nat := 0xf0000000f000000

def w38 : Nat := 0xf000f000f000f00

def w39 : Nat := 0xf030f030f000f00

def w40 : Nat := 0xf0c0f0c0f0c0f0c

def w41 : Nat := 0xf0f00000f0f0000

def w42 : Nat := 0xf0f0f0f00000000

def w43 : Nat := 0xf0f0f0f000c000c

def w44 : Nat := 0xf0f0f0f000f0000

def w45 : Nat := 0xf0f0f0f0c000c00

def w46 : Nat := 0xf0f0f0f0c0c0000

def w47 : Nat := 0xf0f0f0f0c0c0c0c

def w48 : Nat := 0xf0f0f0f0f000000

def w49 : Nat := 0xf0f0f0f0f000f00

def w50 : Nat := 0xfcf0fcf00cc00cc

def w51 : Nat := 0x2222222222222222

def w52 : Nat := 0x2a2a2a2a2a2a2a2a

def w53 : Nat := 0x3030303030303030

def w54 : Nat := 0x3232323232323232

def w55 : Nat := 0x3300000033000000

def w56 : Nat := 0x3300330033003300

def w57 : Nat := 0x3330303033303030

def w58 : Nat := 0x3333000033330000

def w59 : Nat := 0x333300003f3f0000

def w60 : Nat := 0x33330000ff33ff00

def w61 : Nat := 0x33330000ffff0000

def w62 : Nat := 0x3333333300000000

def w63 : Nat := 0x3333333330303030

def w64 : Nat := 0x3333333333303330

def w65 : Nat := 0x333333333c3c3c3c

def w66 : Nat := 0x333333333f3f3030

def w67 : Nat := 0x33ff000033ff0000

def w68 : Nat := 0x33ff00003fff0000

def w69 : Nat := 0x33ff30f030f030f0

def w70 : Nat := 0x33ff33ff30f030f0

def w71 : Nat := 0x4444444444444444

def w72 : Nat := 0x44cc44cc44cc44cc

def w73 : Nat := 0x4c4c4c4c4c4c4c4c

def w74 : Nat := 0x5050505050505050

def w75 : Nat := 0x50505050dcdcdcdc

def w76 : Nat := 0x50dc50dc50dc50dc

def w77 : Nat := 0x50f050f050f050f0

def w78 : Nat := 0x5454545450505050

def w79 : Nat := 0x5454545454545454

def w80 : Nat := 0x5500550055005500

def w81 : Nat := 0x5550555055505550

def w82 : Nat := 0x5555505050505050

def w83 : Nat := 0x5555555550505050

def w84 : Nat := 0x5f005f005f005f00

def w85 : Nat := 0x5f5f5f5f50505050

def w86 : Nat := 0x8888888888888888

def w87 : Nat := 0x88aa88aa88aa88aa

def w88 : Nat := 0xa000a000a000a000

def w89 : Nat := 0xa0a0a0a0a0a0a0a0

def w90 : Nat := 0xa0a0a0a0acacacac

def w91 : Nat := 0xa0a0a0a0afa0afa0

def w92 : Nat := 0xa0a0a0a0ecececec

def w93 : Nat := 0xa0aaa0aaa0aaa0aa

def w94 : Nat := 0xa0f0a0f0a0f0a0f0

def w95 : Nat := 0xa2a2a2a2a2a2a2a2

def w96 : Nat := 0xa8a8a8a8a0a0a0a0

def w97 : Nat := 0xa8a8a8a8a8a8a8a8

def w98 : Nat := 0xaa00aa00aa00aa00

def w99 : Nat := 0xaa88aa88aa88aa88

def w100 : Nat := 0xaaa0aaa0aaa0aaa0

def w101 : Nat := 0xaaaaaaaaaaaaaaaa

def w102 : Nat := 0xb0b0b0b0b0b0b0b0

def w103 : Nat := 0xba30ba30ba30ba30

def w104 : Nat := 0xc0c0c0c0c0c0c0c0

def w105 : Nat := 0xcc00cc00c000c000

def w106 : Nat := 0xcc00cc00cc00cc00

def w107 : Nat := 0xcc00cc00cf00cf00

def w108 : Nat := 0xcc00cc00ff00ff00

def w109 : Nat := 0xcc00ff00cc00ff00

def w110 : Nat := 0xcccc0000cccc0000

def w111 : Nat := 0xccccc0c0c0c0c0c0

def w112 : Nat := 0xccccccc0ccc0ccc0

def w113 : Nat := 0xcccccccc00000000

def w114 : Nat := 0xccccccccc0c0c0c0

def w115 : Nat := 0xccccccccc0c0cccc

def w116 : Nat := 0xccccccccc0ccc0cc

def w117 : Nat := 0xccccccccccc0ccc0

def w118 : Nat := 0xcccccccccccccccc

def w119 : Nat := 0xcccccccccfc0cfc0

def w120 : Nat := 0xcccccccccfcccfcc

def w121 : Nat := 0xcccccccccfcfcccc

def w122 : Nat := 0xccccccccffccffcc

def w123 : Nat := 0xccccffffc0c0f0f0

def w124 : Nat := 0xcf00cc00cf00cc00

def w125 : Nat := 0xcf0fcf0fcc00cc00

def w126 : Nat := 0xcfcccccccfcccccc

def w127 : Nat := 0xcfcccfcccfcccfcc

def w128 : Nat := 0xcfcfcccccfcfcccc

def w129 : Nat := 0xcfcfcfcfcccccccc

def w130 : Nat := 0xdc50dc50dc50dc50

def w131 : Nat := 0xdcdc5050dcdc5050

def w132 : Nat := 0xdcdcdcdc50505050

def w133 : Nat := 0xdcdcdcdcdcdcdcdc

def w134 : Nat := 0xe0e0e0e0e0e0e0e0

def w135 : Nat := 0xeac0eac0eac0eac0

def w136 : Nat := 0xeaeaeaeaeaeaeaea

def w137 : Nat := 0xeca0eca0eca0eca0

def w138 : Nat := 0xececececa0a0a0a0

def w139 : Nat := 0xecececece0e0e0e0

def w140 : Nat := 0xecececececececec

def w141 : Nat := 0xeecceecceecceecc

def w142 : Nat := 0xeeeee0e0e0e0e0e0

def w143 : Nat := 0xeeeeeeeeeeeeeeee

def w144 : Nat := 0xf000f000f000f000

def w145 : Nat := 0xf000f000ff00ff00

def w146 : Nat := 0xf000ff00f000ff00

def w147 : Nat := 0xf0f0f0f0f0f0f0f0

def w148 : Nat := 0xf0f0f0f0fcfcfcfc

def w149 : Nat := 0xf0f0f0f0fff0f0f0

def w150 : Nat := 0xf0f0f0f0fff0fff0

def w151 : Nat := 0xf0f0fff0fff0fff0

def w152 : Nat := 0xf0faf0faf0faf0fa

def w153 : Nat := 0xf0fcf0fcf0fcf0fc

def w154 : Nat := 0xf0ff0000f0ff0000

def w155 : Nat := 0xf0fff0f0f0fff0f0

def w156 : Nat := 0xf0fff0fff0f0f0f0

def w157 : Nat := 0xf2f2f2f2f2f2f2f2

def w158 : Nat := 0xf3f0f3f0f3f0f3f0

def w159 : Nat := 0xf3f30000f3f30000

def w160 : Nat := 0xf3f3f0f0f3f3f0f0

def w161 : Nat := 0xf3f3f3f3f0f0f0f0

def w162 : Nat := 0xf3fff0f0f3fff0f0

def w163 : Nat := 0xf500f500f500f500

def w164 : Nat := 0xf5f0f5f0f5f0f5f0

def w165 : Nat := 0xf8f8f8f8f8f8f8f8

def w166 : Nat := 0xfaf0faf0faf0faf0

def w167 : Nat := 0xfafafafafafafafa

def w168 : Nat := 0xfc00fc00fc00fc00

def w169 : Nat := 0xfcf0fcf0fcf0fcf0

def w170 : Nat := 0xfcf0fcf0fff0fff0

def w171 : Nat := 0xfcf0fff0fcf0fff0

def w172 : Nat := 0xfcfc0000fcfc0000

def w173 : Nat := 0xfcfcf0f0fcfcf0f0

def w174 : Nat := 0xfcfcfcfcf0f0f0f0

def w175 : Nat := 0xfcfcfcfcfcfcfcfc

def w176 : Nat := 0xff000000ff000000

def w177 : Nat := 0xff00f000f000f000

def w178 : Nat := 0xff00ff0000000000

def w179 : Nat := 0xff00ff00cc00cc00

def w180 : Nat := 0xff00ff00f000f000

def w181 : Nat := 0xff00ff00f000ff00

def w182 : Nat := 0xff00ff00fc00fc00

def w183 : Nat := 0xff00ff00ff00ff00

def w184 : Nat := 0xff00fffff000f0f0

def w185 : Nat := 0xff0aff0aff0aff0a

def w186 : Nat := 0xff22ff22ff22ff22

def w187 : Nat := 0xff330000ff300000

def w188 : Nat := 0xff330000ff330000

def w189 : Nat := 0xff33f030f030f030

def w190 : Nat := 0xff33ff33f030f030

def w191 : Nat := 0xff33ff33ff00ff00

def w192 : Nat := 0xff33ff33ff30ff30

def w193 : Nat := 0xffcc0000ffcc0000

def w194 : Nat := 0xffccccccffcccccc

def w195 : Nat := 0xffccffcccccccccc

def w196 : Nat := 0xffccffccf0c0f0c0

def w197 : Nat := 0xffccffccffccffcc

def w198 : Nat := 0xfff00000fff00000

def w199 : Nat := 0xfff0f0f0fff0f0f0

def w200 : Nat := 0xfff0fff0f0f0f0f0

def w201 : Nat := 0xfff0fff0fcf0fcf0

def w202 : Nat := 0xfff0fff0fff0fff0

def w203 : Nat := 0xfff3f0f0fff3f0f0

def w204 : Nat := 0xffff000000000000

def w205 : Nat := 0xffff000000ff0000

def w206 : Nat := 0xffff00000f000000

def w207 : Nat := 0xffff000033330000

def w208 : Nat := 0xffff0000cccc0000

def w209 : Nat := 0xffff0000cf000000

def w210 : Nat := 0xffff0000f0f00000

def w211 : Nat := 0xffff0000ff000000

def w212 : Nat := 0xffff0000fff00000

def w213 : Nat := 0xffff0000ffff0000

def w214 : Nat := 0xffff00cc00cc00cc

def w215 : Nat := 0xffff505050505050

def w216 : Nat := 0xffffcc00cc00cc00

def w217 : Nat := 0xffffccccc0c0c0c0

def w218 : Nat := 0xffffcccccccccccc

def w219 : Nat := 0xffffccccffffc0c0

def w220 : Nat := 0xffffecece0e0e0e0

def w221 : Nat := 0xfffff0f0f0f0f0f0

def w222 : Nat := 0xfffff0f0f0fff0f0

def w223 : Nat := 0xfffff0f0f3f3f0f0

def w224 : Nat := 0xfffff0f0fff0f0f0

def w225 : Nat := 0xfffffff0fff0fff0

def w226 : Nat := 0xffffffff00000000

def w227 : Nat := 0xffffffff00cc00cc

def w228 : Nat := 0xffffffff00ff0000

def w229 : Nat := 0xffffffff0c0c0c0c

def w230 : Nat := 0xffffffff0f000000

def w231 : Nat := 0xffffffff0f000f00

def w232 : Nat := 0xffffffff0f0f0000

def w233 : Nat := 0xffffffff33330000

def w234 : Nat := 0xffffffff33ff0000

def w235 : Nat := 0xffffffffcc00cc00

def w236 : Nat := 0xffffffffcc00ff00

def w237 : Nat := 0xffffffffcccc0000

def w238 : Nat := 0xffffffffcccccccc

def w239 : Nat := 0xffffffffcf00cf00

def w240 : Nat := 0xfffffffff000ff00

def w241 : Nat := 0xfffffffff0f0f0f0

def w242 : Nat := 0xfffffffff0fcf0fc

def w243 : Nat := 0xfffffffff0ff0000

def w244 : Nat := 0xfffffffff0fff0f0

def w245 : Nat := 0xfffffffff3f30000

def w246 : Nat := 0xfffffffff3f3f0f0

def w247 : Nat := 0xfffffffffc00fc00

def w248 : Nat := 0xfffffffffcf0fcf0

def w249 : Nat := 0xfffffffffcfcfcfc

def w250 : Nat := 0xffffffffff000000

def w251 : Nat := 0xffffffffff00ff00

def w252 : Nat := 0xffffffffff330000

def w253 : Nat := 0xfffffffffff00000

def w254 : Nat := 0xfffffffffff0f0f0

def w255 : Nat := 0xfffffffffff0fff0

def n7_T : Nat := 0x1e1e1e1e1e1e1e1e
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,16]
def n7_QM : List Nat := [1,32,64,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d1_0 : List (List Nat) := [[w143,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l1_0 : LevelN true n7_T 1 n7_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n7_cfg (LevelN_nil true n7_T 0) rfl rfl (by decide +kernel)
def n7_d1 : List (List Nat) := n7_d1_0
theorem n7_l1 : LevelN true n7_T 1 n7_d1 := n7_l1_0
def n7_x1 := toC16 n7_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len1 : 1 = n7_d1.length := by decide +kernel
def n7_d2_0 : List (List Nat) := [[w101,w143,w147],[w143,w147],[w51,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 :=
  levelStep_fast (nl := 1) (nx := n7_x1) (hintWords 2 64 [0]) n7_cfg n7_l1 n7_len1 rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 3 = n7_d2.length := by decide +kernel
def n7_d3_0 : List (List Nat) := [[w101,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 :=
  levelStep_fast (nl := 3) (nx := n7_x2) (hintWords 8 21 [0x5458]) n7_cfg n7_l2 n7_len2 rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)

def n8_T : Nat := 0x2c2c2c2c2c2c2c2c
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,32]
def n8_QM : List Nat := [1,2,16,64,0x80]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 31 3 5 32 0x421 0x7fff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d1_0 : List (List Nat) := [[w118,w134],[w133,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l1_0 : LevelN true n8_T 1 n8_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n8_cfg (LevelN_nil true n8_T 0) rfl rfl (by decide +kernel)
def n8_d1 : List (List Nat) := n8_d1_0
theorem n8_l1 : LevelN true n8_T 1 n8_d1 := n8_l1_0
def n8_x1 := toC16 n8_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len1 : 2 = n8_d1.length := by decide +kernel
def n8_d2_0 : List (List Nat) := [[w118,w143,w147],[w51,w118,w147],[w89,w118,w147],[w74,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 :=
  levelStep_fast (nl := 2) (nx := n8_x1) (hintWords 2 64 [2]) n8_cfg n8_l1 n8_len1 rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 4 = n8_d2.length := by decide +kernel
def n8_d3_0 : List (List Nat) := [[w101,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 :=
  levelStep_fast (nl := 4) (nx := n8_x2) (hintWords 4 32 [0xe4]) n8_cfg n8_l2 n8_len2 rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0xacacacacacacacac
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,8,32,0x80]
def n9_QM : List Nat := [1,2,16,64]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 15 4 4 16 0x1111 0xffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d2_0 : List (List Nat) := [[w101,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 1) rfl rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 1 = n9_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 3 :=
  lowSearch n9_B n9_l2 (by decide +kernel)

def n10_T : Nat := 0x6e6e6e6e6e6e6e6e
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,32,64]
def n10_QM : List Nat := [1,16,0x80]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 7 5 3 8 0x1249 0x7fff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d1_0 : List (List Nat) := [[w95,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l1_0 : LevelN true n10_T 1 n10_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n10_cfg (LevelN_nil true n10_T 0) rfl rfl (by decide +kernel)
def n10_d1 : List (List Nat) := n10_d1_0
theorem n10_l1 : LevelN true n10_T 1 n10_d1 := n10_l1_0
def n10_x1 := toC16 n10_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len1 : 1 = n10_d1.length := by decide +kernel
def n10_d2_0 : List (List Nat) := [[w89,w101,w118],[w34,w101,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2_0 : LevelN true n10_T 2 n10_d2_0 :=
  levelStep_fast (nl := 1) (nx := n10_x1) (hintWords 2 64 [1]) n10_cfg n10_l1 n10_len1 rfl (by decide +kernel)
def n10_d2 : List (List Nat) := n10_d2_0
theorem n10_l2 : LevelN true n10_T 2 n10_d2 := n10_l2_0
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 2 = n10_d2.length := by decide +kernel
def n10_d3_0 : List (List Nat) := [[w101,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 :=
  levelStep_fast (nl := 2) (nx := n10_x2) (hintWords 4 32 [0xe4]) n10_cfg n10_l2 n10_len2 rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 :=
  lowSearch n10_B n10_l3 (by decide +kernel)

def n12_T : Nat := 0x7ac07ac07ac07ac
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n12_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s1 : SliceProp true n12_R n12_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n12_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s2 : SliceProp true n12_R n12_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n12_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s3 : SliceProp true n12_R n12_T (0xf0f,4,[1,3,0],false) :=
  mkSlice (w := 0) n12_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s4 : SliceProp true n12_R n12_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n12_B n9_B n9_L (by decide +kernel)
def n12_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,3,[3,2,0],true),(0xf0f,4,[1,3,0],false),(0xff,3,[0,1,2],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n12_s0
  · exact n12_s1
  · exact n12_s2
  · exact n12_s3
  · exact n12_s4
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(4,[]),(1,[]),(3,[(0,1,2)]),(1,[(2,0,1)]),(0,[(1,0,1)]),(3,[(0,0,2)]),(1,[(0,0,2)]),(3,[(2,0,2)]),(0,[(2,0,1)]),(3,[(2,1,2)])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [4,8,32,0x80,0x100,0x200,0x400]
def n12_QM : List Nat := [1,2,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 13 13 511 7 9 512 0x40201008040201 0x7fffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d3_0 : List (List Nat) := [[w101,w166,w175,w183],[w101,w152,w175,w183],[w97,w165,w175,w183],[w24,w97,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [7]) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 4 = n12_d3.length := by decide +kernel
def n12_d4_0 : List (List Nat) := [[w101,w118,w147,w157,w183],[w101,w118,w147,w183,w186],[w101,w118,w147,w183,w185],[w20,w101,w118,w147,w183],[w21,w34,w118,w147,w183],[w101,w118,w147,w166,w183],[w98,w101,w147,w175,w183],[w36,w98,w101,w147,w183],[w98,w101,w118,w147,w197],[w98,w101,w118,w147,w202],[w101,w118,w147,w152,w183],[w21,w101,w147,w175,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 :=
  levelStep_fast (nl := 4) (nx := n12_x3) (hintWords 16 16 [0x71ee251dd53510]) n12_cfg n12_l3 n12_len3 rfl (by decide +kernel)
def n12_d4_1 : List (List Nat) := [[w21,w36,w101,w147,w183],[w21,w101,w118,w147,w197],[w21,w56,w101,w118,w147],[w21,w101,w118,w147,w202],[w21,w38,w101,w118,w147],[w97,w101,w118,w147,w183],[w97,w118,w147,w183],[w24,w101,w118,w147,w183],[w97,w101,w147,w175,w183],[w97,w147,w175,w183],[w79,w147,w175,w183],[w101,w147,w168,w175,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_1 : LevelN true n12_T 4 n12_d4_1 :=
  levelStep_fast (nl := 4) (nx := n12_x3) (hintWords 32 12 [0x424e041ce0088c2,0x43ce8384e048100,0x39c073aa0002007,10]) n12_cfg n12_l3 n12_len3 rfl (by decide +kernel)
def n12_d4_2 : List (List Nat) := [[w24,w101,w147,w175,w183],[w99,w101,w118,w147,w183],[w40,w101,w118,w147,w183],[w87,w101,w118,w147,w183],[w87,w118,w147,w183],[w101,w118,w147,w158,w183],[w100,w101,w118,w147,w183],[w100,w118,w147,w183,w202],[w100,w118,w147,w183],[w81,w118,w147,w183,w202],[w93,w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_2 : LevelN true n12_T 4 n12_d4_2 :=
  levelStep_fast (nl := 4) (nx := n12_x3) (hintWords 32 12 [0x2958100c0600030,5]) n12_cfg n12_l3 n12_len3 rfl (by decide +kernel)
def n12_d4 : List (List Nat) := (n12_d4_0 ++ (n12_d4_1 ++ n12_d4_2))
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := (LevelN_append n12_l4_0 (LevelN_append n12_l4_1 n12_l4_2))
def n12_x4 := toC16 n12_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len4 : 35 = n12_d4.length := by decide +kernel
def n12_d5_0 : List (List Nat) := [[w51,w101,w118,w147,w183],[w34,w101,w118,w147,w183],[w98,w101,w118,w147,w183],[w21,w101,w118,w147,w183],[w101,w118,w147,w175,w183],[w101,w147,w175,w183],[w36,w101,w147,w183],[w101,w118,w147,w183,w197],[w56,w101,w118,w147,w183],[w101,w118,w147,w183,w202],[w38,w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l5_0 : LevelN true n12_T 5 n12_d5_0 :=
  levelStep_fast (nl := 35) (nx := n12_x4) (hintWords 64 10 [0x380040340000080,0x1001000020000c0,0x3c3042100004041,0x414420410810d0,0x43483100003083,0x5130c30c21450c3,0x1000040c30d60d5,0x4420860820505c1,0x75c6da6580c2083,0x1f01e0471c0004,0x4040040080080,0x3001004004000,0x8a1041047041020,0x411d81d38c7000,0x100940901041044,0x1041040440442cb,0x412d92d4041041,0x80026695004041,0x10000000c0100,0x820000049c0,0xc0040a80000a68,0x7160c00001006c3,0x410ae0900adb2b,0xc30c10c1004004,0x100003bc3083041,0xc30417430c3043,0xc1]) n12_cfg n12_l4 n12_len4 rfl (by decide +kernel)
def n12_d5 : List (List Nat) := n12_d5_0
theorem n12_l5 : LevelN true n12_T 5 n12_d5 := n12_l5_0
def n12_x5 := toC16 n12_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len5 : 11 = n12_d5.length := by decide +kernel
def n12_d6_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l6_0 : LevelN true n12_T 6 n12_d6_0 :=
  levelStep_fast (nl := 11) (nx := n12_x5) (hintWords 32 12 [0x1404f0b84113444,0xb06a4a103324a21,0x2e1]) n12_cfg n12_l5 n12_len5 rfl (by decide +kernel)
def n12_d6 : List (List Nat) := n12_d6_0
theorem n12_l6 : LevelN true n12_T 6 n12_d6 := n12_l6_0
def n12_x6 := toC16 n12_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len6 : 1 = n12_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 7 :=
  lowSearch n12_B n12_l6 (by decide +kernel)

def n14_T : Nat := 0x1a1a1a1a1a1a1a1a
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,16]
def n14_QM : List Nat := [1,4,32,64,0x80]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 31 3 5 32 0x421 0x7fff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d1_0 : List (List Nat) := [[w101,w102],[w136,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1_0 : LevelN true n14_T 1 n14_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_d1 : List (List Nat) := n14_d1_0
theorem n14_l1 : LevelN true n14_T 1 n14_d1 := n14_l1_0
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 2 = n14_d1.length := by decide +kernel
def n14_d2_0 : List (List Nat) := [[w101,w143,w147],[w71,w101,w147],[w101,w104,w147],[w53,w101,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2_0 : LevelN true n14_T 2 n14_d2_0 :=
  levelStep_fast (nl := 2) (nx := n14_x1) (hintWords 2 64 [2]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_d2 : List (List Nat) := n14_d2_0
theorem n14_l2 : LevelN true n14_T 2 n14_d2 := n14_l2_0
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 4 = n14_d2.length := by decide +kernel
def n14_d3_0 : List (List Nat) := [[w101,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 4) (nx := n14_x2) (hintWords 4 32 [0xe4]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)

def n15_T : Nat := 0x1ad01ad01ad01ad0
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n15_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0x3333,4,[3,2,0],false) :=
  mkSlice (w := 0) n15_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s2 : SliceProp true n15_R n15_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n15_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s3 : SliceProp true n15_R n15_T (0xf0f0,3,[3,0,1],true) :=
  mkSlice (w := 4) n15_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s4 : SliceProp true n15_R n15_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n15_B n14_B n14_L (by decide +kernel)
def n15_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0x3333,4,[3,2,0],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[3,0,1],true),(0xff00,4,[0,1,2],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n15_s0
  · exact n15_s1
  · exact n15_s2
  · exact n15_s3
  · exact n15_s4
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(4,[]),(1,[]),(2,[]),(2,[(2,0,1)]),(4,[(3,0,1)]),(4,[(1,0,1)]),(2,[(0,0,2)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(4,[(0,1,2)]),(0,[(3,0,2)]),(4,[(3,1,2)]),(1,[(2,0,1)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[4,6,7,9,11,12],[0,1,2,3,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [16,64,0x80,0x200,0x800,0x1000]
def n15_QM : List Nat := [1,2,4,8,32,0x100,0x400,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 15 15 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d3_0 : List (List Nat) := [[w101,w135,w147,w183],[w101,w103,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 2 = n15_d3.length := by decide +kernel
def n15_d4_0 : List (List Nat) := [[w88,w101,w118,w147,w183],[w84,w101,w118,w147,w183],[w89,w98,w118,w147,w183],[w89,w101,w104,w147,w183],[w53,w89,w101,w147,w183],[w101,w118,w147,w163,w183],[w98,w101,w141,w147,w183],[w72,w98,w101,w147,w183],[w77,w101,w118,w147,w183],[w98,w101,w104,w147,w183],[w53,w98,w101,w147,w183],[w98,w101,w118,w144,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 :=
  levelStep_fast (nl := 2) (nx := n15_x3) (hintWords 32 12 [0x12037906730064]) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_d4_1 : List (List Nat) := [[w101,w104,w144,w147,w183],[w53,w101,w144,w147,w183],[w35,w101,w118,w147,w183],[w93,w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_1 : LevelN true n15_T 4 n15_d4_1 :=
  levelStep_fast (nl := 2) (nx := n15_x3) (hintWords 2 64 []) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_d4 : List (List Nat) := (n15_d4_0 ++ n15_d4_1)
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := (LevelN_append n15_l4_0 n15_l4_1)
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 16 = n15_d4.length := by decide +kernel
def n15_d5_0 : List (List Nat) := [[w89,w101,w118,w147,w183],[w34,w101,w118,w147,w183],[w98,w101,w118,w147,w183],[w101,w104,w147,w183],[w53,w101,w147,w183],[w101,w118,w144,w147,w183],[w38,w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5_0 : LevelN true n15_T 5 n15_d5_0 :=
  levelStep_fast (nl := 16) (nx := n15_x4) (hintWords 32 12 [0x8084f0846420c00,0x209c83108001,0xa00400006300084,0xa8c4200001000a1,0x106e003c63b1084,0x12738088420c501,0x5001250c6350c5a,0xd8d6b1906352d78,0x690631918c20160,0x635b960013211a4,0x20c5a0f42f0341c,0x84000042e6c83,0x18c0021000f0020,0x100001380010000]) n15_cfg n15_l4 n15_len4 rfl (by decide +kernel)
def n15_d5 : List (List Nat) := n15_d5_0
theorem n15_l5 : LevelN true n15_T 5 n15_d5 := n15_l5_0
def n15_x5 := toC16 n15_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len5 : 7 = n15_d5.length := by decide +kernel
def n15_d6_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l6_0 : LevelN true n15_T 6 n15_d6_0 :=
  levelStep_fast (nl := 7) (nx := n15_x5) (hintWords 32 12 [0x88510c02f09023,0x1508210e6419243,0x2a2]) n15_cfg n15_l5 n15_len5 rfl (by decide +kernel)
def n15_d6 : List (List Nat) := n15_d6_0
theorem n15_l6 : LevelN true n15_T 6 n15_d6 := n15_l6_0
def n15_x6 := toC16 n15_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len6 : 1 = n15_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 7 :=
  lowSearch n15_B n15_l6 (by decide +kernel)

def n17_T : Nat := 0xaac0aac0aac0aac0
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n17_B n9_B n9_L (by decide +kernel)
def n17_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x8000]
def n17_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d3_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)

def n18_T : Nat := 0x2e2e2e2e2e2e2e2e
def n18_R : List Nat := [0,1,2]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,4,8,32]
def n18_QM : List Nat := [1,16,64,0x80]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 15 4 4 16 0x1111 0xffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d2_0 : List (List Nat) := [[w101,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2_0 : LevelN true n18_T 2 n18_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n18_cfg (LevelN_nil true n18_T 1) rfl rfl (by decide +kernel)
def n18_d2 : List (List Nat) := n18_d2_0
theorem n18_l2 : LevelN true n18_T 2 n18_d2 := n18_l2_0
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 1 = n18_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 3 :=
  lowSearch n18_B n18_l2 (by decide +kernel)

def n19_T : Nat := 0x2cec2cec2cec2cec
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n19_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s1 : SliceProp true n19_R n19_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n19_B n18_B n18_L (by decide +kernel)
def n19_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n19_s0
  · exact n19_s1
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n19_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d4_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5e50]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 1 = n19_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 :=
  lowSearch n19_B n19_l4 (by decide +kernel)

def n20_T : Nat := 0x3e3e3e3e3e3e3e3e
def n20_R : List Nat := [0,1,2]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,16,32]
def n20_QM : List Nat := [1,64,0x80]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 7 5 3 8 0x1249 0x7fff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d1_0 : List (List Nat) := [[w118,w157]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l1_0 : LevelN true n20_T 1 n20_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n20_cfg (LevelN_nil true n20_T 0) rfl rfl (by decide +kernel)
def n20_d1 : List (List Nat) := n20_d1_0
theorem n20_l1 : LevelN true n20_T 1 n20_d1 := n20_l1_0
def n20_x1 := toC16 n20_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len1 : 1 = n20_d1.length := by decide +kernel
def n20_d2_0 : List (List Nat) := [[w118,w143,w147],[w34,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l2_0 : LevelN true n20_T 2 n20_d2_0 :=
  levelStep_fast (nl := 1) (nx := n20_x1) (hintWords 2 64 [1]) n20_cfg n20_l1 n20_len1 rfl (by decide +kernel)
def n20_d2 : List (List Nat) := n20_d2_0
theorem n20_l2 : LevelN true n20_T 2 n20_d2 := n20_l2_0
def n20_x2 := toC16 n20_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len2 : 2 = n20_d2.length := by decide +kernel
def n20_d3_0 : List (List Nat) := [[w101,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 2) (nx := n20_x2) (hintWords 4 32 [0x6c]) n20_cfg n20_l2 n20_len2 rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)

def n21_T : Nat := 0xefa0efa0efa0efa
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n21_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s1 : SliceProp true n21_R n21_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n21_B n20_B n20_L (by decide +kernel)
def n21_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n21_s0
  · exact n21_s1
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n21_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d4_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x14e4]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 :=
  lowSearch n21_B n21_l4 (by decide +kernel)

def n23_T : Nat := 0x2fc02fc02fc02fc
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n23_B n7_B n7_L (by decide +kernel)
def n23_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [4,8,16,32,64,0x80,0x200]
def n23_QM : List Nat := [1,2,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d4_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x380555]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)

def n24_T : Nat := 0xacfcacfcacfcacfc
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n24_B n18_B n18_L (by decide +kernel)
def n24_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n24_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d3_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 :=
  lowSearch n24_B n24_l3 (by decide +kernel)

def n25_T : Nat := 0x25e025e025e025e
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n25_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n25_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s2 : SliceProp true n25_R n25_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n25_B n20_B n20_L (by decide +kernel)
def n25_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[1,0,2],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n25_s0
  · exact n25_s1
  · exact n25_s2
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(2,[(1,0,2)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,16,64,0x200]
def n25_QM : List Nat := [1,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d3_0 : List (List Nat) := [[w34,w101,w175,w183],[w24,w101,w147,w175]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 2 = n25_d3.length := by decide +kernel
def n25_d4_0 : List (List Nat) := [[w101,w118,w147,w167,w183],[w34,w101,w118,w147,w183],[w101,w147,w175,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 :=
  levelStep_fast (nl := 2) (nx := n25_x3) (hintWords 8 21 [0x5619104]) n25_cfg n25_l3 n25_len3 rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 3 = n25_d4.length := by decide +kernel
def n25_d5_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_0 : LevelN true n25_T 5 n25_d5_0 :=
  levelStep_fast (nl := 3) (nx := n25_x4) (hintWords 8 21 [0x2481388492160249,0x2082]) n25_cfg n25_l4 n25_len4 rfl (by decide +kernel)
def n25_d5 : List (List Nat) := n25_d5_0
theorem n25_l5 : LevelN true n25_T 5 n25_d5 := n25_l5_0
def n25_x5 := toC16 n25_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len5 : 1 = n25_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 6 :=
  lowSearch n25_B n25_l5 (by decide +kernel)

def n27_T : Nat := 0x2ca02ca02ca02ca
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n27_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n27_B n9_B n9_L (by decide +kernel)
def n27_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xff,3,[1,0,2],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n27_s0
  · exact n27_s1
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,8,64,0x80,0x200]
def n27_QM : List Nat := [1,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d3_0 : List (List Nat) := [[w34,w118,w147,w183],[w22,w101,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 2 = n27_d3.length := by decide +kernel
def n27_d4_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 2) (nx := n27_x3) (hintWords 4 32 [0xd8]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)

def n29_T : Nat := 0x3a803a803a803a8
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n29_B n7_B n7_L (by decide +kernel)
def n29_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [8,32,0x80,0x100,0x200]
def n29_QM : List Nat := [1,2,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 4 4 2047 5 11 2048 0x100200400801 0x7fffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d4_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3805]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)

def n30_T : Nat := 0x606060606060606
def n30_R : List Nat := [0,1,2]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4]
def n30_QM : List Nat := [1,8,16,32,64,0x80]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 63 2 6 64 65 0xfff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d1_0 : List (List Nat) := [[w167,w175],[w34,w36]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l1_0 : LevelN true n30_T 1 n30_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n30_cfg (LevelN_nil true n30_T 0) rfl rfl (by decide +kernel)
def n30_d1 : List (List Nat) := n30_d1_0
theorem n30_l1 : LevelN true n30_T 1 n30_d1 := n30_l1_0
def n30_x1 := toC16 n30_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len1 : 2 = n30_d1.length := by decide +kernel
def n30_d2_0 : List (List Nat) := [[w101,w147,w175],[w34,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l2_0 : LevelN true n30_T 2 n30_d2_0 :=
  levelStep_fast (nl := 2) (nx := n30_x1) (hintWords 2 64 [2]) n30_cfg n30_l1 n30_len1 rfl (by decide +kernel)
def n30_d2 : List (List Nat) := n30_d2_0
theorem n30_l2 : LevelN true n30_T 2 n30_d2 := n30_l2_0
def n30_x2 := toC16 n30_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len2 : 2 = n30_d2.length := by decide +kernel
def n30_d3_0 : List (List Nat) := [[w101,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 2) (nx := n30_x2) (hintWords 4 32 [0xc6]) n30_cfg n30_l2 n30_len2 rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 :=
  lowSearch n30_B n30_l3 (by decide +kernel)

def n31_T : Nat := 0x2c002c002c002c
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n31_B n30_B n30_L (by decide +kernel)
def n31_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n31_s0
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,32]
def n31_QM : List Nat := [1,2,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d4_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)

def n32_T : Nat := 0xac00ac00ac00ac0
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n32_B n8_B n8_L (by decide +kernel)
def n32_Z : List SliceD := [(0xaaaa,4,[1,3,2],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n32_s0
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [64,0x80,0x200,0x800]
def n32_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d4_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n32_cfg (LevelN_nil true n32_T 3) rfl rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 1 = n32_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 5 :=
  lowSearch n32_B n32_l4 (by decide +kernel)

def n34_T : Nat := 0xaafcaafcaafcaafc
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n34_B n9_B n9_L (by decide +kernel)
def n34_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n34_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d3_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 4 :=
  lowSearch n34_B n34_l3 (by decide +kernel)

def n35_T : Nat := 0xa8aca8aca8aca8ac
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := []
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by simp [n35_Z]
def n35_C : List (Nat × List (Nat × Nat × Nat)) := []
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,32,0x80,0x800,0x2000,0x8000]
def n35_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)

def n36_T : Nat := 0x1a001a001a001a
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n36_B n30_B n30_L (by decide +kernel)
def n36_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n36_s0
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,8,16]
def n36_QM : List Nat := [1,4,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d4_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23000440]) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
def n36_d4 : List (List Nat) := n36_d4_0
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := n36_l4_0
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 1 = n36_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 5 :=
  lowSearch n36_B n36_l4 (by decide +kernel)

def n38_T : Nat := 0x24e024e024e024e
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n38_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n38_B n18_B n18_L (by decide +kernel)
def n38_Z : List SliceD := [(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n38_s0
  · exact n38_s1
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,4,8,64,0x200]
def n38_QM : List Nat := [1,16,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w22,w101,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
def n38_d4_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 1) (nx := n38_x3) (hintWords 4 32 [0x9c]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 :=
  lowSearch n38_B n38_l4 (by decide +kernel)

def n39_T : Nat := 0x676067606760676
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n39_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n39_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n39_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s3 : SliceProp true n39_R n39_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n39_B n30_B n30_L (by decide +kernel)
def n39_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
  · exact n39_s3
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[(1,0,1)]),(2,[]),(2,[(2,0,1),(1,2,3)]),(2,[(2,0,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,4,16,32,64,0x200,0x400]
def n39_QM : List Nat := [1,8,0x80,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d3_0 : List (List Nat) := [[w101,w133,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
def n39_d4_0 : List (List Nat) := [[w101,w118,w143,w147,w183],[w101,w118,w147,w167,w183],[w53,w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 :=
  levelStep_fast (nl := 1) (nx := n39_x3) (hintWords 16 16 [0x6180431]) n39_cfg n39_l3 n39_len3 rfl (by decide +kernel)
def n39_d4 : List (List Nat) := n39_d4_0
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := n39_l4_0
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 3 = n39_d4.length := by decide +kernel
def n39_d5_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_0 : LevelN true n39_T 5 n39_d5_0 :=
  levelStep_fast (nl := 3) (nx := n39_x4) (hintWords 16 16 [0x92b20101c1812171,0x400202]) n39_cfg n39_l4 n39_len4 rfl (by decide +kernel)
def n39_d5 : List (List Nat) := n39_d5_0
theorem n39_l5 : LevelN true n39_T 5 n39_d5 := n39_l5_0
def n39_x5 := toC16 n39_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len5 : 1 = n39_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 6 :=
  lowSearch n39_B n39_l5 (by decide +kernel)

def n40_T : Nat := 0x8f808f808f808f8
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n40_B n18_B n18_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n40_s0
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [8,16,32,64,0x80,0x800]
def n40_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d3_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 4 :=
  lowSearch n40_B n40_l3 (by decide +kernel)

def n41_T : Nat := 0x2e002e002e002e
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,32]
def n41_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d3_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)

def n42_T : Nat := 0x2c3f2c002c3f2c
def n42_R : List Nat := [0,1,2,3,4]
def n42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x55555555,5,[1,3,2,4],false) :=
  mkSlice (w := 0) n42_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n42_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n42_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0x5050505,3,[1,3,4],false) :=
  mkSlice (w := 0) n42_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s4 : SliceProp true n42_R n42_T (0xf0f0f0f0,4,[0,3,4,1],false) :=
  mkSlice (w := 4) n42_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s5 : SliceProp true n42_R n42_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n42_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s6 : SliceProp true n42_R n42_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n42_B n31_B n31_L (by decide +kernel)
def n42_Z : List SliceD := [(0x55555555,5,[1,3,2,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0x5050505,3,[1,3,4],false),(0xf0f0f0f0,4,[0,3,4,1],false),(0xffff,5,[3,0,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
  · exact n42_s4
  · exact n42_s5
  · exact n42_s6
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(3,[]),(6,[]),(0,[]),(1,[]),(1,[(1,0,2)]),(1,[(3,0,2)]),(5,[])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[2,3,5,8,9,10,11,12,13,18,19,21],[0,1,4,6,7,14,15,16,17,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [4,8,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x40000,0x80000,0x200000]
def n42_QM : List Nat := [1,2,16,64,0x80,0x4000,0x8000,0x10000,0x20000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 9 9 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d6_0 : List (List Nat) := [[w101,w118,w147,w183,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6_0 : LevelN true n42_T 6 n42_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x2542521142042540,0x3070602010323244,0x3333831212121230]) n42_cfg (LevelN_nil true n42_T 5) rfl rfl (by decide +kernel)
def n42_d6 : List (List Nat) := n42_d6_0
theorem n42_l6 : LevelN true n42_T 6 n42_d6 := n42_l6_0
def n42_x6 := toC16 n42_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len6 : 1 = n42_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 7 :=
  lowSearch n42_B n42_l6 (by decide +kernel)

def n45_T : Nat := 0xaaaafcccaaaafccc
def n45_R : List Nat := [0,1,2,3,4]
def n45_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n45_B n17_B n17_L (by decide +kernel)
def n45_Z : List SliceD := [(0x33333333,4,[0,2,3,4],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n45_s0
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[2,3,6,7,10,11,12,13,14,15,17,19,21,23,25,27,29,31],[0,1,4,5,8,9,16,18,20,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n45_QM : List Nat := [1,2,16,32,0x100,0x200,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 1 1 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d4_0 : List (List Nat) := [[w101,w118,w147,w183,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_0 : LevelN true n45_T 4 n45_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n45_cfg (LevelN_nil true n45_T 3) rfl rfl (by decide +kernel)
def n45_d4 : List (List Nat) := n45_d4_0
theorem n45_l4 : LevelN true n45_T 4 n45_d4 := n45_l4_0
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 1 = n45_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 5 :=
  lowSearch n45_B n45_l4 (by decide +kernel)

def n46_T : Nat := 0xa8acb8fca8acb8fc
def n46_R : List Nat := [0,1,2,3,4]
def n46_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n46_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0xff00ff00,4,[0,2,1,4],false) :=
  mkSlice (w := 8) n46_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xffff,4,[0,2,1,3],false) :=
  mkSlice (w := 0) n46_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s3 : SliceProp true n46_R n46_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n46_B n35_B n35_L (by decide +kernel)
def n46_Z : List SliceD := [(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,4,[0,2,1,4],false),(0xffff,4,[0,2,1,3],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
  · exact n46_s3
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(2,[])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[2,3,4,5,6,7,11,12,13,15,18,19,21,23,27,29,31],[0,1,8,9,10,14,16,17,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [4,8,16,32,64,0x80,0x800,0x1000,0x2000,0x8000,0x40000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def n46_QM : List Nat := [1,2,0x100,0x200,0x400,0x4000,0x10000,0x20000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 4 4 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d5_0 : List (List Nat) := [[w101,w118,w147,w183,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l5_0 : LevelN true n46_T 5 n46_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xb1e4]) n46_cfg (LevelN_nil true n46_T 4) rfl rfl (by decide +kernel)
def n46_d5 : List (List Nat) := n46_d5_0
theorem n46_l5 : LevelN true n46_T 5 n46_d5 := n46_l5_0
def n46_x5 := toC16 n46_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len5 : 1 = n46_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 6 :=
  lowSearch n46_B n46_l5 (by decide +kernel)

def n48_T : Nat := 0x3aa03aa03aa03aa
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n48_B n18_B n18_L (by decide +kernel)
def n48_Z : List SliceD := [(0x3333,3,[0,3,2],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,8,32,0x80,0x100,0x200]
def n48_QM : List Nat := [1,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d3_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n48_cfg (LevelN_nil true n48_T 2) rfl rfl (by decide +kernel)
def n48_d3 : List (List Nat) := n48_d3_0
theorem n48_l3 : LevelN true n48_T 3 n48_d3 := n48_l3_0
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 1 = n48_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 4 :=
  lowSearch n48_B n48_l3 (by decide +kernel)

def n50_T : Nat := 0x28a028a028a028a
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
def n50_Z : List SliceD := []
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by simp [n50_Z]
def n50_C : List (Nat × List (Nat × Nat × Nat)) := []
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,8,0x80,0x200]
def n50_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d3_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l3_0 : LevelN true n50_T 3 n50_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n50_cfg (LevelN_nil true n50_T 2) rfl rfl (by decide +kernel)
def n50_d3 : List (List Nat) := n50_d3_0
theorem n50_l3 : LevelN true n50_T 3 n50_d3 := n50_l3_0
def n50_x3 := toC16 n50_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len3 : 1 = n50_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 4 :=
  lowSearch n50_B n50_l3 (by decide +kernel)

def n51_T : Nat := 0x2eee2e002eee2e
def n51_R : List Nat := [0,1,2,3,4]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,6,14),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x55555555,4,[1,3,2,4],false) :=
  mkSlice (w := 0) n51_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0xaaaaaaaa,4,[4,1,2,3],true) :=
  mkSlice (w := 1) n51_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0x44444444,3,[4,2,3],true) :=
  mkSlice (w := 2) n51_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n51_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s4 : SliceProp true n51_R n51_T (0xffff,4,[3,0,1,2],false) :=
  mkSlice (w := 0) n51_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s5 : SliceProp true n51_R n51_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n51_B n41_B n41_L (by decide +kernel)
def n51_Z : List SliceD := [(0x55555555,4,[1,3,2,4],false),(0xaaaaaaaa,4,[4,1,2,3],true),(0x44444444,3,[4,2,3],true),(0xff,3,[0,1,2],false),(0xffff,4,[3,0,1,2],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
  · exact n51_s4
  · exact n51_s5
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[1,2,3,5,9,10,11,13,14,15,17,18,19,21],[0,4,6,7,8,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,4,8,32,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n51_QM : List Nat := [1,16,64,0x80,0x100,0x1000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 6 6 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d5_0 : List (List Nat) := [[w101,w118,w147,w183,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_0 : LevelN true n51_T 5 n51_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xb1b488]) n51_cfg (LevelN_nil true n51_T 4) rfl rfl (by decide +kernel)
def n51_d5 : List (List Nat) := n51_d5_0
theorem n51_l5 : LevelN true n51_T 5 n51_d5 := n51_l5_0
def n51_x5 := toC16 n51_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len5 : 1 = n51_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 6 :=
  lowSearch n51_B n51_l5 (by decide +kernel)

def n52_T : Nat := 0x1bf01bf01bf01bf0
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x5555,3,[2,3,1],false) :=
  mkSlice (w := 0) n52_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n52_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n52_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s3 : SliceProp true n52_R n52_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n52_B n9_B n9_L (by decide +kernel)
def n52_Z : List SliceD := [(0x5555,3,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[2,1,0],true)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
  · exact n52_s3
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(2,[(1,0,1)]),(1,[(2,0,2)]),(2,[(3,0,2),(1,1,3)]),(1,[(2,1,2),(2,0,3)]),(2,[(3,0,2)]),(1,[(2,1,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x1000]
def n52_QM : List Nat := [1,2,4,8,0x400,0x2000,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d3_0 : List (List Nat) := [[w101,w118,w164,w183],[w94,w101,w118,w183],[w80,w118,w164,w183],[w80,w94,w118,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3_0 : LevelN true n52_T 3 n52_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xfbe]) n52_cfg (LevelN_nil true n52_T 2) rfl rfl (by decide +kernel)
def n52_d3 : List (List Nat) := n52_d3_0
theorem n52_l3 : LevelN true n52_T 3 n52_d3 := n52_l3_0
def n52_x3 := toC16 n52_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len3 : 4 = n52_d3.length := by decide +kernel
def n52_d4_0 : List (List Nat) := [[w101,w118,w147,w167,w183],[w74,w101,w118,w147,w183],[w98,w118,w147,w183],[w80,w101,w118,w147,w183],[w80,w118,w147,w183],[w101,w118,w144,w147,w183],[w38,w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4_0 : LevelN true n52_T 4 n52_d4_0 :=
  levelStep_fast (nl := 4) (nx := n52_x3) (hintWords 16 16 [0x9098ba3211100054,0x1100dc8]) n52_cfg n52_l3 n52_len3 rfl (by decide +kernel)
def n52_d4 : List (List Nat) := n52_d4_0
theorem n52_l4 : LevelN true n52_T 4 n52_d4 := n52_l4_0
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 7 = n52_d4.length := by decide +kernel
def n52_d5_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5_0 : LevelN true n52_T 5 n52_d5_0 :=
  levelStep_fast (nl := 7) (nx := n52_x4) (hintWords 32 12 [0x601605004200c40,0x84421084273401,0x2010bc62]) n52_cfg n52_l4 n52_len4 rfl (by decide +kernel)
def n52_d5 : List (List Nat) := n52_d5_0
theorem n52_l5 : LevelN true n52_T 5 n52_d5 := n52_l5_0
def n52_x5 := toC16 n52_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len5 : 1 = n52_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 6 :=
  lowSearch n52_B n52_l5 (by decide +kernel)

def n54_T : Nat := 0x3aacf0003aacf00
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,8,12),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x55555555,4,[3,1,2,4],false) :=
  mkSlice (w := 0) n54_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0xaaaaaaaa,6,[1,2,4,3],false) :=
  mkSlice (w := 1) n54_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0x33333333,4,[0,4,3,2],false) :=
  mkSlice (w := 0) n54_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xf0f0f0f,5,[0,3,4,1],false) :=
  mkSlice (w := 0) n54_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s4 : SliceProp true n54_R n54_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n54_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s5 : SliceProp true n54_R n54_T (0x55005500,3,[4,2,1],true) :=
  mkSlice (w := 8) n54_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s6 : SliceProp true n54_R n54_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n54_B n48_B n48_L (by decide +kernel)
def n54_Z : List SliceD := [(0x55555555,4,[3,1,2,4],false),(0xaaaaaaaa,6,[1,2,4,3],false),(0x33333333,4,[0,4,3,2],false),(0xf0f0f0f,5,[0,3,4,1],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0x55005500,3,[4,2,1],true),(0xffff0000,4,[0,1,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
  · exact n54_s3
  · exact n54_s4
  · exact n54_s5
  · exact n54_s6
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(0,[]),(6,[]),(2,[]),(1,[]),(3,[]),(4,[]),(1,[(0,0,3)]),(1,[(3,0,3)]),(1,[(3,0,2)]),(1,[(0,2,3)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[8,9,10,11,14,15,17,19,21,23,24,25],[0,1,2,3,4,5,6,7,12,13,16,18,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [0x100,0x200,0x400,0x800,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x1000000,0x2000000]
def n54_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 11 11 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d6_0 : List (List Nat) := [[w101,w118,w147,w183,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_0 : LevelN true n54_T 6 n54_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x4104140151513141,0x8830735536534412,0x2a52256500559323,2]) n54_cfg (LevelN_nil true n54_T 5) rfl rfl (by decide +kernel)
def n54_d6 : List (List Nat) := n54_d6_0
theorem n54_l6 : LevelN true n54_T 6 n54_d6 := n54_l6_0
def n54_x6 := toC16 n54_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len6 : 1 = n54_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 7 :=
  lowSearch n54_B n54_l6 (by decide +kernel)

def n59_T : Nat := 0xaaecaaecaaecaaec
def n59_R : List Nat := [0,1,2,3]
def n59_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
def n59_Z : List SliceD := []
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by simp [n59_Z]
def n59_C : List (Nat × List (Nat × Nat × Nat)) := []
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n59_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x4000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d3_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l3_0 : LevelN true n59_T 3 n59_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n59_cfg (LevelN_nil true n59_T 2) rfl rfl (by decide +kernel)
def n59_d3 : List (List Nat) := n59_d3_0
theorem n59_l3 : LevelN true n59_T 3 n59_d3 := n59_l3_0
def n59_x3 := toC16 n59_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len3 : 1 = n59_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 4 :=
  lowSearch n59_B n59_l3 (by decide +kernel)

def n63_T : Nat := 0x256025602560256
def n63_R : List Nat := [0,1,2,3]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n63_B n14_B n14_L (by decide +kernel)
def n63_Z : List SliceD := [(0x3333,4,[0,3,2],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n63_s0
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,4,16,64,0x200]
def n63_QM : List Nat := [1,8,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d4_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_0 : LevelN true n63_T 4 n63_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n63_cfg (LevelN_nil true n63_T 3) rfl rfl (by decide +kernel)
def n63_d4 : List (List Nat) := n63_d4_0
theorem n63_l4 : LevelN true n63_T 4 n63_d4 := n63_l4_0
def n63_x4 := toC16 n63_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len4 : 1 = n63_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 5 :=
  lowSearch n63_B n63_l4 (by decide +kernel)

def n64_T : Nat := 0x256fc540256fc54
def n64_R : List Nat := [0,1,2,3,4]
def n64_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s0 : SliceProp true n64_R n64_T (0xaaaaaaaa,5,[3,1,2,4],false) :=
  mkSlice (w := 1) n64_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s1 : SliceProp true n64_R n64_T (0x33333333,7,[0,3,2,4],false) :=
  mkSlice (w := 0) n64_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s2 : SliceProp true n64_R n64_T (0xff00ff,5,[4,1,2,0],false) :=
  mkSlice (w := 0) n64_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s3 : SliceProp true n64_R n64_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n64_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s4 : SliceProp true n64_R n64_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n64_B n63_B n63_L (by decide +kernel)
def n64_Z : List SliceD := [(0xaaaaaaaa,5,[3,1,2,4],false),(0x33333333,7,[0,3,2,4],false),(0xff00ff,5,[4,1,2,0],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by
  simp only [n64_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n64_s0
  · exact n64_s1
  · exact n64_s2
  · exact n64_s3
  · exact n64_s4
def n64_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(3,[]),(1,[(0,0,3)]),(4,[]),(1,[(0,2,3)]),(1,[(3,2,3)])]
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[],[2,4,6,10,11,12,13,14,15,17,18,20,22,25],[0,1,3,5,7,8,9,16,19,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x100000,0x400000,0x2000000]
def n64_QM : List Nat := [1,2,8,32,0x80,0x100,0x200,0x10000,0x80000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 10 10 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d7_0 : List (List Nat) := [[w101,w118,w147,w183,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l7_0 : LevelN true n64_T 7 n64_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x706050204030101,0x7712552111111111,0x5252977825521]) n64_cfg (LevelN_nil true n64_T 6) rfl rfl (by decide +kernel)
def n64_d7 : List (List Nat) := n64_d7_0
theorem n64_l7 : LevelN true n64_T 7 n64_d7 := n64_l7_0
def n64_x7 := toC16 n64_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len7 : 1 = n64_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 8 :=
  lowSearch n64_B n64_l7 (by decide +kernel)

def n65_T : Nat := 0xbcbcbcbcbcbcbcbc
def n65_R : List Nat := [0,1,2]
def n65_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
def n65_Z : List SliceD := []
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by simp [n65_Z]
def n65_C : List (Nat × List (Nat × Nat × Nat)) := []
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [4,8,16,32,0x80]
def n65_QM : List Nat := [1,2,64]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 0 0 7 5 3 8 0x1249 0x7fff n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_d1_0 : List (List Nat) := [[w73,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l1_0 : LevelN true n65_T 1 n65_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n65_cfg (LevelN_nil true n65_T 0) rfl rfl (by decide +kernel)
def n65_d1 : List (List Nat) := n65_d1_0
theorem n65_l1 : LevelN true n65_T 1 n65_d1 := n65_l1_0
def n65_x1 := toC16 n65_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len1 : 1 = n65_d1.length := by decide +kernel
def n65_d2_0 : List (List Nat) := [[w86,w118,w147],[w71,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l2_0 : LevelN true n65_T 2 n65_d2_0 :=
  levelStep_fast (nl := 1) (nx := n65_x1) (hintWords 2 64 [1]) n65_cfg n65_l1 n65_len1 rfl (by decide +kernel)
def n65_d2 : List (List Nat) := n65_d2_0
theorem n65_l2 : LevelN true n65_T 2 n65_d2 := n65_l2_0
def n65_x2 := toC16 n65_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len2 : 2 = n65_d2.length := by decide +kernel
def n65_d3_0 : List (List Nat) := [[w101,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_0 : LevelN true n65_T 3 n65_d3_0 :=
  levelStep_fast (nl := 2) (nx := n65_x2) (hintWords 4 32 [0xe4]) n65_cfg n65_l2 n65_len2 rfl (by decide +kernel)
def n65_d3 : List (List Nat) := n65_d3_0
theorem n65_l3 : LevelN true n65_T 3 n65_d3 := n65_l3_0
def n65_x3 := toC16 n65_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len3 : 1 = n65_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 4 :=
  lowSearch n65_B n65_l3 (by decide +kernel)

def n66_T : Nat := 0x6e606e606e606e6
def n66_R : List Nat := [0,1,2,3]
def n66_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s0 : SliceProp true n66_R n66_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n66_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s1 : SliceProp true n66_R n66_T (0xcccc,3,[3,0,2],true) :=
  mkSlice (w := 2) n66_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s2 : SliceProp true n66_R n66_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n66_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_s3 : SliceProp true n66_R n66_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n66_B n30_B n30_L (by decide +kernel)
def n66_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0xcccc,3,[3,0,2],true),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by
  simp only [n66_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n66_s0
  · exact n66_s1
  · exact n66_s2
  · exact n66_s3
def n66_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[(0,0,2),(2,1,3)]),(2,[(0,0,1)]),(2,[]),(2,[(3,0,1)])]
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[],[[],[0]],[1,2,5,6,7,9,10],[0,3,4,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t :=
  mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [2,4,32,64,0x80,0x200,0x400]
def n66_QM : List Nat := [1,8,16,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_d3_0 : List (List Nat) := [[w52,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l3_0 : LevelN true n66_T 3 n66_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [3]) n66_cfg (LevelN_nil true n66_T 2) rfl rfl (by decide +kernel)
def n66_d3 : List (List Nat) := n66_d3_0
theorem n66_l3 : LevelN true n66_T 3 n66_d3 := n66_l3_0
def n66_x3 := toC16 n66_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len3 : 1 = n66_d3.length := by decide +kernel
def n66_d4_0 : List (List Nat) := [[w86,w101,w118,w147,w183],[w89,w101,w118,w147,w183],[w34,w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l4_0 : LevelN true n66_T 4 n66_d4_0 :=
  levelStep_fast (nl := 1) (nx := n66_x3) (hintWords 16 16 [0x6504821]) n66_cfg n66_l3 n66_len3 rfl (by decide +kernel)
def n66_d4 : List (List Nat) := n66_d4_0
theorem n66_l4 : LevelN true n66_T 4 n66_d4 := n66_l4_0
def n66_x4 := toC16 n66_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len4 : 3 = n66_d4.length := by decide +kernel
def n66_d5_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l5_0 : LevelN true n66_T 5 n66_d5_0 :=
  levelStep_fast (nl := 3) (nx := n66_x4) (hintWords 16 16 [0x2c2b101019181217,0x502020]) n66_cfg n66_l4 n66_len4 rfl (by decide +kernel)
def n66_d5 : List (List Nat) := n66_d5_0
theorem n66_l5 : LevelN true n66_T 5 n66_d5 := n66_l5_0
def n66_x5 := toC16 n66_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len5 : 1 = n66_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 6 :=
  lowSearch n66_B n66_l5 (by decide +kernel)

def n68_T : Nat := 0xabccabccabccabcc
def n68_R : List Nat := [0,1,2,3]
def n68_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_B : baseOK n68_T n68_R n68_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_s0 : SliceProp true n68_R n68_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n68_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_s1 : SliceProp true n68_R n68_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n68_B n9_B n9_L (by decide +kernel)
def n68_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n68_Z_ok : ∀ s ∈ n68_Z, SliceProp true n68_R n68_T s := by
  simp only [n68_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n68_s0
  · exact n68_s1
def n68_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(3,0,1)]),(0,[(0,1,2)])]
def n68_t : Tabs := (n68_C.map (mkCut true n68_Z),[],[],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp : TabsP true n68_R n68_T n68_t :=
  mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
def n68_PM : List Nat := [4,8,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n68_QM : List Nat := [1,2,16,32,0x400,0x1000,0x4000]
def n68_C16 := toC16 n68_t.cuts
def n68_K16 := toC16 (n68_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg : DagCfg true n68_R n68_T n68_E n68_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n68_PM n68_QM n68_C16 n68_K16 := mkDagCfg n68_B n68_tp (by decide +kernel)
def n68_d4_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l4_0 : LevelN true n68_T 4 n68_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3854]) n68_cfg (LevelN_nil true n68_T 3) rfl rfl (by decide +kernel)
def n68_d4 : List (List Nat) := n68_d4_0
theorem n68_l4 : LevelN true n68_T 4 n68_d4 := n68_l4_0
def n68_x4 := toC16 n68_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len4 : 1 = n68_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_L : LowN true n68_R n68_T 5 :=
  lowSearch n68_B n68_l4 (by decide +kernel)

def n71_T : Nat := 0x388038803880388
def n71_R : List Nat := [0,1,2,3]
def n71_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s0 : SliceProp true n71_R n71_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n71_B n14_B n14_L (by decide +kernel)
def n71_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by
  simp only [n71_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n71_s0
def n71_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [8,0x80,0x100,0x200]
def n71_QM : List Nat := [1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d4_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_0 : LevelN true n71_T 4 n71_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n71_cfg (LevelN_nil true n71_T 3) rfl rfl (by decide +kernel)
def n71_d4 : List (List Nat) := n71_d4_0
theorem n71_l4 : LevelN true n71_T 4 n71_d4 := n71_l4_0
def n71_x4 := toC16 n71_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len4 : 1 = n71_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_L : LowN true n71_R n71_T 5 :=
  lowSearch n71_B n71_l4 (by decide +kernel)

def n72_T : Nat := 0x1818181818181818
def n72_R : List Nat := [0,1,2]
def n72_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_B : baseOK n72_T n72_R n72_E = true := by decide +kernel
def n72_Z : List SliceD := []
theorem n72_Z_ok : ∀ s ∈ n72_Z, SliceProp true n72_R n72_T s := by simp [n72_Z]
def n72_C : List (Nat × List (Nat × Nat × Nat)) := []
def n72_t : Tabs := (n72_C.map (mkCut true n72_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_tp : TabsP true n72_R n72_T n72_t :=
  mkTabsP (cutsGood n72_Z_ok (by decide +kernel)) (by decide +kernel)
def n72_PM : List Nat := [8,16]
def n72_QM : List Nat := [1,2,4,32,64,0x80]
def n72_C16 := toC16 n72_t.cuts
def n72_K16 := toC16 (n72_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_cfg : DagCfg true n72_R n72_T n72_E n72_t 0 0 63 2 6 64 65 0xfff n72_PM n72_QM n72_C16 n72_K16 := mkDagCfg n72_B n72_tp (by decide +kernel)
def n72_d2_0 : List (List Nat) := [[w86,w143,w147],[w101,w118,w157],[w101,w102,w118],[w101,w140,w147],[w52,w118,w147],[w97,w118,w147],[w54,w101,w147],[w34,w74,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l2_0 : LevelN true n72_T 2 n72_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n72_cfg (LevelN_nil true n72_T 1) rfl rfl (by decide +kernel)
def n72_d2 : List (List Nat) := n72_d2_0
theorem n72_l2 : LevelN true n72_T 2 n72_d2 := n72_l2_0
def n72_x2 := toC16 n72_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len2 : 8 = n72_d2.length := by decide +kernel
def n72_d3_0 : List (List Nat) := [[w86,w101,w118,w147],[w101,w118,w143,w147],[w51,w101,w118,w147],[w89,w101,w118,w147],[w101,w118,w147,w167],[w34,w101,w118,w147],[w53,w101,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_0 : LevelN true n72_T 3 n72_d3_0 :=
  levelStep_fast (nl := 8) (nx := n72_x2) (hintWords 16 16 [0xf76dc3a100]) n72_cfg n72_l2 n72_len2 rfl (by decide +kernel)
def n72_d3 : List (List Nat) := n72_d3_0
theorem n72_l3 : LevelN true n72_T 3 n72_d3 := n72_l3_0
def n72_x3 := toC16 n72_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len3 : 7 = n72_d3.length := by decide +kernel
def n72_d4_0 : List (List Nat) := [[w101,w118,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_0 : LevelN true n72_T 4 n72_d4_0 :=
  levelStep_fast (nl := 7) (nx := n72_x3) (hintWords 16 16 [0x6cbad5439210]) n72_cfg n72_l3 n72_len3 rfl (by decide +kernel)
def n72_d4 : List (List Nat) := n72_d4_0
theorem n72_l4 : LevelN true n72_T 4 n72_d4 := n72_l4_0
def n72_x4 := toC16 n72_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len4 : 1 = n72_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_L : LowN true n72_R n72_T 5 :=
  lowSearch n72_B n72_l4 (by decide +kernel)

def n88_T : Nat := 0x7a207a207a207a2
def n88_R : List Nat := [0,1,2,3]
def n88_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_B : baseOK n88_T n88_R n88_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_s0 : SliceProp true n88_R n88_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n88_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_s1 : SliceProp true n88_R n88_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n88_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_s2 : SliceProp true n88_R n88_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n88_B n72_B n72_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_s3 : SliceProp true n88_R n88_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n88_B n18_B n18_L (by decide +kernel)
def n88_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0x3333,3,[0,3,2],false),(0xcccc,5,[0,2,3],false),(0xf0f,3,[3,0,1],false)]
theorem n88_Z_ok : ∀ s ∈ n88_Z, SliceProp true n88_R n88_T s := by
  simp only [n88_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n88_s0
  · exact n88_s1
  · exact n88_s2
  · exact n88_s3
def n88_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(2,[(2,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(2,[(1,1,2)]),(2,[(3,1,2)])]
def n88_t : Tabs := (n88_C.map (mkCut true n88_Z),[],[],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_tp : TabsP true n88_R n88_T n88_t :=
  mkTabsP (cutsGood n88_Z_ok (by decide +kernel)) (by decide +kernel)
def n88_PM : List Nat := [2,32,0x80,0x100,0x200,0x400]
def n88_QM : List Nat := [1,4,8,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n88_C16 := toC16 n88_t.cuts
def n88_K16 := toC16 (n88_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_cfg : DagCfg true n88_R n88_T n88_E n88_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n88_PM n88_QM n88_C16 n88_K16 := mkDagCfg n88_B n88_tp (by decide +kernel)
def n88_d5_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_l5_0 : LevelN true n88_T 5 n88_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x3206050401033032,0x817132321323]) n88_cfg (LevelN_nil true n88_T 4) rfl rfl (by decide +kernel)
def n88_d5 : List (List Nat) := n88_d5_0
theorem n88_l5 : LevelN true n88_T 5 n88_d5 := n88_l5_0
def n88_x5 := toC16 n88_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_len5 : 1 = n88_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_L : LowN true n88_R n88_T 6 :=
  lowSearch n88_B n88_l5 (by decide +kernel)

def n90_T : Nat := 0x7a2a20007a2a2
def n90_R : List Nat := [0,1,2,3,4]
def n90_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,16,24),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_B : baseOK n90_T n90_R n90_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_s0 : SliceProp true n90_R n90_T (0xaaaaaaaa,4,[4,1,3,2],true) :=
  mkSlice (w := 1) n90_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_s1 : SliceProp true n90_R n90_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n90_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_s2 : SliceProp true n90_R n90_T (0xf0f0f0f,5,[0,4,1,3],false) :=
  mkSlice (w := 0) n90_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_s3 : SliceProp true n90_R n90_T (0xff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) n90_B n88_B n88_L (by decide +kernel)
def n90_Z : List SliceD := [(0xaaaaaaaa,4,[4,1,3,2],true),(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,5,[0,4,1,3],false),(0xff00ff,6,[0,1,2,4],false)]
theorem n90_Z_ok : ∀ s ∈ n90_Z, SliceProp true n90_R n90_T s := by
  simp only [n90_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n90_s0
  · exact n90_s1
  · exact n90_s2
  · exact n90_s3
def n90_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[(0,0,1)]),(3,[(2,0,1)]),(3,[]),(3,[(0,0,3)]),(3,[(2,0,3)]),(3,[(1,1,3)]),(3,[(3,1,3)])]
def n90_t : Tabs := (n90_C.map (mkCut true n90_Z),[],[],[1,5,7,9,13,15,16,17,18],[0,2,3,4,6,8,10,11,12,14,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_tp : TabsP true n90_R n90_T n90_t :=
  mkTabsP (cutsGood n90_Z_ok (by decide +kernel)) (by decide +kernel)
def n90_PM : List Nat := [2,32,0x80,0x200,0x2000,0x8000,0x10000,0x20000,0x40000]
def n90_QM : List Nat := [1,4,8,16,64,0x100,0x400,0x800,0x1000,0x4000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n90_C16 := toC16 n90_t.cuts
def n90_K16 := toC16 (n90_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_cfg : DagCfg true n90_R n90_T n90_E n90_t 10 10 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n90_PM n90_QM n90_C16 n90_K16 := mkDagCfg n90_B n90_tp (by decide +kernel)
def n90_d6_0 : List (List Nat) := [[w101,w118,w147,w183,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_l6_0 : LevelN true n90_T 6 n90_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x1615151212044130,0x9080505022022017,0x5555552222222222]) n90_cfg (LevelN_nil true n90_T 5) rfl rfl (by decide +kernel)
def n90_d6 : List (List Nat) := n90_d6_0
theorem n90_l6 : LevelN true n90_T 6 n90_d6 := n90_l6_0
def n90_x6 := toC16 n90_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_len6 : 1 = n90_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_L : LowN true n90_R n90_T 7 :=
  lowSearch n90_B n90_l6 (by decide +kernel)

def n91_T : Nat := 0x1afa1a001afa1a
def n91_R : List Nat := [0,1,2,3,4]
def n91_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_B : baseOK n91_T n91_R n91_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s0 : SliceProp true n91_R n91_T (0x55555555,4,[2,3,1,4],false) :=
  mkSlice (w := 0) n91_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s1 : SliceProp true n91_R n91_T (0x22222222,3,[4,2,3],true) :=
  mkSlice (w := 1) n91_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s2 : SliceProp true n91_R n91_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n91_B n66_B n66_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s3 : SliceProp true n91_R n91_T (0xf0f0f0f0,4,[4,0,1,3],true) :=
  mkSlice (w := 4) n91_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s4 : SliceProp true n91_R n91_T (0xffff,5,[3,0,1,2],false) :=
  mkSlice (w := 0) n91_B n68_B n68_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s5 : SliceProp true n91_R n91_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n91_B n36_B n36_L (by decide +kernel)
def n91_Z : List SliceD := [(0x55555555,4,[2,3,1,4],false),(0x22222222,3,[4,2,3],true),(0x33333333,6,[0,2,3,4],false),(0xf0f0f0f0,4,[4,0,1,3],true),(0xffff,5,[3,0,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n91_Z_ok : ∀ s ∈ n91_Z, SliceProp true n91_R n91_T s := by
  simp only [n91_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n91_s0
  · exact n91_s1
  · exact n91_s2
  · exact n91_s3
  · exact n91_s4
  · exact n91_s5
def n91_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(5,[]),(2,[]),(2,[(0,1,2)]),(2,[(2,1,2)]),(4,[])]
def n91_t : Tabs := (n91_C.map (mkCut true n91_Z),[],[],[1,3,4,9,11,12,13,14,15,17,19,20],[0,2,5,6,7,8,10,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_tp : TabsP true n91_R n91_T n91_t :=
  mkTabsP (cutsGood n91_Z_ok (by decide +kernel)) (by decide +kernel)
def n91_PM : List Nat := [2,8,16,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000]
def n91_QM : List Nat := [1,4,32,64,0x80,0x100,0x400,0x10000,0x40000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n91_C16 := toC16 n91_t.cuts
def n91_K16 := toC16 (n91_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_cfg : DagCfg true n91_R n91_T n91_E n91_t 8 8 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n91_PM n91_QM n91_C16 n91_K16 := mkDagCfg n91_B n91_tp (by decide +kernel)
def n91_d6_0 : List (List Nat) := [[w101,w118,w147,w183,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_l6_0 : LevelN true n91_T 6 n91_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1890410410222110,0x1659c6b4d48a4521,0x1b6fb]) n91_cfg (LevelN_nil true n91_T 5) rfl rfl (by decide +kernel)
def n91_d6 : List (List Nat) := n91_d6_0
theorem n91_l6 : LevelN true n91_T 6 n91_d6 := n91_l6_0
def n91_x6 := toC16 n91_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_len6 : 1 = n91_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_L : LowN true n91_R n91_T 7 :=
  lowSearch n91_B n91_l6 (by decide +kernel)

def n93_T : Nat := 0x1aa01aa01aa01aa
def n93_R : List Nat := [0,1,2,3]
def n93_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_B : baseOK n93_T n93_R n93_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_s0 : SliceProp true n93_R n93_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n93_B n14_B n14_L (by decide +kernel)
def n93_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n93_Z_ok : ∀ s ∈ n93_Z, SliceProp true n93_R n93_T s := by
  simp only [n93_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n93_s0
def n93_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n93_t : Tabs := (n93_C.map (mkCut true n93_Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_tp : TabsP true n93_R n93_T n93_t :=
  mkTabsP (cutsGood n93_Z_ok (by decide +kernel)) (by decide +kernel)
def n93_PM : List Nat := [2,8,32,0x80,0x100]
def n93_QM : List Nat := [1,4,16,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n93_C16 := toC16 n93_t.cuts
def n93_K16 := toC16 (n93_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_cfg : DagCfg true n93_R n93_T n93_E n93_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n93_PM n93_QM n93_C16 n93_K16 := mkDagCfg n93_B n93_tp (by decide +kernel)
def n93_d4_0 : List (List Nat) := [[w101,w118,w147,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_l4_0 : LevelN true n93_T 4 n93_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4600000440]) n93_cfg (LevelN_nil true n93_T 3) rfl rfl (by decide +kernel)
def n93_d4 : List (List Nat) := n93_d4_0
theorem n93_l4 : LevelN true n93_T 4 n93_d4 := n93_l4_0
def n93_x4 := toC16 n93_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_len4 : 1 = n93_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n93_L : LowN true n93_R n93_T 5 :=
  lowSearch n93_B n93_l4 (by decide +kernel)

def n94_T : Nat := 0x1aacd0001aacd00
def n94_R : List Nat := [0,1,2,3,4]
def n94_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,8,12),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_B : baseOK n94_T n94_R n94_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s0 : SliceProp true n94_R n94_T (0xa0a0a0a,4,[1,4,3],false) :=
  mkSlice (w := 1) n94_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s1 : SliceProp true n94_R n94_T (0x33333333,5,[4,0,2,3],false) :=
  mkSlice (w := 0) n94_B n71_B n71_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s2 : SliceProp true n94_R n94_T (0xc0c0c0c,4,[0,3,4],false) :=
  mkSlice (w := 2) n94_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s3 : SliceProp true n94_R n94_T (0xf0f0f0f,7,[0,1,3,4],false) :=
  mkSlice (w := 0) n94_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s4 : SliceProp true n94_R n94_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n94_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s5 : SliceProp true n94_R n94_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n94_B n93_B n93_L (by decide +kernel)
def n94_Z : List SliceD := [(0xa0a0a0a,4,[1,4,3],false),(0x33333333,5,[4,0,2,3],false),(0xc0c0c0c,4,[0,3,4],false),(0xf0f0f0f,7,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n94_Z_ok : ∀ s ∈ n94_Z, SliceProp true n94_R n94_T s := by
  simp only [n94_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n94_s0
  · exact n94_s1
  · exact n94_s2
  · exact n94_s3
  · exact n94_s4
  · exact n94_s5
def n94_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(0,[]),(5,[]),(2,[]),(3,[]),(3,[(0,0,2)]),(3,[(2,0,2)]),(3,[(0,0,3)]),(3,[(0,1,2)]),(3,[(3,1,2)]),(3,[(0,2,3)]),(3,[(3,2,3)])]
def n94_t : Tabs := (n94_C.map (mkCut true n94_Z),[],[],[8,10,11,14,15,17,19,21,23,24],[0,1,2,3,4,5,6,7,9,12,13,16,18,20,22,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_tp : TabsP true n94_R n94_T n94_t :=
  mkTabsP (cutsGood n94_Z_ok (by decide +kernel)) (by decide +kernel)
def n94_PM : List Nat := [0x100,0x400,0x800,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x1000000]
def n94_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x200,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n94_C16 := toC16 n94_t.cuts
def n94_K16 := toC16 (n94_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_cfg : DagCfg true n94_R n94_T n94_E n94_t 13 13 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n94_PM n94_QM n94_C16 n94_K16 := mkDagCfg n94_B n94_tp (by decide +kernel)
def n94_d7_0 : List (List Nat) := [[w101,w118,w147,w183,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_0 : LevelN true n94_T 7 n94_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x3827265215120420,0x30a4049052051023,0xc33b131251215240]) n94_cfg (LevelN_nil true n94_T 6) rfl rfl (by decide +kernel)
def n94_d7 : List (List Nat) := n94_d7_0
theorem n94_l7 : LevelN true n94_T 7 n94_d7 := n94_l7_0
def n94_x7 := toC16 n94_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len7 : 1 = n94_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_L : LowN true n94_R n94_T 8 :=
  lowSearch n94_B n94_l7 (by decide +kernel)

def n100_T : Nat := 0xcc13df1fd010d0
def n100_R : List Nat := [0,1,2,3,4,5]
def n100_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,6,14),(4,8,24),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_B : baseOK n100_T n100_R n100_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s0 : SliceProp true n100_R n100_T (0x3333333333333333,7,[3,5,4,2,0],false) :=
  mkSlice (w := 0) n100_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s1 : SliceProp true n100_R n100_T (0x4444444444444444,5,[4,2,5,3],false) :=
  mkSlice (w := 2) n100_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s2 : SliceProp true n100_R n100_T (0x505050505050505,7,[4,1,5,3],false) :=
  mkSlice (w := 0) n100_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s3 : SliceProp true n100_R n100_T (0xf0f0f0f0f0f0f0f0,5,[3,0,4,5,1],true) :=
  mkSlice (w := 4) n100_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s4 : SliceProp true n100_R n100_T (0xff00ff00ff00ff,6,[1,2,5,0,4],false) :=
  mkSlice (w := 0) n100_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s5 : SliceProp true n100_R n100_T (0xffff0000ffff,6,[5,2,0,1,3],false) :=
  mkSlice (w := 0) n100_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s6 : SliceProp true n100_R n100_T (0xffffffff,7,[4,1,0,2,3],false) :=
  mkSlice (w := 0) n100_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s7 : SliceProp true n100_R n100_T (0xffffffff00000000,5,[3,4,0,2,1],true) :=
  mkSlice (w := 32) n100_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s8 : SliceProp true n100_R n100_T (0x1111111111111111,5,[2,3,5,4],false) :=
  mkSlice (w := 0) n100_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s9 : SliceProp true n100_R n100_T (0x2222222222222222,5,[3,5,4,2],false) :=
  mkSlice (w := 1) n100_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s10 : SliceProp true n100_R n100_T (0x8888888888888888,5,[4,2,5,3],false) :=
  mkSlice (w := 3) n100_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s11 : SliceProp true n100_R n100_T (0xa0a0a0a0a0a0a0a,7,[4,1,5,3],false) :=
  mkSlice (w := 1) n100_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s12 : SliceProp true n100_R n100_T (0x5050505050505050,4,[3,4,5,1],true) :=
  mkSlice (w := 4) n100_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s13 : SliceProp true n100_R n100_T (0x55005500550055,4,[1,2,5,4],false) :=
  mkSlice (w := 0) n100_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s14 : SliceProp true n100_R n100_T (0xaa00aa00aa00aa,4,[1,5,2,4],false) :=
  mkSlice (w := 1) n100_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s15 : SliceProp true n100_R n100_T (0x5500550055005500,6,[4,2,5,1],false) :=
  mkSlice (w := 8) n100_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s16 : SliceProp true n100_R n100_T (0xaa00aa00aa00aa00,5,[4,1,5,2],false) :=
  mkSlice (w := 9) n100_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s17 : SliceProp true n100_R n100_T (0xaaaa5555aaaa5555,8,[0,2,5,1,3],false) :=
  mkEqSlice (src := 0) (dst := 4) n100_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s18 : SliceProp true n100_R n100_T (0xaaaa0000aaaa,5,[5,1,2,3],false) :=
  mkSlice (w := 1) n100_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s19 : SliceProp true n100_R n100_T (0x5555000055550000,7,[1,2,5,3],false) :=
  mkSlice (w := 16) n100_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s20 : SliceProp true n100_R n100_T (0xaaaa0000aaaa0000,5,[1,2,5,3],false) :=
  mkSlice (w := 17) n100_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s21 : SliceProp true n100_R n100_T (0x55555555,5,[4,2,3,1],false) :=
  mkSlice (w := 0) n100_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s22 : SliceProp true n100_R n100_T (0xaaaaaaaa,5,[1,4,3,2],false) :=
  mkSlice (w := 1) n100_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s23 : SliceProp true n100_R n100_T (0x505050500000000,3,[3,4,1],true) :=
  mkSlice (w := 32) n100_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s24 : SliceProp true n100_R n100_T (0xaaaaaaaa00000000,4,[3,2,4,1],true) :=
  mkSlice (w := 33) n100_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s25 : SliceProp true n100_R n100_T (0x101010101010101,4,[3,5,4],false) :=
  mkSlice (w := 0) n100_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s26 : SliceProp true n100_R n100_T (0x404040404040404,4,[4,5,3],false) :=
  mkSlice (w := 2) n100_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s27 : SliceProp true n100_R n100_T (0x33003300330033,5,[2,5,0,4],false) :=
  mkSlice (w := 0) n100_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s28 : SliceProp true n100_R n100_T (0x3300330033003300,6,[4,5,2,0],false) :=
  mkSlice (w := 8) n100_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s29 : SliceProp true n100_R n100_T (0x3300000033,3,[5,2,0],false) :=
  mkSlice (w := 0) n100_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s30 : SliceProp true n100_R n100_T (0x3333000033330000,4,[3,2,0,5],false) :=
  mkSlice (w := 16) n100_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s31 : SliceProp true n100_R n100_T (0x4444000044440000,4,[2,5,3],false) :=
  mkSlice (w := 18) n100_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s32 : SliceProp true n100_R n100_T (0x33333333,4,[3,4,2,0],false) :=
  mkSlice (w := 0) n100_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s33 : SliceProp true n100_R n100_T (0x44444444,4,[4,2,3],false) :=
  mkSlice (w := 2) n100_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s34 : SliceProp true n100_R n100_T (0xf00ff00ff00ff00f,7,[5,4,1,0,2],false) :=
  mkEqSlice (src := 2) (dst := 3) n100_B n90_B n90_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s35 : SliceProp true n100_R n100_T (0x500050005000500,4,[4,1,5],false) :=
  mkSlice (w := 8) n100_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s36 : SliceProp true n100_R n100_T (0xf0f00f0ff0f00f0f,7,[5,0,2,1,3],false) :=
  mkEqSlice (src := 2) (dst := 4) n100_B n91_B n91_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s37 : SliceProp true n100_R n100_T (0xf0f0,3,[3,0,1],true) :=
  mkSlice (w := 4) n100_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s38 : SliceProp true n100_R n100_T (0x505000005050000,4,[1,3,5],false) :=
  mkSlice (w := 16) n100_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s39 : SliceProp true n100_R n100_T (0xf0f00000f0f00000,4,[3,0,5,1],true) :=
  mkSlice (w := 20) n100_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s40 : SliceProp true n100_R n100_T (0xf0f0f0f00f0f0f0f,8,[4,1,0,2,3],false) :=
  mkEqSlice (src := 2) (dst := 5) n100_B n94_B n94_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s41 : SliceProp true n100_R n100_T (0xf0f0f0f000000000,4,[3,0,4,1],true) :=
  mkSlice (w := 36) n100_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s42 : SliceProp true n100_R n100_T (0xff000000ff,4,[1,5,2,0],false) :=
  mkSlice (w := 0) n100_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s43 : SliceProp true n100_R n100_T (0xff000000ff00,4,[5,2,0,1],false) :=
  mkSlice (w := 8) n100_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s44 : SliceProp true n100_R n100_T (0xff000000ff0000,4,[1,2,5,0],false) :=
  mkSlice (w := 16) n100_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s45 : SliceProp true n100_R n100_T (0xff00ff0000ff00ff,7,[2,0,1,4,3],false) :=
  mkEqSlice (src := 3) (dst := 5) n100_B n90_B n90_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s46 : SliceProp true n100_R n100_T (0xff00ff00,4,[4,0,1,2],false) :=
  mkSlice (w := 8) n100_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s47 : SliceProp true n100_R n100_T (0xffff,4,[2,1,0,3],false) :=
  mkSlice (w := 0) n100_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s48 : SliceProp true n100_R n100_T (0xffff0000,6,[1,0,3,2],false) :=
  mkSlice (w := 16) n100_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_s49 : SliceProp true n100_R n100_T (0xffff00000000,4,[3,0,2,1],true) :=
  mkSlice (w := 32) n100_B n17_B n17_L (by decide +kernel)
def n100_Z : List SliceD := [(0x3333333333333333,7,[3,5,4,2,0],false),(0x4444444444444444,5,[4,2,5,3],false),(0x505050505050505,7,[4,1,5,3],false),(0xf0f0f0f0f0f0f0f0,5,[3,0,4,5,1],true),(0xff00ff00ff00ff,6,[1,2,5,0,4],false),(0xffff0000ffff,6,[5,2,0,1,3],false),(0xffffffff,7,[4,1,0,2,3],false),(0xffffffff00000000,5,[3,4,0,2,1],true),(0x1111111111111111,5,[2,3,5,4],false),(0x2222222222222222,5,[3,5,4,2],false),(0x8888888888888888,5,[4,2,5,3],false),(0xa0a0a0a0a0a0a0a,7,[4,1,5,3],false),(0x5050505050505050,4,[3,4,5,1],true),(0x55005500550055,4,[1,2,5,4],false),(0xaa00aa00aa00aa,4,[1,5,2,4],false),(0x5500550055005500,6,[4,2,5,1],false),(0xaa00aa00aa00aa00,5,[4,1,5,2],false),(0xaaaa5555aaaa5555,8,[0,2,5,1,3],false),(0xaaaa0000aaaa,5,[5,1,2,3],false),(0x5555000055550000,7,[1,2,5,3],false),(0xaaaa0000aaaa0000,5,[1,2,5,3],false),(0x55555555,5,[4,2,3,1],false),(0xaaaaaaaa,5,[1,4,3,2],false),(0x505050500000000,3,[3,4,1],true),(0xaaaaaaaa00000000,4,[3,2,4,1],true),(0x101010101010101,4,[3,5,4],false),(0x404040404040404,4,[4,5,3],false),(0x33003300330033,5,[2,5,0,4],false),(0x3300330033003300,6,[4,5,2,0],false),(0x3300000033,3,[5,2,0],false),(0x3333000033330000,4,[3,2,0,5],false),(0x4444000044440000,4,[2,5,3],false),(0x33333333,4,[3,4,2,0],false),(0x44444444,4,[4,2,3],false),(0xf00ff00ff00ff00f,7,[5,4,1,0,2],false),(0x500050005000500,4,[4,1,5],false),(0xf0f00f0ff0f00f0f,7,[5,0,2,1,3],false),(0xf0f0,3,[3,0,1],true),(0x505000005050000,4,[1,3,5],false),(0xf0f00000f0f00000,4,[3,0,5,1],true),(0xf0f0f0f00f0f0f0f,8,[4,1,0,2,3],false),(0xf0f0f0f000000000,4,[3,0,4,1],true),(0xff000000ff,4,[1,5,2,0],false),(0xff000000ff00,4,[5,2,0,1],false),(0xff000000ff0000,4,[1,2,5,0],false),(0xff00ff0000ff00ff,7,[2,0,1,4,3],false),(0xff00ff00,4,[4,0,1,2],false),(0xffff,4,[2,1,0,3],false),(0xffff0000,6,[1,0,3,2],false),(0xffff00000000,4,[3,0,2,1],true)]
theorem n100_Z_ok : ∀ s ∈ n100_Z, SliceProp true n100_R n100_T s := by
  simp only [n100_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n100_s0
  · exact n100_s1
  · exact n100_s2
  · exact n100_s3
  · exact n100_s4
  · exact n100_s5
  · exact n100_s6
  · exact n100_s7
  · exact n100_s8
  · exact n100_s9
  · exact n100_s10
  · exact n100_s11
  · exact n100_s12
  · exact n100_s13
  · exact n100_s14
  · exact n100_s15
  · exact n100_s16
  · exact n100_s17
  · exact n100_s18
  · exact n100_s19
  · exact n100_s20
  · exact n100_s21
  · exact n100_s22
  · exact n100_s23
  · exact n100_s24
  · exact n100_s25
  · exact n100_s26
  · exact n100_s27
  · exact n100_s28
  · exact n100_s29
  · exact n100_s30
  · exact n100_s31
  · exact n100_s32
  · exact n100_s33
  · exact n100_s34
  · exact n100_s35
  · exact n100_s36
  · exact n100_s37
  · exact n100_s38
  · exact n100_s39
  · exact n100_s40
  · exact n100_s41
  · exact n100_s42
  · exact n100_s43
  · exact n100_s44
  · exact n100_s45
  · exact n100_s46
  · exact n100_s47
  · exact n100_s48
  · exact n100_s49
def n100_C : List (Nat × List (Nat × Nat × Nat)) := [(24,[]),(12,[]),(3,[]),(1,[]),(9,[]),(13,[]),(7,[]),(30,[]),(23,[]),(43,[]),(32,[]),(39,[]),(42,[]),(0,[]),(15,[]),(19,[]),(5,[]),(4,[]),(16,[]),(20,[]),(21,[]),(6,[]),(35,[]),(11,[]),(2,[]),(28,[]),(48,[]),(17,[]),(41,[]),(10,[]),(49,[]),(26,[]),(31,[]),(27,[]),(40,[]),(46,[]),(2,[(3,2,3)]),(29,[]),(25,[]),(33,[]),(22,[]),(18,[]),(48,[(1,0,1)]),(16,[(1,0,1)]),(20,[(1,0,3)]),(48,[(1,0,1),(1,0,2)]),(2,[(0,0,3)]),(8,[]),(14,[]),(11,[(0,0,3)]),(11,[(0,0,3),(1,2,4)]),(2,[(0,2,3)]),(11,[(0,2,3)]),(46,[(1,1,2)]),(11,[(3,2,3)]),(2,[(0,0,2)]),(28,[(0,0,1),(2,3,4)]),(28,[(0,0,1)]),(11,[(0,0,2)]),(31,[(1,0,1)]),(20,[(1,1,2)]),(48,[(1,0,1),(0,3,4)]),(40,[(1,1,2),(0,3,5)]),(28,[(0,0,1),(1,2,4)]),(48,[(3,0,1)]),(2,[(2,0,2)]),(28,[(2,0,1)]),(11,[(2,0,2)]),(19,[(3,2,3)]),(28,[(0,2,3)]),(1,[(1,1,2)]),(8,[(1,0,2)]),(15,[(1,1,2)]),(22,[(0,0,3)]),(19,[(1,1,2),(0,0,4)]),(8,[(2,0,2)]),(28,[(0,2,3),(1,1,2)]),(19,[(1,1,2)]),(48,[(0,1,3),(1,0,4)]),(27,[(0,0,2)]),(8,[(2,1,2)]),(19,[(0,0,3),(1,1,2)]),(19,[(0,0,3)]),(37,[]),(7,[(0,2,3)]),(49,[(0,1,2)]),(25,[(2,0,1)]),(19,[(0,0,3),(3,2,3)]),(8,[(1,1,2)]),(9,[(2,0,1)]),(48,[(0,1,3)]),(1,[(2,0,2)]),(40,[(0,2,3)]),(48,[(3,1,3)]),(40,[(3,2,3)]),(28,[(1,1,2),(0,2,3)]),(15,[(1,1,2),(0,3,4)]),(2,[(0,1,2)]),(15,[(1,1,2),(3,3,4)]),(19,[(1,1,2),(3,0,4)]),(19,[(1,1,2),(0,3,4)]),(28,[(2,2,3)]),(27,[(2,0,2)]),(9,[(0,0,2)]),(1,[(0,0,3)]),(48,[(3,1,3),(1,0,4)]),(19,[(0,0,3),(1,1,4)]),(25,[(0,0,2)]),(9,[(3,0,2)]),(9,[(1,0,1),(0,2,4)]),(18,[(0,1,3)]),(9,[(1,0,1)]),(19,[(2,0,3),(1,1,4)]),(8,[(0,1,3)]),(18,[(2,1,3)]),(19,[(2,0,3)]),(38,[]),(10,[(1,1,2)]),(0,[(1,1,3)]),(28,[(1,1,2)]),(9,[(1,1,3)]),(44,[]),(47,[]),(2,[(3,1,2)]),(0,[(3,1,3)]),(19,[(2,0,1)]),(48,[(2,0,3)]),(48,[(0,0,2)]),(0,[(1,0,3)]),(9,[(2,0,3)]),(9,[(2,2,3)]),(28,[(2,0,2)]),(36,[(0,3,4)]),(11,[(0,1,3)]),(11,[(0,1,3),(2,2,4)]),(35,[(3,1,2)]),(0,[(1,0,1),(1,3,5)]),(33,[(0,0,2)]),(9,[(2,1,3)]),(6,[(3,1,4)]),(28,[(2,1,2)]),(11,[(0,1,3),(0,0,3)]),(19,[(0,0,3),(1,1,3)]),(0,[(3,0,2)]),(19,[(0,0,3),(1,2,3)]),(32,[(0,0,1)]),(28,[(1,0,1)]),(0,[(1,0,1),(0,2,5)]),(11,[(0,1,3),(3,2,3)]),(0,[(1,0,3),(3,1,5)]),(0,[(1,0,1)]),(10,[(2,0,1)]),(36,[(1,3,4)]),(11,[(1,1,3)]),(11,[(1,1,3),(0,2,4)]),(48,[(1,0,2)]),(48,[(2,0,2)]),(8,[(3,0,1)]),(19,[(2,0,3),(3,1,3)]),(36,[(2,3,4)]),(11,[(2,1,3),(2,2,4)]),(11,[(2,1,3)]),(35,[(0,1,2)]),(26,[(0,0,2)]),(11,[(3,2,3),(2,1,3)]),(15,[(2,0,2),(1,1,2)]),(11,[(2,1,3),(0,0,3)]),(19,[(2,0,3),(1,1,3)]),(15,[(1,0,2)]),(10,[(0,0,3)]),(15,[(0,0,2)]),(15,[(2,0,2)]),(36,[(3,3,4)]),(11,[(3,1,3)]),(48,[(3,0,2)]),(28,[(1,0,2)]),(26,[(1,0,1)]),(6,[(2,0,3)]),(1,[(2,0,1)]),(18,[(1,0,2)]),(26,[(2,0,1)]),(1,[(2,0,2),(1,1,2)]),(6,[(0,0,4)]),(10,[(2,0,2)]),(11,[(1,1,2)]),(17,[(1,1,2)]),(1,[(3,1,2)]),(10,[(3,1,2)]),(31,[(3,0,1)]),(11,[(3,1,2)]),(48,[(0,0,3)]),(2,[(3,1,2),(0,2,3)]),(19,[(1,1,3)]),(48,[(1,2,3)]),(40,[(3,3,4)]),(19,[(3,1,3)]),(11,[(1,2,3)]),(48,[(2,2,3)]),(34,[]),(48,[(3,0,3)]),(48,[(3,0,3),(2,2,4)]),(36,[]),(48,[(0,2,3)]),(6,[(2,0,3),(2,4,5)]),(11,[(1,0,2)]),(16,[(2,0,3)]),(6,[(1,0,3)]),(22,[(2,1,3)]),(21,[(2,0,1)]),(33,[(2,0,1)]),(11,[(0,1,2)]),(11,[(3,1,2),(0,1,2)]),(6,[(3,1,3)]),(11,[(0,1,2),(0,0,2)]),(6,[(0,1,3)]),(2,[(0,1,2),(0,2,3)]),(11,[(0,1,2),(0,2,3)]),(2,[(0,2,3),(3,1,2)]),(11,[(0,0,2),(0,1,2)]),(21,[(0,1,3)]),(3,[(0,2,3)]),(11,[(3,1,2),(1,3,4)]),(11,[(3,1,2),(2,3,4)]),(6,[(3,1,3),(2,4,5)]),(11,[(3,1,2),(0,2,3)]),(11,[(3,1,2),(0,0,2)]),(6,[(3,1,3),(1,4,5)]),(1,[(3,0,3)]),(10,[(3,0,3)]),(11,[(0,2,3),(3,1,2)]),(11,[(2,2,3),(3,1,2)]),(21,[(2,1,3)]),(11,[(0,0,2),(3,1,2)]),(12,[(0,1,2)]),(11,[(0,0,3),(2,2,4)]),(19,[(1,1,2),(3,3,4)]),(21,[(0,0,2)]),(6,[(0,3,4)]),(16,[(1,2,3)]),(11,[(2,2,3)]),(48,[(3,2,3)]),(15,[(0,0,2),(1,1,2)]),(19,[(1,2,3)]),(22,[(0,1,2)]),(6,[(3,0,4)]),(16,[(1,0,3)]),(40,[(1,3,4)]),(2,[(3,2,3),(2,0,4)]),(45,[]),(15,[(0,0,2),(1,1,4)])]
def n100_t : Tabs := (n100_C.map (mkCut true n100_Z),[],[[]],[4,6,7,12,20,22,23,24,25,26,27,28,32,33,34,35,36,38,39,40,41,44,50,51,54,55],[0,1,2,3,5,8,9,10,11,13,14,15,16,17,18,19,21,29,30,31,37,42,43,45,46,47,48,49,52,53,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_tp : TabsP true n100_R n100_T n100_t :=
  mkTabsP (cutsGood n100_Z_ok (by decide +kernel)) (by decide +kernel)
def n100_PM : List Nat := [16,64,0x80,0x1000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x100000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000]
def n100_QM : List Nat := [1,2,4,8,32,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x20000000,0x40000000,0x80000000,0x2000000000,0x40000000000,0x80000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n100_C16 := toC16 n100_t.cuts
def n100_K16 := toC16 (n100_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_cfg : DagCfg true n100_R n100_T n100_E n100_t 250 250 274877906943 26 38 274877906944 0x4000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n100_PM n100_QM n100_C16 n100_K16 := mkDagCfg n100_B n100_tp (by decide +kernel)
def n100_d4_0 : List (List Nat) := [[w114,w183,w213,w220,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l4_0 : LevelN true n100_T 4 n100_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 128 9 [70]) n100_cfg (LevelN_nil true n100_T 3) rfl rfl (by decide +kernel)
def n100_d4 : List (List Nat) := n100_d4_0
theorem n100_l4 : LevelN true n100_T 4 n100_d4 := n100_l4_0
def n100_x4 := toC16 n100_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_len4 : 1 = n100_d4.length := by decide +kernel
def n100_d5_0 : List (List Nat) := [[w1,w70,w89,w118,w213,w226],[w91,w106,w118,w213,w226,w241],[w85,w114,w180,w183,w213,w226],[w118,w147,w183,w213,w215,w235],[w70,w101,w118,w147,w176,w204],[w101,w106,w118,w199,w204,w241],[w101,w107,w147,w190,w213,w226],[w101,w118,w190,w199,w213,w226],[w22,w101,w118,w199,w204,w241],[w101,w118,w147,w176,w214,w241],[w83,w107,w114,w147,w213,w226],[w89,w114,w183,w213,w217,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l5_0 : LevelN true n100_T 5 n100_d5_0 :=
  levelStep_fast (nl := 1) (nx := n100_x4) (hintWords 256 8 [0x4655fa89a3]) n100_cfg n100_l4 n100_len4 rfl (by decide +kernel)
def n100_d5_1 : List (List Nat) := [[w101,w107,w118,w147,w209,w241],[w63,w101,w147,w187,w190,w226],[w66,w101,w147,w192,w213,w226],[w63,w101,w107,w147,w212,w226],[w63,w101,w107,w147,w209,w241],[w63,w68,w101,w107,w147,w226],[w66,w101,w107,w147,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l5_1 : LevelN true n100_T 5 n100_d5_1 :=
  levelStep_fast (nl := 1) (nx := n100_x4) (hintWords 256 8 [0x8989]) n100_cfg n100_l4 n100_len4 rfl (by decide +kernel)
def n100_d5 : List (List Nat) := (n100_d5_0 ++ n100_d5_1)
theorem n100_l5 : LevelN true n100_T 5 n100_d5 := (LevelN_append n100_l5_0 n100_l5_1)
def n100_x5 := toC16 n100_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_len5 : 19 = n100_d5.length := by decide +kernel
def n100_d6_0 : List (List Nat) := [[w118,w142,w183,w213,w221,w226],[w114,w140,w183,w213,w226,w241],[w118,w139,w183,w213,w226,w241],[w118,w140,w180,w183,w213,w226,w241],[w1,w118,w140,w183,w213,w226,w241],[w118,w137,w183,w213,w226,w241],[w89,w118,w183,w213,w235,w241],[w85,w106,w118,w183,w213,w226,w241],[w70,w89,w118,w183,w213,w226,w241],[w1,w89,w106,w118,w213,w226,w241],[w85,w118,w183,w213,w238,w241],[w89,w114,w183,w213,w238,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l6_0 : LevelN true n100_T 6 n100_d6_0 :=
  levelStep_fast (nl := 19) (nx := n100_x5) (hintWords 256 8 [0x3c3c293d3b3b0114,0x4716010128283c3e,0x4646464646474747,0x4647264b4a274947,0x46474646474c0101,0x4646474747272746,0x46474626283d2846,0x1601464816474647,0x2847472747464647,0x80847164b512728,0x5453545408085455,0x5428015454545554,0x4754534602280153,0x84608fa1646fbfa,0x5554545453540854,0x5455080847545454,0x4654535547540808,0x5454545554]) n100_cfg n100_l5 n100_len5 rfl (by decide +kernel)
def n100_d6_1 : List (List Nat) := [[w89,w118,w180,w183,w213,w238,w241],[w62,w89,w114,w183,w213,w241],[w62,w89,w118,w180,w183,w213,w241],[w85,w114,w118,w183,w213,w226,w241],[w85,w114,w183,w213,w226,w241],[w63,w85,w183,w213,w226,w241],[w85,w118,w180,w183,w213,w226,w241],[w59,w89,w118,w183,w226,w241],[w114,w139,w183,w213,w226,w241],[w59,w89,w114,w183,w226,w241],[w89,w114,w180,w183,w213,w226,w241],[w90,w118,w183,w213,w226,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l6_1 : LevelN true n100_T 6 n100_d6_1 :=
  levelStep_fast (nl := 19) (nx := n100_x5) (hintWords 256 8 [0x5555535354545346,0x5346534646475353,0x4901460153465347,0x12753545354550b,0x54550b0201540149,0xb540b02fc022753,0x5327270146025402,0xb02015401022754,0x550b5547fc025454,0x5547535547475555,0x101555555555355,0x274747474747474c,0x4a49494747474727,0x550b0b5547264b4a,0x5555475355474755,0x146fc5555554753,0x202535402020154,0x254540b]) n100_cfg n100_l5 n100_len5 rfl (by decide +kernel)
def n100_d6_2 : List (List Nat) := [[w63,w89,w180,w183,w213,w226,w241],[w91,w118,w183,w213,w226,w241],[w89,w116,w183,w213,w226,w241],[w118,w133,w147,w183,w213,w226,w250],[w118,w130,w147,w183,w204,w213,w226],[w13,w118,w130,w147,w183,w213,w226],[w74,w118,w147,w183,w204,w213,w235],[w74,w106,w118,w147,w213,w226,w250],[w106,w118,w147,w183,w213,w215,w226],[w74,w118,w147,w183,w213,w216,w226],[w74,w106,w118,w183,w213,w221,w226],[w76,w118,w147,w183,w204,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l6_2 : LevelN true n100_T 6 n100_d6_2 :=
  levelStep_fast (nl := 19) (nx := n100_x5) (hintWords 256 8 [0x48fb020201540146,0x540b020202025354,0x154010101470254,0x2025354550b0201,0x10401120254540b,0x53fd28016d1cfd16,0x401531c3c010001,0x1601]) n100_cfg n100_l5 n100_len5 rfl (by decide +kernel)
def n100_d6_3 : List (List Nat) := [[w13,w76,w118,w147,w183,w213,w226],[w22,w74,w118,w147,w213,w226,w250],[w74,w118,w147,w183,w213,w214,w226],[w22,w118,w147,w183,w213,w215,w226],[w22,w74,w118,w183,w213,w221,w226],[w60,w74,w118,w147,w183,w213,w226],[w30,w74,w118,w147,w183,w213,w226],[w74,w111,w118,w183,w213,w221,w226],[w74,w118,w177,w183,w213,w221,w226],[w26,w74,w118,w183,w213,w221,w226],[w101,w118,w183,w213,w221,w235],[w101,w106,w118,w147,w206,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l6_3 : LevelN true n100_T 6 n100_d6_3 :=
  levelStep_fast (nl := 19) (nx := n100_x5) (hintWords 128 9 [0x28034c98be4000ed,0xb02f00d3a62de01,0xc1870e0a154ce53,0xc123060c2c592a5,0x162c3060c]) n100_cfg n100_l5 n100_len5 rfl (by decide +kernel)
def n100_d6_4 : List (List Nat) := [[w63,w70,w101,w147,w183,w213,w226],[w1,w70,w101,w118,w147,w213,w226],[w70,w101,w107,w118,w147,w213,w226],[w70,w101,w118,w147,w176,w213,w226],[w8,w70,w101,w118,w147,w213,w226],[w70,w101,w118,w147,w183,w204,w213],[w13,w70,w101,w118,w147,w183,w213],[w1,w63,w101,w106,w147,w213,w226],[w101,w106,w118,w199,w213,w226,w241],[w101,w106,w118,w147,w213,w226,w254],[w101,w106,w118,w147,w176,w204,w241],[w101,w106,w118,w150,w213,w226,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l6_4 : LevelN true n100_T 6 n100_d6_4 :=
  levelStep_fast (nl := 19) (nx := n100_x5) (hintWords 256 8 [0x1d05fa8803000187,0x3ff0388fefe0325,0xfffe890c]) n100_cfg n100_l5 n100_len5 rfl (by decide +kernel)
def n100_d6_5 : List (List Nat) := [[w101,w118,w147,w183,w213,w216,w241],[w11,w101,w106,w118,w147,w213,w226],[w101,w106,w118,w147,w199,w204,w226],[w48,w101,w106,w118,w147,w213,w226],[w69,w101,w118,w147,w183,w213,w226],[w82,w106,w118,w183,w213,w221,w226],[w69,w101,w118,w183,w213,w221,w226],[w63,w101,w147,w183,w188,w226],[w63,w101,w147,w183,w190,w213,w226],[w1,w101,w118,w147,w190,w213,w226],[w101,w118,w147,w176,w190,w213,w226],[w8,w101,w118,w147,w190,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l6_5 : LevelN true n100_T 6 n100_d6_5 :=
  levelStep_fast (nl := 19) (nx := n100_x5) (hintWords 512 7 [0x2ff041fc0027,0x4a61c1e0040a02,0x14cd068341a0183c,0x4041203000060053,0x240e20]) n100_cfg n100_l5 n100_len5 rfl (by decide +kernel)
def n100_d6_6 : List (List Nat) := [[w22,w101,w107,w147,w213,w226,w241],[w1,w22,w63,w101,w147,w213,w226],[w22,w101,w118,w199,w213,w226,w241],[w22,w101,w118,w147,w213,w226,w254],[w22,w101,w118,w147,w176,w204,w241],[w101,w118,w147,w183,w213,w214,w241],[w11,w22,w101,w118,w147,w213,w226],[w22,w101,w118,w147,w199,w204,w226],[w22,w48,w101,w118,w147,w213,w226],[w101,w118,w147,w176,w214,w226],[w22,w101,w147,w176,w218,w226],[w22,w101,w118,w147,w213,w222,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l6_6 : LevelN true n100_T 6 n100_d6_6 :=
  levelStep_fast (nl := 19) (nx := n100_x5) (hintWords 512 7 [0x405441d0289e0025,0x4094689818244102,0x4094703042700027,0x40d2291392252291,0x245229104a441291,0x245526848a441291,0x2452291518254691]) n100_cfg n100_l5 n100_len5 rfl (by decide +kernel)
def n100_d6_7 : List (List Nat) := [[w101,w118,w147,w183,w189,w213,w226],[w101,w118,w183,w189,w213,w221,w226],[w22,w82,w118,w183,w213,w221,w226],[w13,w101,w118,w123,w147,w183],[w59,w63,w101,w147,w183,w226],[w65,w101,w147,w183,w213,w226],[w101,w107,w114,w147,w213,w226,w241],[w13,w63,w101,w114,w147,w183,w213],[w101,w114,w147,w183,w213,w217,w241],[w13,w101,w118,w147,w192,w213,w241],[w101,w107,w118,w170,w213,w226,w241],[w101,w107,w118,w147,w213,w239,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l6_7 : LevelN true n100_T 6 n100_d6_7 :=
  levelStep_fast (nl := 19) (nx := n100_x5) (hintWords 512 7 [0x247801048080001,0x780e1e2982c7801,0x14ca6070381c0e07,0x780e070381c0e07,0x14ca6b43bad04c1e,0x410ac27010080001,0x414160b1d81c0e03,0xec2c085f1183c00,0x160c25138144a46]) n100_cfg n100_l5 n100_len5 rfl (by decide +kernel)
def n100_d6_8 : List (List Nat) := [[w13,w101,w107,w118,w147,w213,w241],[w101,w107,w147,w192,w213,w226,w241],[w63,w101,w147,w180,w192,w213,w226],[w1,w63,w101,w147,w192,w213,w226],[w39,w63,w101,w192,w213,w226,w241],[w63,w101,w147,w187,w192,w226,w241],[w18,w63,w101,w147,w192,w226,w241],[w9,w63,w101,w147,w192,w213,w241],[w63,w101,w147,w190,w192,w213,w226],[w13,w63,w101,w147,w192,w213,w241],[w63,w101,w147,w192,w210,w213,w226],[w2,w63,w101,w147,w192,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l6_8 : LevelN true n100_T 6 n100_d6_8 :=
  levelStep_fast (nl := 19) (nx := n100_x5) (hintWords 512 7 [0x21d441d0189c7679,0xc3aa20f2884b00,0x1a112a243a890e46,0x391c63b5121e0ea9,0xe00a24389d4487,0x76103b1da1e0e1d,3]) n100_cfg n100_l5 n100_len5 rfl (by decide +kernel)
def n100_d6_9 : List (List Nat) := [[w63,w101,w107,w147,w180,w213,w226],[w63,w101,w107,w147,w213,w226,w255],[w1,w63,w101,w107,w147,w213,w226],[w28,w63,w101,w107,w147,w213,w226],[w63,w101,w107,w170,w213,w226,w241],[w63,w101,w107,w147,w213,w239,w241],[w63,w101,w105,w107,w147,w213,w226],[w63,w70,w101,w107,w147,w213,w226],[w13,w63,w101,w107,w147,w213,w241],[w63,w101,w107,w147,w210,w213,w226],[w2,w63,w101,w107,w147,w213,w226],[w63,w101,w119,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l6_9 : LevelN true n100_T 6 n100_d6_9 :=
  levelStep_fast (nl := 19) (nx := n100_x5) (hintWords 512 7 [0x82121d018940500,0x37c8c251280c3a77,0x7545000fc284e25,0x21c4a1f85881be03,0x76183b1d8803a03,0x40025438000203,3]) n100_cfg n100_l5 n100_len5 rfl (by decide +kernel)
def n100_d6_10 : List (List Nat) := [[w63,w101,w147,w183,w212,w226],[w28,w63,w101,w147,w183,w204,w213],[w13,w28,w63,w101,w147,w183,w213],[w63,w66,w101,w147,w183,w213,w226],[w63,w101,w147,w181,w183,w213,w226],[w101,w107,w147,w192,w213,w226],[w63,w101,w147,w183,w187,w226],[w63,w101,w147,w187,w192,w226],[w63,w101,w147,w183,w211,w226],[w101,w118,w183,w199,w204,w241],[w101,w118,w147,w180,w211,w226],[w29,w101,w118,w147,w180,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l6_10 : LevelN true n100_T 6 n100_d6_10 :=
  levelStep_fast (nl := 19) (nx := n100_x5) (hintWords 512 7 [0x78040284a1c0001,0x40e1e864200001,0xc3a03018743c00,0x1a0d0874380c061d,0x1a03c1e2994cd068,0x2a4d0a93421cd068,0x71128700021c620,0x3a43cdc6e3a56600,0x3703ca3813fdb8dc,0x3703c1e6e371b8dc,0x712291000701000,12]) n100_cfg n100_l5 n100_len5 rfl (by decide +kernel)
def n100_d6_11 : List (List Nat) := [[w29,w101,w118,w147,w213,w226],[w101,w118,w147,w180,w212,w226],[w101,w118,w147,w181,w183,w204,w241],[w82,w111,w118,w183,w213,w221,w226],[w82,w118,w177,w183,w213,w221,w226],[w26,w82,w118,w183,w213,w221,w226],[w101,w112,w183,w213,w221,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l6_11 : LevelN true n100_T 6 n100_d6_11 :=
  levelStep_fast (nl := 19) (nx := n100_x5) (hintWords 128 9 [0xc04080800408080,0x53394c5817807225,0x50a040808a]) n100_cfg n100_l5 n100_len5 rfl (by decide +kernel)
def n100_d6 : List (List Nat) := (((n100_d6_0 ++ (n100_d6_1 ++ n100_d6_2)) ++ (n100_d6_3 ++ (n100_d6_4 ++ n100_d6_5))) ++ ((n100_d6_6 ++ (n100_d6_7 ++ n100_d6_8)) ++ (n100_d6_9 ++ (n100_d6_10 ++ n100_d6_11))))
theorem n100_l6 : LevelN true n100_T 6 n100_d6 := (LevelN_append (LevelN_append (LevelN_append n100_l6_0 (LevelN_append n100_l6_1 n100_l6_2)) (LevelN_append n100_l6_3 (LevelN_append n100_l6_4 n100_l6_5))) (LevelN_append (LevelN_append n100_l6_6 (LevelN_append n100_l6_7 n100_l6_8)) (LevelN_append n100_l6_9 (LevelN_append n100_l6_10 n100_l6_11))))
def n100_x6 := toC16 n100_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_len6 : 139 = n100_d6.length := by decide +kernel
def n100_d7_0 : List (List Nat) := [[w108,w118,w143,w147,w213,w226],[w143,w147,w183,w194,w213,w226],[w118,w143,w147,w183,w213,w226,w250],[w122,w143,w147,w183,w213,w226],[w16,w118,w147,w183,w213,w226],[w118,w143,w183,w213,w221,w226],[w51,w108,w118,w147,w213,w226],[w118,w140,w183,w213,w226,w241],[w8,w118,w140,w147,w183,w213,w226],[w118,w137,w147,w183,w213,w226],[w89,w118,w147,w183,w213,w226,w235],[w89,w106,w118,w183,w213,w226,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_0 : LevelN true n100_T 7 n100_d7_0 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x94420a1280c4a0a,0x844a211280c4a03,0x94500a128944a25,0x28060a0180c060a,0x281425050941403,0xc06030f80c140a,0xc14250180c4a03,0x284a20100941403,0x284a28050285028,0x9406030180c3e03,0xc4a250180c0603,0xc06251280c0603,0xac4a030180c0625,0x944a03018944a2b,0xb43e1f16894582c,0x940625128940625,0xac4a2b128944a25,0x940625128944a25,0x102c128b04a03,0x7108844221,0x1003,0x946400000580000,0x4a0a000004a00,0x12000940000,0x625000000007,0xd44a351280c6a00,0x946a031a8d40635,0xd400001a8d44a35,0x940600018003e03,0x4a00018d40003,0x940000000000003,0x944020128946a35,0x946a251a8000035,0x6a35000006a35,0xc2803140286a00,0xa05028140bc500a,0x4c2625128a05025,0xbc140a1404c1425,0x284a0a128285e0a,0x28140a050941425,0x4c2625128e07025,0x944a0a140a01425,0x281425140284a25,0x2828140a0284a13,0x941425050941425,0x28140a1d828760a,0xf04a25140f04a0a,0xf0503c7d0a04a3c,0x944a0a140f01428,0x287e251f8944a25,0xf04a3c128284a28,0xa0500a05094780a,0xc0605028140a0a,0x7c06050180c0a03,0x140605128140605,0x840a0a028940a0a,0x144a05128144205,0xc1403050280a14,0x28140a128284a0a,0x501425100804a0a,0x11814250a0281414,0x1208e272311c2814,0x1182846239188e46,0x119f647231188e46,0x1188e462389c8c47,0x1188c142311c8c47,0x11c8cfc239188c47,0x50983b1d9345046,0x131fc4c7e8504e4c,0x134284d270ec4e14,0x104c26130ec9a3b,0xbc084f0180c064f,0x13c484f1780c062f,0x1109e20278502816,0x1401008028142c4f,0x14000080713ca04f,0x509e4f0a09c4e50,0x1006050200c0605,0x102c030280c0803,0x100604018100a2f,0x145e2f0280c0803,0x140a05028140804,0xbc0a2f028bc0a2f,0x584016028582c05,0x984c167f8982c26,0x142c050b0142c05,0x205e20290804e16,0x4101c040200000,0x70081c02020021c,0x70a9002a070a61c,0x140a0501070041c,0x2ca61c1394c0a1c,0x11c8e0102814161c,0x11c8e470a11c02ff,0x11c8e472391c8e47,0x2caa462311c8f01,0x15200542394caa0b,0x408040223850a647,0x11c8c462311c2c46,0x40c982726130a227,0xb12ca227]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_1 : List (List Nat) := [[w8,w89,w106,w118,w147,w213,w226],[w118,w138,w147,w183,w213,w226],[w89,w118,w174,w183,w213,w226],[w61,w89,w118,w147,w183,w226],[w89,w118,w183,w213,w238,w241],[w89,w118,w147,w179,w183,w213,w226],[w92,w118,w147,w183,w213,w226],[w89,w118,w161,w183,w213,w226],[w89,w108,w118,w147,w183,w213,w226],[w89,w108,w118,w147,w213,w226],[w62,w89,w118,w183,w213,w241],[w85,w118,w183,w213,w226,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_1 : LevelN true n100_T 7 n100_d7_1 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x140a03028140a05,0x140a56028140605,0x14a005029600a57,0x140a0502814b205,0x1584e53028140a50,0x1006030200c0604,0xc08260194ca62f,0x14ca6040194c0604,0x502803298100603,0x5008040214c2853,0x502814298502814,0x14c06140a14c2853,0x14ca6532294c9e03,0x50a6142994ca653,0x50a65327880a653,0x4a6532994ca614,0x1002460a0045e46,0x2c0214008500204,0x5038010a14c0214,0x8042f02050a601,0x14c8c04230104c46,0x708c1c2994c160b,0x2c04450113c8c53,0x7028020e0081602,0x14ca60b0594c0414,0x2c380b2994c381c,0x14cb614298502853,0x14ca65329810a65b,0x14ca6532794cb453,0x16c285b1796cb653,0x50b6142d8100804,0x1028532d8502853,0x16c085b0216ca653,0x114a64f29810b653,0x14c28530a14ca653,0x1188c08298502853,0x1181046041188c08,0x208c55041188c55,0x1181046041508c54,0x118aa46231188d04,0x4148c4623118aa46,0xec765523118a854,0x1520c462a1508c55,0x118a8541d9549854,0x170a8552a150aa55,0x140a0323150a854,0x140a0500814021d,0xc0605028140a05,0x81002028140605,0x140a050f89c0a1c,0x14c0a1c0294c0a0b,0xc0608028704005,0x70382f040100608,0x205e08178200808,0x70061c040bc102f,0x10101c0e0205e08,0xc08030200c0803,0x2006030e00c3804,0x70101c04070101c,0x13c38260e09c381c,0x50381c0a1149e20,0xc06010a0703814,0x43a030080c0601,0x4060b0080c0203,0x14c02030e0040653,0xc06020107c0603,0x2c16530180c0603,0x83e530e070a653,0x70040b0102c044c,0x2ca6020a0702802,0x14ca61c0e14ca60b,0x1402050082c380b,0x140a050e8140a03,0xc0a05028140a05,0x141002010140605,0x700a530282c0a05,0x140a0301814a605,0x800a140a0148a53,0x14a6050a014a605,0x140603028140a05,0xc0a1d0180c0603,0xc06050194c0a03,0xc0a030280ca605,0x1440052b014a605,0x14c0653028500a53,0x14ca6030194c0653,0x14ca6532994c0603,0x14ca61429850a653,0x14c8c462994ca653,0x118a646231188c46,0x14c8c5323118a646,0x1184c46298eca653,0x1188c46231188c46,0x14c8c462314c8c46,0x1188c46141188c46,0x41c8c5323118a646,0xec765323118a653,0x14ca64c2994e1053,0xa05027008a0a653,0x4aa01140045001,0xa0a85414020020b,0x1204f010a0500201,0x150a6550582caa27,0xa15091414ca904,0x154160b2ac2c4e02,0x8050c29950a853,0x2cba542a0a0aa48,0x178505405808040b]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_2 : List (List Nat) := [[w89,w114,w118,w183,w213,w226,w241],[w89,w114,w183,w213,w226,w241],[w0,w89,w118,w183,w213,w226,w241],[w63,w89,w183,w213,w226,w241],[w8,w89,w118,w183,w213,w226,w241],[w89,w118,w180,w183,w213,w226,w241],[w1,w89,w118,w183,w213,w226,w241],[w89,w118,w183,w200,w213,w226],[w118,w133,w147,w176,w183,w213,w226],[w8,w118,w133,w147,w183,w213,w226],[w13,w118,w133,w147,w183,w213,w226],[w118,w130,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_2 : LevelN true n100_T 7 n100_d7_2 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x508e017e11c8e01,0x11c02fb2391c0228,0x11c8e472391c8e4a,0x1308e16238080509,0x1548e0b2d02c8e55,0x118a85c2a11ca70d,0x11c9847231188c53,0x118a6550582caa4c,0x11a0e53231520a54,0x1284e27139180402,0x128030e238044c4b,0x2c02600097c0247,0x128a80125154024a,0x11e144a009281054,0x2c940b2a9308e4c,0x14ca8612a14e1e55,0x2c16551389c4f07,0xa20532a150a655,0x128a854251549802,0x98a80b01008160b,0x1288e02888040426,0x81602260082c02,0x11c04020f950040b,0x802012a0040201,0x2c044601008a654,0x1188c2700808a854,0x9c8c27139180227,0x118a6550582caa27,0x1284e2729918a854,0x9c1601138044e01,0x1504e540089caa01,0x2cab0b138044e08,0x448a6542a14caa0b,0x150a8272a9880402,0x15016020102c1663,0x1500254041503e1f,0x2ca8532a11ca846,0x804542a150aa54,0x20a855040204e54,0x15028541389ca808,0x150a8540a150a854,0x490fd2a150a855,0x1209048240a00248,0x11c8c47861209048,0x80512884220c46,0x150a8532a82c1655,0x150a8552a8582c53,0x58c8640b0080416,0x1180402898040416,0x1200514238080427,0x58a802058081602,0x150020100bf80402,0x14ca848818080201,0x2c0416010080402,0x44e1400808a854,0x40a01028042814,0x14c0214058045014,0x50a6010a0700214,0x8044f0293c9e05,0x70a6530582ca627,0x142c0201014a61c,0x14c0a1c0294c0a0b,0x50041c0102c040b,0x2c380b29808281c,0x1006040b1982412,0x14cc683419cce03,0x198ce67008100204,0x482413098042c01,0x4c26121419a2a28,0x100603020805212,0x40266020040204,0xa42613330a05016,0x1641008000002412,0x4850592c8141059,0x100803018105012,0x5802010b0100201,0x4c5028330482466,0x16cb608040000013,0x4c2628349041008,0xc0801018040828,0x100804020040204,0x100804020100804,0x40201020040804,0x40801020040803,0xc00204008100204,0x42c010b0042401,0xc02430008580216,0x1aa2c12180486012,0xd517]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_3 : List (List Nat) := [[w74,w118,w147,w183,w213,w226,w235],[w74,w106,w118,w147,w176,w213,w226],[w8,w74,w106,w118,w147,w213,w226],[w74,w106,w118,w147,w183,w204,w213,w226],[w13,w74,w106,w118,w147,w183,w213,w226],[w10,w74,w118,w147,w183,w213,w226],[w13,w74,w118,w147,w183,w197,w213,w226],[w76,w118,w147,w183,w213,w226],[w74,w118,w147,w183,w188,w226],[w74,w118,w147,w183,w213,w226,w227],[w22,w74,w118,w147,w176,w213,w226],[w8,w22,w74,w118,w147,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_3 : LevelN true n100_T 7 n100_d7_3 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0xe0000004,0x800020040001,0x41c0e000a600,0x14c00000e8006002,0x16000014c0118,0x140a673399cce00,0x7426673399cce67,0xcce0b0599c060b,0xc0d6673380cce30,0x164a46e18464d812,0xc0a6030e9646059,0x1b860302b1640603,0x14b2592c964de12,0x14cb25929964b205,0x123653024682716,0xc024168e14e3053,0x48600400174006e,0xa6002984c0117,0x14c0003000000201,0x8000e0080400,0x530002c0053,0xb2590e0000003,0x1980003000480003,0x402030200c0204,0x40803008040204,0x100204008100204,0x100201020040801,0x100804020100804,0x42404020100804,0x580216008580212,0x482412090042c01,0x478e11d090482412,0x100804020100870,0x100804020bc0804,0x100853298100853,0x1008042994c0853,0x14ca6040214c0804,0x14c24530914c0804,0x14ca6532994ca653,0x48a65309048a653,0x10a6532994ca612,0x40000000700000,0x4000100200,0x800020e0700053,0x14c3a000014c2400,0x19cce000002c0000,0x4c16673319cce67,0x19ce2673399cce0b,0x1982c673380c0667,0x198e6723347cd812,0x1982c0301964b259,0x164b25937848e466,0x164b25329964b259,0xa059]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_4 : List (List Nat) := [[w22,w74,w118,w147,w183,w204,w213,w226],[w13,w22,w74,w118,w147,w183,w213,w226],[w13,w56,w74,w118,w147,w183,w213,w226],[w118,w131,w147,w183,w213,w226],[w74,w118,w147,w183,w213,w226,w237],[w74,w109,w118,w147,w183,w213,w226],[w74,w118,w147,w183,w213,w226,w233],[w8,w58,w74,w118,w147,w183,w213,w226],[w118,w132,w147,w183,w213,w226],[w74,w118,w174,w183,w213,w226],[w61,w74,w118,w147,w183,w226],[w74,w118,w147,w176,w183,w213,w226,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_4 : LevelN true n100_T 7 n100_d7_4 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x4ca6049014c271d,0x5a44040e8124253,0x10005d001c8cc12,0xa613004782466,0x406010200c005d,0x100801008100604,0x100804298100804,0x4a6040214c0853,0x40803008040204,0x14c02040094c0204,0x4ca01330040801,0x14c02530094c0253,0x194a6530984ca601,0x10a6532994ca666,0x40000000700000,0x14c0053298100200,0x8381c0014c0000,0x14ca6000014c0400,0xb00000a600,0x140603008000200,0x101603020743a05,0x14ca653040080408,0x14c00002994c160b,0x194a6532994c0603,0x4001c000000630,0x53298000200,0xa602000083853,0x530014ca600,0x14c012300000000b,0xc0204180482653,0x402040200c0801,0x14c0804020104c04,0x1008042994c0804,0x40801020040853,0x408010200c0801,0x100253008100253,0x4a60132804cc01,0x14c02530094c0253,0x14c50282994ccc5d,0x1002042994ca653,0x102804008040804,0x41601298040801,0x80804008700253,0x100804020980802,0x1038532982c1653,0x8ca0233010a61c,0x70041c0102c040b,0x70a6530582ca602,0x14c161c0594ca61c,0x10a60429810a604,0x14c52532994ca653,0x1008532994ca666,0x500804020100804,0x100853020100804,0x1008042994c0853,0x198a6040214c0804,0x14ca6532994cca53,0x14c0803298a05053,0x4ca612184900000]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_5 : List (List Nat) := [[w74,w118,w147,w179,w183,w213,w226],[w75,w118,w147,w183,w213,w226],[w74,w118,w147,w191,w213,w226],[w74,w108,w118,w147,w183,w213,w226],[w74,w108,w118,w147,w213,w226],[w74,w118,w147,w183,w213,w226,w250],[w74,w118,w147,w183,w213,w226,w228],[w74,w118,w147,w183,w211,w226],[w8,w74,w118,w147,w183,w205,w213,w226],[w118,w147,w183,w213,w215,w226],[w74,w118,w183,w213,w221,w226],[w17,w74,w118,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_5 : LevelN true n100_T 7 n100_d7_5 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x200028140603,0x14c0803020743a01,0x700408010200603,0x14c160b29800001c,0xca30298000053,0x40600018040000,0x601008040801,0x40001000040001,0x40208008000200,0x100804020100808,0x100004000100804,0x41001040041004,0x1980200008700208,0xa0000014194cc69,0xc066f140000028,0x1bc0603019bc0603,0x14cde1d29874de1d,0x14ca66f299bc3a53,0xca6033780cde03,0x48a66f0194ca66f,0x14ca6532994c2453,0x4824532994ca653,0x14c24122994c2412,0x2002994ca653,0x74b2050280c0601,0x200800018103a59,0x2ca653298200402,0x164a6000014ca60b,0x14cca531800cb203,0xc05053298c04053,0xcb21d2c874b253,0xc06032c80c0603,0x1643a53299643a53,0x14c60590180cb253,0x14ca6301014cac53,0xca6532c94c6028,0x1640653299640653,0x14ca6532994ca653,0x454a6532994ca653,0x40001000700000,0x53299763f19,0xa602000083853,0x53298000053,0x2c000009000a600,0x700000328000000,0x14c2465008000200,0x800020e14c0000,0x14ca6000014ca600,0xb00000a600,0x202412001942400,0x2400090002c12,0x14c0012,0x48ca12040703808,0x14c5229298482412,0x203808298000053,0x381c04070101c,0x14ca6120914c3800,0x14c00002994c0000,0x9c02013a000000b,0x4c265313c844f1a,0xc5001018045053,0x1d00274298a05053,0xa0020129804a601,0x14c0214018045001,0x14c261329804a601,0xa05053140040228,0x14ca61300804a653,0xf002130094ca653,0x47801140f04e01,0x4020b0094c023c,0x470021c0094c2814,0x14c160b2989e4427,0x703853138080525,0xa4c530582ca653,0x2ca61c0e14e4e02,0x2c380b2982c0402,0x4020001070041c,0x810040180c0800,0x2c16002994c1002,0xc0cc53000001653,0x14ca653330c00a05,83]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_6 : List (List Nat) := [[w101,w114,w175,w183,w213,w226,w241],[w101,w118,w175,w180,w183,w213,w226,w241],[w13,w101,w118,w175,w183,w213,w241],[w101,w118,w147,w183,w213,w226,w247],[w101,w118,w147,w183,w213,w226,w245],[w36,w101,w118,w183,w213,w221,w226],[w41,w101,w118,w169,w183,w213,w226],[w101,w118,w169,w183,w213,w226,w241],[w101,w118,w147,w183,w213,w226,w248],[w101,w118,w147,w162,w183,w213,w226],[w101,w118,w147,w183,w213,w226,w234],[w101,w118,w147,w183,w213,w235,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_6 : LevelN true n100_T 7 n100_d7_6 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x8044a010040276,0x2c0408010080201,0x2c04022314c3853,0x100402010081402,0x120041c0582c0402,0x2c161c23070f025,0xec160b05870161c,0x2c160b2682c103b,0x2c16530582c100b,0x160b0582c160b,0xc06008003808,0x18041c018180c07,0x280406028180a02,0x180e06030300c0c,0x1802000581c0006,0x180c07038180006,0x180a02030081607,0x80c070301c1206,0xa00202010180c07,0x814020a0040402,0x2c040b010300409,0x400402010080402,0x8020a050081402,0x80402050080402,0x100402010080e02,0x94041c058080a02,0x301601008080401,0x1d8161c038080402,0x404020a0080201,0x14c3808010080401,0x81602010080407,0x8080201008040a,0x8160b058080a02,0x4040200800041c,0x100401010080602,0x80602010100407,0x240402028080403,0x180e020102c0c0b,0x80202010040e02,0x1c0802008080403,0x80e020101c0402,0x1c0409010143802,0x80c02050080e02,0x180c01000700e00,0x83807030180e00,0x1c1206030140406,0x180c07030180e06,0x1000e0001000,0x18101c030180006,0x783806030180e53,0x140c0a030180c1c,0x180c06060183c06,0x180c04]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_7 : List (List Nat) := [[w42,w101,w118,w147,w183,w213,w235],[w45,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w183,w204,w213,w235],[w13,w101,w118,w147,w183,w213,w235],[w101,w106,w118,w147,w154,w213,w226],[w101,w106,w118,w147,w213,w226,w231],[w101,w106,w118,w147,w183,w213,w226,w232],[w70,w101,w118,w147,w183,w213,w226,w241],[w70,w101,w118,w147,w183,w213,w226],[w63,w101,w106,w147,w183,w213,w226,w241],[w63,w101,w106,w147,w183,w213,w226],[w101,w106,w118,w147,w176,w213,w226,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_7 : LevelN true n100_T 7 n100_d7_7 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x140c060381c140a,0x28140a050301405,0x28140a05070381c,0x10020201070141c,0x81402018040402,0x140409010080407,0x80c02058080e02,0x18040201004140a,0x2a302705028160a,0x2a500a0e01c0e0a,0x140a0a05870380a,0x1c0e0703018180c,0x140c060e01c0c07,0x100c06030181406,0x181825000701000,0x301806038180c0b,0x30120c0b0584a25,0x30f20c12830180c,0x441879028141879,0x8422160b0844211,0x580603088442211,0x325216060582416,0x203808000140a16,0x14f40603014f41a,0x81002000041812,0x2184d0202818a61f,0xc0226959de5476,0x1d0e01020010c00,0x810070180e5402,0x4b012023b8140a02,0x281807038300605,0x984c763b0140c06,0x1dcef2d131dd0e87,0x400070b4c25f2e,0x14c0c08010740627,0xe6277950080476,0x242409019d80603,0xc021d0e8000203,0x804080e80c0003,0x78160b0f00c0608,0x804c77298180c53,0x2cce052889cee20,0x1667321001e5a05,0x1c1934]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_8 : List (List Nat) := [[w8,w101,w106,w118,w147,w213,w226,w241],[w1,w101,w106,w118,w147,w213,w226,w241],[w101,w106,w118,w147,w183,w204,w213,w241],[w13,w101,w106,w118,w147,w183,w213,w241],[w101,w118,w125,w147,w183,w213,w226],[w101,w106,w118,w147,w199,w213,w226],[w101,w106,w118,w147,w213,w226,w250],[w101,w106,w118,w147,w176,w204,w226],[w101,w106,w118,w147,w150,w213,w226],[w101,w106,w118,w147,w205,w213,w226],[w101,w118,w147,w183,w213,w216,w226],[w101,w106,w118,w147,w183,w213,w221,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_8 : LevelN true n100_T 7 n100_d7_8 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x1640a270284a6a53,0x5a6a1f1382a5c05,0x965605180160612,0x1d01678138505131,0x4d0fe169782c3d36,0x2ca2080001c0c1a,0x281530030781608,0xc1401020280001,0x80e0a038201000,0x81205040080405,0x18140c0381c1405,0x28140a040201406,0x1acd621108442208,0x442211108451a6b,0x140a211080c0611,0x4cc180c35cc8180c,0x84421108a3a7137,0x442211108463290,0x4e66603018844211,0x24d240c48831220c,0x245229102815220c,0x2452291489b91291,0x245229148a45220c,0x32709148a441891,0x24d220c48cd12291,0x1d2291488312291,0x158ac21108442207,0x4422111188d2856,0x15a6a050280c0611,0x94180c4a848180c,0x301809061b8ae25,0x1e4187906094180c,0x30f20c3c8140a0c,0x2800018d89c140a,0x281800018280204,0x28187f0501c1407,0x30180a9b0081002,0x28140506014180c,0x18140a050140c07,0x163827008a00e06,0x80a74010081404,0xfc0607298727402,0x14240c]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_9 : List (List Nat) := [[w101,w106,w118,w183,w213,w221,w226],[w101,w118,w147,w183,w197,w213,w226,w232],[w101,w118,w147,w183,w196,w213,w226,w241],[w13,w101,w118,w147,w183,w197,w213,w241],[w101,w118,w153,w183,w213,w226,w241],[w101,w118,w147,w183,w213,w226,w242],[w101,w118,w147,w183,w203,w213,w226],[w101,w118,w147,w183,w213,w226,w252],[w101,w118,w147,w183,w188,w203,w226],[w101,w118,w147,w183,w188,w226,w241],[w42,w101,w118,w147,w183,w188,w226],[w101,w118,w147,w183,w188,w226,w252]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_9 : LevelN true n100_T 7 n100_d7_9 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x501401140287801,0x28153b13828140a,0x28180a05828180a,0x4a0140a054f00402,0x28180a0a028140a,0x307e0c0609c140a,0x180c7a031e8140a,0x94049a0b09c1209,0x402761d858121f,0x80201010082802,0x80e530e0200402,0x81402058080402,0x80402020080402,0x400020e02c1609,0x80403010040402,0x80802038100401,0x140402018080602,0x1c0402058240402,0x404020081c0406,0x100401010080602,0x1c0e020101c0201,0x80407010080407,0x81202010143802,0x280407010082007,0x1c00070e0080c02,0x1c000603004001c,0x83807030180e07,0x1c1206030140406,0x182006038180c06,0x1c0e06030180e06,0xbc0e682981ca653,0x1c0e04038100e07,0x1c0e530381c0e07,0x1c181e0f01c1807,0x280e530381c1207,0x14c8e163b01c3c07,0x78d0530f14ca648,0x14c081e020783c2f,0x78081e0394c3c16,0x14c3c1e9e878d007,0x24180a050283c0a,0x300e0c0f078120c,0x10080a050783c07,0x281407179a0140a,0x301409050781407,0x28140a0601c0e0a,0x28140a4514ca60a,0x1cf40a0514c140a,0x1e80e073d14ca607,0x1e80e070381c0e07,0x240e07061e80e07,0x300e070381c1407,7]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_10 : List (List Nat) := [[w23,w101,w118,w147,w183,w188,w226],[w101,w118,w147,w183,w213,w227,w241],[w42,w101,w118,w147,w183,w213,w227],[w43,w101,w118,w147,w183,w213,w226],[w22,w101,w128,w147,w183,w213,w226],[w22,w101,w118,w147,w183,w213,w226,w232],[w101,w118,w147,w183,w190,w213,w226,w241],[w101,w118,w147,w183,w190,w213,w226],[w22,w63,w101,w147,w183,w213,w226,w241],[w22,w63,w101,w147,w183,w213,w226],[w22,w101,w118,w147,w176,w213,w226,w241],[w8,w22,w101,w118,w147,w213,w226,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_10 : LevelN true n100_T 7 n100_d7_10 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x1c0e070f01c3c07,0x240e1e038780e07,0x1c14070381c1807,0x1c467a0394ca607,0x10000501c0e07,0x18000600000901c,0x180e53030203806,0x180c1c0f0700c06,0x183c09030181406,0x281406030100c06,0x281409030180e07,0x28381c0e028140a,0x8380a0e028140a,0xc0202010100202,0x80402038081402,0x2c0407010140409,0x8020a050080c02,0x301809048180402,0x24120c048240402,0xc4a253d024200c,0x240a09088144a1d,0x200025048241225,0x94f4060301cf41a,0x2802c00009201209,0x582c02044f8ec02,0x582c7603818a73f,0x200018580216,0x8ec050b05808a0,0x202c1601cf80607,0xc2c09028080e02,0x5042c16a00267e02,0x180c0a0601c0e0c,0x781608010040007,0x50a7c020121ca606,0x21e86870e80c4e07,0xc001d000740203,0xc1002010200601,0x21c162005a1c3c03,0xca6060314e7a1e,0xc22050180c0a03,0x9d0e871021d0e1d,0x1cce71245000e0b,0x1c134604d168820,0x9e820a298941223,0x13828b250]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_11 : List (List Nat) := [[w1,w22,w101,w118,w147,w213,w226,w241],[w22,w101,w118,w147,w183,w204,w213,w241],[w13,w22,w101,w118,w147,w183,w213,w241],[w50,w101,w118,w147,w183,w213,w226],[w22,w101,w118,w147,w199,w213,w226],[w22,w101,w118,w147,w213,w226,w250],[w22,w101,w118,w147,w176,w204,w226],[w22,w101,w118,w147,w150,w213,w226],[w22,w101,w118,w147,w205,w213,w226],[w101,w118,w147,w183,w213,w214,w226],[w22,w101,w147,w183,w213,w218,w226],[w22,w101,w118,w147,w183,w213,w221,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_11 : LevelN true n100_T 7 n100_d7_11 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x1227e2504858461f,0x2c2828a18954816,0x1e04e1e0587a8e74,0x1c0c1aa32702c1f,0x2943c0b0402c1000,0x41400020001401,0x80e05010280e03,0x280a0a048081002,0x280c06050300e07,0x28102304020140a,0x84421108884420a,0x584221108844221,0x84420301a982c16,0x242d44048241209,0x8442a7a4d228a09,0x844221108842211,0x84431f540844221,0x252209a55140603,0x252209092481291,0x25229148a452209,0x245229148d2d2291,0x531229148a44e489,0x519229104d252291,0x252291092441291,0x8c460703a452291,0x8c46231188c2223,0x8c46160b0844223,0x244623118940623,0x3018090488c1209,0x2a84a25048241209,0x269a09048244a72,0x8c122304824129c,0x320138281409,0x1c000305004080a,0x814094e0280a0a,0x52c12090551c0408,0x281405048141209,0x280e0a030101407,0x28140703018140a,0x40180a05028120a,0x283a0305028140a,0x283e0910094120a,0x280a0904d301209,0xa0140a050281405,0x14c1674010081401,0xe4427a70080407,0x25048941204]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_12 : List (List Nat) := [[w22,w101,w118,w183,w213,w221,w226],[w56,w101,w118,w147,w183,w213,w226,w232],[w13,w56,w101,w118,w147,w183,w213,w241],[w101,w118,w173,w183,w213,w226,w241],[w101,w118,w147,w183,w213,w237,w241],[w46,w101,w118,w147,w183,w213,w226],[w101,w118,w160,w183,w213,w226,w241],[w101,w118,w147,w183,w213,w226,w246],[w101,w118,w147,w171,w183,w213,w226],[w101,w118,w147,w183,w213,w226,w236],[w101,w109,w118,w147,w183,w213,w226,w241],[w58,w101,w118,w147,w183,w226,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_12 : LevelN true n100_T 7 n100_d7_12 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x4140a140f01401,0x281409050281414,0x28200c05028340b,0x28140a0553c0402,0x28140aa809c140a,0x28142504824120c,0xecf20c3d0180c05,0x8041401004023b,0x2c1002010080201,0x804020394c381e,0x80402050081602,0x2c160b010082002,0x700008000083802,0x180c0003000003b,0x1ca6060f0ec101c,0x18381e0e0180c06,0x300c1e030280c06,0x80c06080180c06,0xc0202010100202,0x80402038081402,0x2c0407010140409,0x8020a050080c02,0x2c1406010281402,0x8041401004021f,0x708c02010080201,0x2c0402018080453,0x400402010081402,0x70040b0582c0402,0x80202010040002,0x80802008080403,0x808020381c0c07,0x140402018080e02,0x80e06038240402,0x80221010180e02,0x40402018080202,0x806020101c0802,0x81202028080a02,0x18040a0101c040b,0x1802000e0200002,0x1806060301c0006,0x180a0203008381c,0x180c0a050180c05,0x9c0c06090180e06,0x80405298183a05,0x68f4050480c0e09,0x1c0e7a3d1e8f47a,0x1c0e5329ac0527a,0x30180c3d01cf41e,12]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_13 : List (List Nat) := [[w101,w118,w123,w147,w183,w213,w226],[w13,w58,w101,w118,w147,w183,w241],[w58,w101,w118,w147,w183,w199,w226],[w58,w101,w118,w147,w183,w226,w250],[w60,w101,w118,w147,w183,w213,w226],[w96,w118,w174,w183,w213,w226],[w78,w118,w174,w183,w213,w226],[w47,w101,w118,w183,w213,w226,w241],[w101,w118,w147,w179,w183,w213,w226,w241],[w101,w114,w147,w183,w213,w238,w241],[w101,w118,w147,w180,w183,w213,w238,w241],[w101,w118,w147,w183,w208,w213,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_13 : LevelN true n100_T 7 n100_d7_13 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x14c0001000040e07,0x1c04070201c0e53,0x1c0e070381c0e07,0x1c1205060080407,0x1c0e070101c0e05,0x1c0c160301c0e10,0x1c0e070f0780e0a,0x783c1e0f5443c07,0x78160b0f01c3c1e,0x2cea21e0381c3c1e,0x78a6531394d6ab4,0x1e8f41e0f2d4a61e,0x14c0e072994c160b,0x14ca653298844253,0x30180c0381c4221,0x783c07060783c0c,0x1e846233d1e8427a,0x14ca621109e80e07,0x30f41e0381c4221,0x20c0601c180c,0x300e07038180200,0x1418070281c0402,0x1c0c07038400e07,0x9c0e07038180c0a,0x300e07060300f23,0x48c14008bc8c01,0x428010a0040804,0x70021429804280b,0x85e040a14c0214,0x1180846020988c02,0x11838532982c1653,0x88a0227918a61c,0x50041c0102c040b,0x14c160b29808281c,0x701653298703853,0x4080402004080b,0x40801020500801,0x7002530082c0253,0x980802010100801,0x2c1653020100804,0x10a61c02070a653,0x2c040b011940466,0x2ca6020e0083802,0x14ca61c0e14ca60b,0x404020102c380b,0x80402058081414,0x400402010080c02,0x180402008180200,0x18140205008040a,0xc141d0289c0406,0x180c16010080a06,0x1050e0001000,0x1d8101c030180006,0x78380623018a61e,0x780c0a030180c1c,0x4180c06020180c06,0x14c7653230ed6625,0x78001e5c8780053,0x788c1e23118a61e,0x583c080f0783c1e,0x28141c0f0ec3c1c,0x183c1e03018761e,6]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_14 : List (List Nat) := [[w30,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w183,w201,w213,w226],[w101,w118,w147,w183,w213,w223,w226],[w101,w118,w147,w170,w183,w213,w226],[w101,w108,w118,w147,w170,w213,w226],[w62,w101,w114,w147,w183,w213,w241],[w62,w101,w118,w147,w180,w183,w213,w241],[w101,w118,w147,w183,w213,w226,w253],[w101,w118,w183,w202,w213,w221,w226],[w19,w101,w118,w147,w183,w213,w226],[w101,w126,w147,w183,w213,w226],[w101,w118,w147,w183,w213,w226,w230]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_14 : LevelN true n100_T 7 n100_d7_14 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x281407008000001,0x180a1e010081405,0x281807030280a0a,0x490400a050140c06,0x4040200884140a,0x100401010080602,0x80405018080407,0x81609010080a02,0x1c0406010280407,0x80602008080401,0x1c0e02020080202,0x804020381c0402,0x1c1202010143802,0x80c020501c0402,0xc0401010080221,0x80e04010040402,0x80402118441002,0x14041c010080405,0x81602048080403,0x840406010280407,0x8c06230294ca621,0x1446110e88cb205,0x8c14231188c0a53,0x30462302814060a,0x28462305030a623,0x28100a030180000,0x14ca61e0f14ca608,0x14ca70729918ec76,0x14c0853298bca646,0x2f88c082314c1004,0x2814532994c8c53,0x940e250c894a625,0x2c100012afe1007,0x2492400030180200,0x2cf4060301cf40b,0x240c06028080c02,0x400c0b030180c0b,0xfc0c060301c0406,0x404020a0080201,0x28123f010085002,0x80a02048ec0402,0x2c0402058080402,0x8041001008041a,0x24041c010280402,0x40800048000601,0x4010090380c1207,0x241205050081802,0x80e0c038080c05,0xe4a6531c8e41406,0x2c161c0e0301809,0x44a030080c0601,0x14021d008080403,0x41801058040a01,0xc0402129e8021c,0x300a03048240605,0x1e8381c3d030160b,0x2c040b010240405,0x2c0a020e0083802,0x3012050e0141805,0x38080002c380b,0x844211000180c01,0x8047a030180e7a,0x140c0501018040a,0x180c06060280c06,0x180e06030400c0c,0x402]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_15 : List (List Nat) := [[w101,w118,w147,w183,w213,w226,w243],[w101,w118,w147,w183,w206,w226],[w101,w120,w147,w183,w213,w226],[w38,w101,w118,w183,w213,w221,w226],[w101,w118,w124,w147,w213,w226],[w101,w118,w147,w183,w213,w226,w240],[w101,w118,w146,w147,w183,w204,w226],[w101,w121,w147,w183,w213,w226],[w59,w101,w118,w147,w183,w226,w241],[w101,w114,w147,w183,w213,w226,w249],[w63,w101,w114,w147,w183,w213,w226,w241],[w63,w101,w114,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_15 : LevelN true n100_T 7 n100_d7_15 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x180c010002c1000,0x1e80c0603858f200,0x180c0501018040b,0x1c0406058181609,0x581029000200c06,0x58001c000581000,0x40000c00024000c,0xc06000002008,0x26520c040703808,0x304a25060302c09,0x24380c3d0180c7a,0x70200808070181c,0x302c1c030580c1c,0x240c0606030180c,0xc00013d0180c0c,0x80403008000601,0x40a01028043a01,0xc06008000200,0x940605040080408,0x30160b060140625,0x200405298180c25,0x83802058081602,0x141805058140406,0x2c0c060614c0c06,0x40402140040402,0x30040a010940414,0x80402058081602,0x83802080080402,0x941802010044a0a,0xc0605010300402,0x143a05028940605,0xc0a03018140a03,0xc0a0c0280c0a1d,0x444a03128140605,0x9418031280c4a05,0x140625018941825,0x300a0c028440a11,0x1e4f20c088142205,0x1e418c83587d900c,0x4001c04000f20c,0x840c09108000c06,0x18041c018180c07,0x280406028180a02,0x1c0c06030300c06,0x1d04a25030182406,0x70380c128301829,0x700c0606030381c,0x1e418cb3a030181c,0x400030080c0001,0x21d008080403,0x40001000040001,0x200402040000c06,0x30180304824060c,0x1e80c063d030160b,0x2c040b01024040c,0x2c1802030083802,0x30120603030180b,0x783c1e0582c0c06,0x1d80e0c038303c1e,0x78a6538694c8e76,0x103c1e178785e53,0x1ca61e3b14c081e,0x5483c7603878081e,0x30140a050781453,0x4001e0f0241809,0x8042f010040402,0x781608010100401,0x80553011d8a606,0x8040b510080425,0x81000008080c07,0x9c02000314ea877,0x183c0b04009a626,0x5e01130981453,0x118040200810001f,0x940e02050080808,0x844a1f510654477,0x1014460f01c0e1e,0x1d80001038188c06,0x988c00019d8021d,0x1d810783c0988c27,0x21cec0823009a802,0x2c400b3b078ee87,0x7c0c7629d483c76,0x284c3b1d94c8c06,0xaa89c1426]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_16 : List (List Nat) := [[w101,w114,w118,w147,w183,w204,w213,w241],[w13,w101,w114,w118,w147,w183,w213,w241],[w101,w114,w174,w183,w213,w226,w241],[w101,w114,w147,w183,w219,w226,w241],[w59,w101,w114,w147,w183,w226,w241],[w101,w114,w147,w180,w183,w213,w226,w241],[w101,w114,w147,w183,w204,w213,w241],[w13,w101,w114,w147,w183,w213,w241],[w101,w114,w147,w183,w210,w213,w226],[w2,w101,w114,w147,w183,w213,w226],[w101,w118,w147,w180,w183,w213,w226,w249],[w101,w118,w147,w182,w183,w213,w226,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_16 : LevelN true n100_T 7 n100_d7_16 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x2cf027253542828,0x9c161e058783e3b,0x1876be1309c3c1f,0x2000080001c0cbe,0x20161e05820164a,0x4027603d543c0b,0x40201010089402,0x100401010085e02,0x1d8a61c2982c0408,0x8140205809a802,0x640402128080402,0x700e020102c160b,0x2c940b239d8ec02,0x2c5e0b179e0f00b,0x78ec0b0202c080b,0x2c400b3b2f8ec0b,0x28140a05828160b,0x2c320b05894160b,0x2d7c070581c160b,0x783c1e0f078160b,0x14c8e763b01c3c07,0x785e530f14ca70f,0x14c081e020783c2f,0x14ea41e3b14c3c76,0x784a0a050283c0a,0x361af100f078321e,0x36c94da0100944d9,0x3483c000582c940b,0x5584e0b0582c001e,0x2c160b13878161e,0x2d7c0b6e0983c0b,0x180c0b0f02814dc,0xedc6e01c161e,0x2c0c06030197c06,0x2f80c06030181606,0x4a058001000,0x5543c0b0402c0c06,0x180c060582c1606,0x2c162512af80c07,0x1c4a0b000040001,0x943c1e058780e0b,0x816076b02c040b,0x2c161e0102c1602,0x1814020102c3c1e,0x40402030180e06,0x94042f008080404,0x940425010080420,0x80200030081602,0x940c1e058200402,0x3646005030181602,0x1406250e8144e19,0x2010240402]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_17 : List (List Nat) := [[w0,w63,w101,w147,w183,w213,w226],[w101,w118,w147,w192,w213,w226,w241],[w101,w107,w118,w147,w183,w213,w226,w241],[w101,w107,w118,w147,w213,w226,w241],[w63,w101,w118,w147,w180,w183,w213,w226],[w1,w63,w101,w118,w147,w183,w213,w226],[w13,w63,w101,w118,w147,w183,w213,w241],[w63,w101,w118,w147,w183,w210,w213,w226],[w2,w63,w101,w118,w147,w183,w213,w226],[w101,w107,w118,w147,w213,w226],[w63,w101,w147,w183,w192,w213,w226,w241],[w63,w101,w147,w192,w213,w226,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_17 : LevelN true n100_T 7 n100_d7_17 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x7402020154c3e02,0x80402018040402,0x2c040b011dc0487,0x83e77000040c02,0x1184e1623058ee02,0x5806753a8582c16,0x1183add0e80c3a03,0x1dd1046230582c46,0x58061f01a200619,0x8c2c230b0587616,0x582c160b0584623,0x801357138242c09,0x9c02000b0584009,0x14c0c08010083a05,0xc4b423b0080405,0x7c3ede3b814ee05,0x1d43e461387c8c1f,0x740a1d0187c0a75,0x5643f58a107c3ade,0x1188d2c029dc0a27,0x940621aa0948c46,0x37cac3b1d80c3e03,0x32b4276fb7dbe56,0xc00a562b1e41879,0x3800a16028242c05,0x7432033b00cecbf,0x2760100c0403,0x1a8731008000a16,0x200008100188c46,0x20000b0f56aae0b,0x1d2aa1e05820163b,0x1c0e0b060301229,0x2c161e31b84180b,0xc04030e81c761e,0x30180900004ec02,0x140a1e05804000b,0xc06050280c0a1d,0x140603028940605,0x141805018143a03,0x1406250280c0a03,0x142205088142225,0x440a11028300a0c,0x944a0c018940625,0x1e418031280c4a0c,0x31be560fb7c1879,0x44ea2ad9e41879,0x21eb802040740600,0x4f80c53058790f5d,0x1188c1f0fa1c0402,0x64ee772311ab61f,0x3743e1f2309c3e46,0xc3a030f80cea75,0xec775e0f875ba1d,0x57dc4e27121dc487,0x21eba87b15844f60,0x21c416510592c627,0x87]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_18 : List (List Nat) := [[w63,w101,w107,w147,w183,w213,w226,w241],[w63,w101,w107,w147,w213,w226,w241],[w63,w101,w147,w180,w183,w213,w226,w241],[w63,w101,w147,w180,w183,w213,w226],[w63,w101,w147,w183,w213,w226,w255],[w1,w63,w101,w147,w183,w213,w226],[w28,w63,w101,w147,w183,w213,w226,w241],[w28,w63,w101,w147,w183,w213,w226],[w63,w101,w147,w183,w204,w213,w241],[w13,w63,w101,w147,w183,w213,w241],[w63,w101,w147,w183,w210,w213,w226],[w2,w63,w101,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_18 : LevelN true n100_T 7 n100_d7_18 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x740627008004b5b,0x80476298181002,0x7c3f69b459ecd2a,0x7c8c462311ab61f,0x9c3e460fb784354,0xc3e033a9d43e46,0x7ed41d6f074061d,0xeedb68b3db04f6b,0x37dbedf0fb7c3e3b,0x7c4170105bedc27,0x90ee05fc484a1f,0x1d8073e01b95b202,0x400015fafecd5c,0x80402040081000,0x14c3c0b058780402,0x180c1e0f14c0c06,0x840571b3a1c0001,0x80403010040402,0x90e02010740401,0x805720102c0c0b,0x1dc040203080040b,0x8041d008080419,0x97e02010080601,0x2060102c040b,0x18944bf0100ad15d,0x21e540301009cc87,0x81001000000203,0x2c161e010081002,0x3990e5303018a61e,0x78040243a1ed287,0x9c4f74b98180c1e,0x2c8c1e1389c163b,0x2c4e0b7382c4e1e,0x2c001e5e878000b,0x3703e1e0582c160b,0x78160b6e02d8e0b,0x2c3c06035cc160b,0x8c0605b71b80b,0x2c0c0b030180c06,0x1020030180c06,0x554161eb758c1608,0x1800003182c0006,0x5d00c060582c1606,0x591d0630302c0c06,0x78161e0582c3d6f,0x2c000100004160b,0x8040b05b501602,0x78160b0f008160b,0x180c1e01008161e,0x97d75010180c0b,0xc0202010740202,0xaec02438080402,0x5c2ca0000818040b,0x18160201008161e,6]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_19 : List (List Nat) := [[w63,w101,w147,w183,w192,w213,w226],[w63,w101,w147,w192,w213,w226],[w63,w101,w107,w147,w183,w213,w226],[w63,w101,w107,w147,w213,w226],[w63,w101,w147,w176,w183,w213,w226],[w25,w63,w101,w147,w183,w213,w226],[w63,w101,w147,w183,w213,w226,w251],[w8,w63,w101,w147,w183,w213,w226],[w101,w118,w183,w199,w213,w226,w241],[w101,w118,w147,w183,w213,w226,w254],[w31,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w176,w183,w204,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_19 : LevelN true n100_T 7 n100_d7_19 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x21c06030180c0603,0xc061d01a1c0777,0x40003018040603,0x21d0e87438743a00,0x800603010200408,0x21c4e877121c4087,0x80168705de03c87,0xc065303018a61e,0xc06030180c0603,0xc0603bb80c0603,0xc06030180c0603,0xc06030e80c0603,0xc0603018740603,0x21d0e870180c0603,0x7d0e20438810e87,0x804087bc881c487,0x80408713a1dc487,0xd0e030180c4020,0x20301ddd0e03,0xc0003018043a1d,0x810030180c061d,0x2c161e0180c1002,0x7c3e5303018a61e,0x37c4020100803e1f,0xc060301b7c4e27,0xc07770180c0603,0xc06030180c0603,0xc3a030180c0603,0xc06030180c0603,0xc06030180c061d,0x803e1f0f87c0603,0x37c4e276f8804020,0x7c3edf100804020,0x8040201008040df,0x7840200f00c401e,0x2000094ca668,0x78160b01020041e,0x2d0e1e030183c1e,0x78401e0f0783c0b,0x83c01000000203,0x783c1e0582c1002,0x810e20438780c06,0x20168705878a653,0x9c0c060189d0e00,0x70000603004001c,0x180c06438080c02,0x5e80c1e030780c53,0x180c200302c0c06,0x18000601818ee06,0x14c0c1c010080c01,0x200c060f0181606,0x180c000e09c4e00,0x500401008c40c87,0x4c80402008040402,0x14c381e059180544,0x80402010140402,0x8040201028040b,0x2ef61c058080410,0x8380201008160b,0xc0401010080200,0x5166604010040402,0x804040101c3c0b,0x80a020100c0403,0x181602048080413,0x804100102c0c06,0x1010180407,0x81007018780e01,0x300a09010140a02,0x140c06050300e02,0x2cc3c1e2994dd6ea,0x78a6532694dd84d,0x51a6889298783c1e,0x5ec3cdc0f0783ca3,0x2c46230f079b81e,0x79b8dc0f0183c0b,0x3c1e0f0783c1e]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_20 : List (List Nat) := [[w101,w118,w155,w183,w213,w226,w241],[w101,w118,w147,w183,w213,w226,w244],[w101,w118,w147,w183,w184,w213,w226],[w25,w101,w118,w147,w180,w213,w226],[w49,w101,w118,w183,w213,w226,w241],[w101,w118,w147,w180,w213,w226,w251],[w101,w118,w147,w183,w211,w226,w241],[w101,w118,w150,w183,w213,w226,w241],[w101,w118,w147,w180,w213,w226,w255],[w101,w118,w147,w180,w183,w204,w213,w241],[w13,w101,w118,w147,w180,w183,w213,w241],[w101,w117,w147,w183,w213,w226,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_20 : LevelN true n100_T 7 n100_d7_20 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x80414010040277,0x1dc8c02010080201,0x2c04020114c3816,0x400402010081402,0x2c0409010080402,0x400020e008160b,0x80403010040402,0x80e163c8100401,0x80602018080404,0x81202010080a02,0x1c0402058181612,0x4a6530b1dc0406,0xc0e1e038000200,0x81205010300408,0x300e02029e43c07,0x83c1e050180c0a,0x180c050282c1602,0x1c0e072994c4a25,0x202801010080407,0x180402010081602,0x40010010080402,0x182c77010080206,0x81202010080453,0x701000010180c0b,0x180c02010281400,0x180d7c030300c53,0x1203800040000c06,0x580c00000180000,0x203812030000c06,0x640c25298182c77,0x78397a031dc0c06,0x14c0c1c030180c1c,0x240c06be0181806,0x180c0c030782406,0x80201000180c1e,0x80401030080414,0x8460611cd41002,0x804060102c0402,0x80a02010400402,0x4060302c0402,0x2211002010080401,0x5f8057d010080402,0x80c02015fc040b,0x783c0b650586864,0x120040100800c879,0xbc0401008180402,0x200404010040402,0x804040101ca606,0x18040b0100c0476,0x80425010080402,0x1c0402058181609,0x406]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_21 : List (List Nat) := [[w64,w101,w147,w183,w213,w226,w241],[w101,w118,w147,w183,w212,w226,w241],[w101,w120,w147,w183,w213,w226,w241],[w101,w116,w147,w183,w213,w226,w241],[w1,w28,w101,w118,w147,w213,w226],[w28,w101,w118,w147,w183,w204,w213,w241],[w13,w28,w101,w118,w147,w183,w213,w241],[w2,w101,w118,w147,w183,w204,w241],[w13,w101,w118,w147,w183,w210,w241],[w101,w121,w147,w183,w213,w226,w241],[w101,w115,w147,w183,w213,w226,w241],[w101,w118,w147,w181,w183,w213,w226,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_21 : LevelN true n100_T 7 n100_d7_21 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x14cee16010200001,0x640402018080606,0x80427010040802,0x80403010040206,0x18040b010740401,0x80416010080402,0x2c0402058181609,0x1200401008000406,0x580401008180402,0x200412010040402,0x640425298182c77,0x2c0572011dc0402,0x300402010080c02,0x4804090100afe02,0x1816020102c0c0b,0x84e02008040002,0x80602008040c02,0x7c10020e8080202,0x808021294c0c1f,0x81602018080602,0x80a02010080406,0x8040b0302d0e02,0x80201000080c0b,0x80201030080514,0x8080200808042f,0x80e53030781608,0x806023b0080404,0x8040201018040b,0x2c0c0b510080405,0x5804020301c0402,0x8040201008057e,0x4a25030081602,0x14c0c08010080401,0x3c02d73773c43c0b,0x371b8f0ba2942c1e,0x601b8ce6e371b8dc,0x3a400dc6e0583cdc,0x3a400dc6e135b8e9,0x3703cb404371b8dc,0x3703cdc6e079b8dc,0xc06030180c06,0x1800002682c0008,0x180c1e058201606,0xc0b0302c160b,0x180402138080201,0x40402018080201,0x183e1f040083a02,0xc0402020084a53,0x80c02058080602,0x240402060080402,0x1816020102c0c0b,0x89402008040002,0x85e02008040c02,0x2c1002020080202,0x808020394c0c1e,0x8160201808ec02,0x81802010080406,0x8040b0302c1202,0x946005320080c07,0x80409010080b76,0x1e41980]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_22 : List (List Nat) := [[w57,w101,w118,w147,w183,w199,w213,w226],[w11,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w183,w199,w204,w226],[w48,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w183,w211,w226,w250],[w101,w118,w147,w149,w183,w213,w226],[w101,w118,w147,w176,w183,w218,w226],[w44,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w183,w213,w224,w226],[w101,w118,w147,w183,w211,w224,w226],[w101,w118,w147,w183,w213,w222,w226],[w101,w111,w118,w147,w183,w213,w221,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_22 : LevelN true n100_T 7 n100_d7_22 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x740607088585201,0x180206000180402,0x2804020301c0c53,0x1c0c06028181206,0x402060180c13,0x7983489b8003808,0x718029030180402,0x526705329870381c,0x70381c0e030a6a3,0x31b81cbd871b853,0x3700c066e020381c,0x8080101008160b,0x1c04080100c0202,0x80a02048080402,0x2804060102c0407,0x2e9539010080232,0x2c161c05818047a,0x180c00000701000,0x18f47a492492400,0x30380603070f406,0x181809030181806,0x840c060308c0c06,0x80602008080401,0x80407020080202,0x80453058842208,0x140c020102c0405,0x80e02058081202,0x94161c01018040a,0x944a2512aa4d025,0x30194c04a441291,0x956ca312a8c4623,0x2522255b0944a25,0x80423118492209,0x80601010080801,0x2404020101c0408,0x81602038080a02,0x80401460280406,0xa4160b03008468c,0x80201008080401,0x2bc0802008080403,0xc04020394c1616,0x8040205808040c,0x240402028700402,0x80e0201040040b,0xa4040601028161c,0x7010537a8703816,0x2bc241c000700016,0x2bc381c1294d5e16,0x70381c06070380c,0x24381c06070381c,0x180c1c058703808,0x8020201004521c,0x1e40802008080403,0x240403010080f4d,0x14380201008040b,0x1c0402058240402,0x9c022801018040a,0xec0402050105f25,0x804530e00ca60b,0x402]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7_23 : List (List Nat) := [[w101,w118,w147,w177,w183,w213,w221,w226],[w26,w101,w118,w147,w183,w213,w221,w226],[w82,w118,w183,w213,w221,w226],[w101,w111,w118,w183,w213,w221,w226],[w14,w101,w118,w183,w213,w221,w226],[w101,w118,w177,w183,w213,w221,w226],[w101,w118,w183,w213,w221,w225,w226],[w15,w101,w118,w183,w213,w221,w226],[w26,w101,w118,w183,w213,w221,w226],[w101,w118,w147,w151,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l7_23 : LevelN true n100_T 7 n100_d7_23 :=
  levelStep_fast (nl := 139) (nx := n100_x6) (hintWords 512 7 [0x24040c180164c64,0x240402048080402,0x5a4ef9028300402,0x47802010080412,0xf0023c008a07827,0x50020105804a601,0x9e76010e004a614,0x604a60b0594c4f50,0x14c381c2989c0402,0x805822982c1653,0x816530e070a783,0x70161c0594c1602,0xa0143c008083802,0x9c140a050501401,0x301409050080581,0x30140a6482c140a,0x88140a050ec1410,0x2c4a0a0a028140a,0x28140a01008140a,0x40402140040402,0x300409010280414,0x80402058081602,0x8040105028040a,0x44a25010280402,0x94158232030023c,0x2c160c01008180a,0x28381c05024180c,0x8023f06008040c,0x404020a0080202,0x610040a048fc5002,0x81827010ec0402,0x40040b010240402,0x8041a0102c0402,0x4040201070040a,0x940414008080428,0x81602060081402,0x28041c01008040b,0x84a0c010080225,0x4123c008081802,0x30040205024760a,0x70140c06030160b,0x3306f91f8fc141c,0x80401108081802,0x802020100c0401,0x242203010080e04,0x240405010140402,0x81402038081602,0x406]) n100_cfg n100_l6 n100_len6 rfl (by decide +kernel)
def n100_d7 : List (List Nat) := ((((n100_d7_0 ++ (n100_d7_1 ++ n100_d7_2)) ++ (n100_d7_3 ++ (n100_d7_4 ++ n100_d7_5))) ++ ((n100_d7_6 ++ (n100_d7_7 ++ n100_d7_8)) ++ (n100_d7_9 ++ (n100_d7_10 ++ n100_d7_11)))) ++ (((n100_d7_12 ++ (n100_d7_13 ++ n100_d7_14)) ++ (n100_d7_15 ++ (n100_d7_16 ++ n100_d7_17))) ++ ((n100_d7_18 ++ (n100_d7_19 ++ n100_d7_20)) ++ (n100_d7_21 ++ (n100_d7_22 ++ n100_d7_23)))))
theorem n100_l7 : LevelN true n100_T 7 n100_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n100_l7_0 (LevelN_append n100_l7_1 n100_l7_2)) (LevelN_append n100_l7_3 (LevelN_append n100_l7_4 n100_l7_5))) (LevelN_append (LevelN_append n100_l7_6 (LevelN_append n100_l7_7 n100_l7_8)) (LevelN_append n100_l7_9 (LevelN_append n100_l7_10 n100_l7_11)))) (LevelN_append (LevelN_append (LevelN_append n100_l7_12 (LevelN_append n100_l7_13 n100_l7_14)) (LevelN_append n100_l7_15 (LevelN_append n100_l7_16 n100_l7_17))) (LevelN_append (LevelN_append n100_l7_18 (LevelN_append n100_l7_19 n100_l7_20)) (LevelN_append n100_l7_21 (LevelN_append n100_l7_22 n100_l7_23)))))
def n100_x7 := toC16 n100_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_len7 : 286 = n100_d7.length := by decide +kernel
def n100_d8_0 : List (List Nat) := [[w101,w118,w147,w183,w213,w226,w238],[w8,w101,w118,w147,w183,w213,w226],[w58,w118,w143,w147,w183,w213,w226],[w118,w143,w147,w183,w213,w226,w238],[w62,w118,w143,w147,w183,w213,w226],[w118,w143,w147,w176,w183,w213,w226],[w118,w143,w147,w178,w183,w213,w226],[w8,w118,w143,w147,w183,w213,w226],[w118,w143,w147,w183,w204,w213,w226],[w13,w118,w143,w147,w183,w213,w226],[w51,w118,w147,w183,w213,w226,w238],[w51,w62,w118,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_0 : LevelN true n100_T 8 n100_d8_0 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 512 7 [0x2000030400c000a,0x101d000700003,0x8000780008,0xc0c03000000c06,0x28380a018000606,0xc14030500c1408,0xc0c14018283c0a,0x70100301828060a,0x2838080e0783808,0x581415050183e06,0x783e0a018180606,0x280c06050784220,0x28060601818220a,0x40140a030181412,0x18260a080180606,0x180805018180604,0xc46040300c0a04,0x7022060208c0606,0x500a160e0440c24,0x4c0c13060400c14,0xa1209018200c,0x1c05000840a21,0x140a05028900005,0x180c05000140005,0x440a080e0701000,0x944a0c028844623,0x700a2303018460c,0x7038080e0300a23,0x300a0c028700c06,0x502423090182805,0xc0607118180c0c,0x1c06250181c0625,0xc4a1f0380c4a03,0x942407018944c07,0x940803038840e03,0xa00e031289c0e03,0xc0e030380c0603,0x1c06071281c4a07,0x1c06070980c0e03,0xc06030187c0603,0x1c06251280c0625,0xc0603018940607,0x800e25128643225,0xa84c1f150a44a07,0x944a210381c4225,0x944007128a84a19,0xc14030180c0e29,0x28060a01828060a,0x50030500c1403,0xc06030500c1403,0x6030000c001f,0x30000c0003,0xc0000018000003,0x840600018000600,0x804020100843219,0x283e0a0007c000a,0x7c14030000c0026,0xa100844021,0xc000300084140a,0x28140000028240a,0x4c14030000c0029,0x2806030500c0800,0xc06030500c0603,0xc060a0f80c060a,0x6424030180c1426,0x29f4210180c060a,0xa406030504c0603,0x28060301810060a,0xc140301828060d,0x28060a018341403,0xc14030500c1403,0xc06030187c0628,0xc06030180c0603,0x2806030180c1403,0x804020108643221,0xa014280f8a01420,0xa0500a100844021,0x84420a140a0140a,0x104a21128844a29,0x8408257d8840625,0x944a211280c4a0d,0x944a21128944a21,0xb85221128844a21,0x485e25148485212,0x844a03128bc6003,0x4c2425128a42412,0x844a12148485225,0x944225130846221,0x942613128942412,0x4c2625150b8622a,0x3f04228128482425,0x4c2425140844225,0x942425090942625,0x3c2625098a44a12,0x841421050502814,0x28080a01828080a,0x941425050941403,0xa0140a050284a0a,0xa01428090a02433,0x94060a140c00612,0x945012128942412,0xa0500a050a0240a,0x484a28050985034,0x284a2a150944a12,0x284228128285028,0xa44a130504c4a28,0x944a2512848240a,0x481428128a02412,0x94080005094500a,0x844a03003f40621,0x600178001a04,0xd84221000bc0003,0xa05025130844200,0x942600098944200,0x384221090480029,0x944225108944225,0x944a25128944225,0x4824140000025,0x480021128900036,0x2a000940019,0x942412128000000,0x28128a85425,0xa04a25128944a28,0x4a28090482400,0x8014140a0505000,0x284a0a12828400a,0xc14040500c1404,0x28140a128284a0a,0xa02628098dc500a,0x4c500a128a02625,0x3f850281405c5003,0x284a1309894060a,0x947239128285013,0xa1fe281d0a0500a,0x4c4a28050605026,0xe8500a14894262a,0x484a28050a01428,0x945225090284225,0x284a28050945425,0x4c2613050a45025,0x260a140945013,0x104a030000c4a04,0x600018005e00,0xa4002a148a4002f,0x2425108005429,0x5028128844a12,0x804a29200a42613,0x944a25128944025,0x4a29128945425,0x5200208a45000,0x4a00148004a29,0x940000000000013,0x942613128948442,0x9454280010c0028,0xa00000128944a25,0xa02613098005025,0x2010030400c0603,0x200608018203e08,0x2006080500c1003,0x20060801828060a,0x2014030500c1403,0x28060a01828060a,0x28060a0a00c1403,0x2032080180c1403,0x201420040801021,0x202c0a0f828101f,0x80421f0500c1003,0x281408040284021,0x5814030400c1021,0x20400a05020100a,0x1014200500c1003,0xc06030180c1403,0xc06030180c060a,0xc06030f80c0603,0xc14030180c0603,0xc060a018280603,0xc060a0f80c060a,0x642c030180c1416,0x2a00210180c060a,0x800603050800603,0x28060d05010060a,0xc1403068280603,0xc14030500c1403,0x64421401828060a,0x284020100804219,0x804214050503e14,0x2814140a0284021,0x282814]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_1 : List (List Nat) := [[w51,w118,w147,w178,w183,w213,w226],[w8,w51,w118,w147,w183,w213,w226],[w118,w140,w147,w183,w213,w226],[w89,w106,w118,w147,w183,w213,w226],[w56,w89,w118,w147,w183,w213,w226],[w89,w113,w118,w147,w183,w213,w226],[w89,w118,w147,w183,w213,w226,w238],[w5,w89,w118,w147,w183,w213,w226],[w62,w89,w118,w147,w183,w213,w226],[w89,w118,w183,w213,w226,w241],[w89,w118,w147,w178,w183,w213,w226],[w8,w89,w118,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_1 : LevelN true n100_T 8 n100_d8_1 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 512 7 [0x142814028a02814,0x140805018146614,0x140a05028100a03,0x142805128142805,0x100a2105084140a,0x14060502028060a,0x941425050141425,0x50280505028140a,0x840a14028582833,0x284a16200940a21,0x144214028282814,0x1004a14028804a14,0x940a2502850280a,0x501414028504214,0x14060505094280a,0x100a03028100a04,0x140825018140625,0x581021028901021,0x804a21028502805,0x584208220944205,0x14100e028841c21,0x140a19028144808,0x200a25029000a21,0x141025108201005,0x944a05108944a21,0x142808040944a25,0x941040040141021,0x144a05040201008,0x842821040500a25,0x380614040204a14,0x60062f018605e0e,0xbc060e17838062f,0xc5e031780c5e03,0xbc30031780c302f,0xc5e031780c5e03,0x1148a26018bc062f,0x604c0f100804c18,0x80400f138604d01,0x804e45811144e45,0xbc5e0501814400f,0xbc0a0e1780c0b03,0x10062f028bc0605,0x140a2f028140804,0xbc5e05178bc0a2f,0x105e2f028bc5e05,0x144c2f178145e2f,0x140603028585e2f,0x1485e2f028805e2f,0xbc5e05820bc2805,0xc06030200c0814,0xc0803028bc0816,0x140604018100604,0x802c26028588a16,0x982d05130584c16,0x1142c050b1480a26,0x9c2d06029142c05,0xc0a0302880a420,0xc0603018140605,0xc06052280c0605,0xc06051780c0a16,0xc0a200180c0a20,0x142803018148a03,0xc0603018140603,0xc0a05028140a1d,0xc06050180c0a03,0xc06030180c0605,0x5806030180c0605,0xc06030180c0603,0x802c050b0580a03,0x7c2c270f8584016,0x580a16028580a1f,0x14c4020100802c05,0xc07070a0502803,0xbc06030a14c1c14,0xc08040200c2803,0xc2814298500614,0x14c06140a14c2853,0x14c2853178500814,0x50a61429c204c14,0x14c2c140a14c3016,0x50a614299142814,0x16828530a14c1e20,0x14c5e040180ca709,0xc0803020980653,0x500603298100653,0x114a64f0194c2804,0x14ca6532994ca653,0x13c405329850a614,0x14ca6530a050a653,0xc100301820a653,0x2006080e80c1003,0xc06080180c1003,0x2006080e00c3808,0xc10030e00c3803,0xc0603040703808,0xc06030180c0603,0xc06030180c3814,0x70101c040701003,0x4284e1f0e0703808,0x702c1c0f8703e1c,0x80401f0e00c3803,0xc281c0e0504020,0x5806030e00c390b,0x7040030a0703814,0xbc38200180c3803,0x4305e2f0400c3803,0x101c03178205e1c,0x704c1c178702814,0x585e2f0e058382f,0xbc5e1c228bc5e1c,0xc3827178bc3820,0xc5e081780c1003,0xbc102f040100808,0x205e2f040bc5e08,0x70102f040705e1c,0x10060401810101c,0xc38140200c0803,0x70101c040500603,0x9c381c0e0203808,0x1149e20278704c1c,0x7038140a0703814,0xca6030180ca614,0xca6030180c0603,0x14c06538687c0653,0xc0603298602c03,0x43806030194c1c16,0xca6202980ca70f,0xc06140194c4053,0x7406030180c0603,0xc06530180c0603,0xc06032980ca603,0xca6530f80c0653,0xca6030180c0603,0xc06030194ca603,0x14ca645298982803,0x503e532994ca653,0x80a61429850a710,0x14ca6140a14ca620,0x5202270a14ca653,0x509014240504e4d,0x50284d268509a5a,0x4449a4d26850284d,0x168b44d139204f05,0x44028278509c2827,0x1362a278a09e2712,0x522c480a120b45a,0x1689a14244609117,0x1689a5a268509a5a,0x144e1402970b85c,0xc0a280a0502814,0x142805018142805,0x142814028140a05,0x14c0a140a0142853,0x500a162994c9e14,0x140605178500614,0x14c9e5a298149e4f,0x14c2805298502853,0x60281629c642833,0x14c0a16298142805,0x14c28532994ca653,0x500a0e0a014a614,0x14cb4530a0144053,0x50a6050b0142814,0x14c28530a0142816,0x380a030294ca653,0x13c5e05018141c05,0x580a2f2780c0a03,0x142c1c12014481c,0x14405a220142814,0x142c160e1108820,0x38104f070160427,0x1680a05028140a24,0x383805070380a0e,0x20381c040381005,0x13c0a0e2793e0c05,0x50381c0a09c9e5a,0x203808028203805,0x70481c8b070381c,0x7028050b0142c05,0x7038140a0582816,20]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_2 : List (List Nat) := [[w118,w133,w147,w183,w213,w226],[w74,w106,w118,w147,w183,w213,w226],[w74,w118,w147,w183,w197,w213,w226],[w22,w74,w118,w147,w183,w213,w226],[w56,w74,w118,w147,w183,w213,w226],[w74,w110,w118,w147,w183,w213,w226],[w58,w74,w118,w147,w183,w213,w226],[w74,w113,w118,w147,w183,w213,w226],[w74,w118,w147,w183,w213,w226,w238],[w5,w74,w118,w147,w183,w213,w226],[w62,w74,w118,w147,w183,w213,w226],[w74,w118,w147,w176,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_2 : LevelN true n100_T 8 n100_d8_2 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 512 7 [0x100618020603003,0x100604018103003,0xc08030200c0803,0x101c030200c1e04,0xc08030200c0803,0x194ca26018100604,0x604c18100804c18,0x9cca20104684e26,0x823820139963665,0x123a04020100804,0x100804020600804,0xbc0804020100804,0x100804020100804,0x100804020100804,0x980804020100804,0x7408040b0100804,0x100804098100804,0x10091e020100829,0x100804020105004,0x100804020102404,0x100804020100804,0x584c30091942430,0x982c260b0982c26,0xc0ca121804a3e30,0x14a4212900c0ca12,0xc060301810a522,0x103a040180c0604,0x10061d01810081d,0x103a040e8103a1d,0xc080302074081d,0x740604020480804,0xc0803020743a03,0x482412018100604,0x74061d018583a12,0x582c160b0582c1d,0x480804020582c16,0x482412090482412,0xc261d0e80c521d,0x48c3a1d018a03a1d,0x1041241009c3a03,0x100925020100804,0x1008040c0100804,0x1008040b0100804,0x1008040e8100816,0x1008040203c2604,0x124e04020124c29,0x100804020a00804,0x10082f020100804,0x100804020100804,0x100804020100804,0x100804020100804,0x100804020102404,0x482412090100804,0x582c160b0582c12,0x482528090582c16,0x4a42412090482412,0x100673959ce5412,0xc08040e80c3a1d,0xcca1d0e80c3a1d,0xc0804020583a1d,0xa43a1d0184c3a1d,0x743a03328743a03,0x1006030180c0828,0x74081d0200c0603,0x103a040e8103a04,0x1008030200c081d,0xc0812020103a03,0xc00604018100604,0x7c2c200b0c02412,0xc024300f8583e16,0x804e12180486012,0x1008040214c412c,0x10a61802010092d,0x100804020100804,0x14c0804020105e04,0x14c08042994c0804,0x98a604298100804,0x1008530b14c0853,0x10a66502010a612,0x10a72e29810a61d,0x100853298105053,0x102604020100804,0x14c080429810a604,0x14ca65329994a666,0x4ca6532994ca653,0x14ca6663294ca613,0x743a042994ca653,0x743a03020103a53,0x14c3a530f94c3a53,0x74a6120e874a616,0x74a6040214e5e1d,0x1050530e94e6053,0xc06040180c0603,0x74a61d020740803,0x103a530e94c081d,0xc08032994c0853,0x103a030214c0604,0x98a6040194c2604,0x14c3e532994cca53,0x14ca6532994c5253,0x194a6530784c2629,0xa4a60f2994ca731,0x4c8080402010a653,0x1008530c0100804,0x100804020100804,0x10a604020100814,0x10a6040214ca604,0x9808530214c0804,0x602c0429810a733,0x100853090100853,0x3c260429810a665,0x14e68290214c0853,0x10a653020103a04,0x10a604020100826,0x10082802010a604,0x14ca665299980853,0x14ca6532994ca653,0xa0505329998ba53,0xc00532994ca653,0xc06080200c0003,0x3a000e8003a00,0x7400000e800001d,0x8000e8000800,0xc08080e070101d,0x100604018100604,0xc3a03020005004,0x2038080e0203a1d,0x3e000e070101c,0x3a000b0703e1c,0x19440209a87c381d,0x26c1d140000028,0x50120e874001d,0x3a00148745000,0x8040004c3a1d,0x100137020100004,0x1008040c0100800,0x700800130700800,0x100012020100016,0x260402000ca04,0x3a04000a40804,0x101004020000804,0x10000400010002f,0x200000000000800,0x10080402020381c,0x804020100804,0x203808140100804,0x381c04070101c,0xa0ca662e9983800,0xa00000140a00000,0x103a530e8740853,0x14c3a530e8740604,0x74a61629874a61f,0x743a539c0483a1d,0x4ca61d29cea721d,0x1008531494c3a53,0xc08030180c0604,0x14c3a040e8100603,0x103a1d2994c081d,0xca6530f8103a53,0xca6030200c081d,0x103a030214ca604,0x14ca665298985004,0x14c3e532994ca653,0x14ca6201014c5053,0x14ca6532994c5028,0x58cc29094685212,0x4852300214c1c29,0x482412090a4a604,0x485253298482653,0x10a6162994ccc53,0xc03a53021983a66,0x4ca63094048251f,0x19a6a531494c260f,0x58a62e29858a653,0x14ca612298c05253,0x14ca6532994ca653,0x14c24122984c2613,0xa0a62929ceca628,0x48a6130984c2412,0x14c5253298c02453,0x3ca653]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_3 : List (List Nat) := [[w25,w74,w118,w147,w183,w213,w226],[w74,w118,w147,w178,w183,w213,w226],[w74,w118,w147,w183,w213,w226,w251],[w8,w74,w118,w147,w183,w213,w226],[w27,w74,w118,w147,w183,w213,w226],[w74,w118,w147,w183,w204,w213,w226],[w13,w74,w118,w147,w183,w213,w226],[w101,w118,w175,w183,w213,w226,w241],[w101,w118,w147,w168,w183,w213,w226],[w32,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w172,w183,w213,w226],[w33,w101,w118,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_3 : LevelN true n100_T 8 n100_d8_3 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 512 7 [0x482453090480853,0x74a61d09010a604,0x14c2c530914c0812,0x14c241209058a612,0x14e78530914c5212,0x48ca12090a0a612,0x482416090482412,0x14ca6120914c2412,0x58a6530b14c2412,0x14c241209048ca12,0x14cca652994c2613,0x14ca65329848a612,0x48a6532994ca653,0x48a613090482412,0x48a6532994ca612,0x502828140484e28,0x10242818010a614,0x14c2412090485053,0x14c24282994c2428,0xa008530b14ca666,0x48601d29810501d,0x14ca6662e94c6012,0xcca6282994c5028,0x48a6301414c2c53,0x14ca6532994ca653,0xa0a624140c0a653,0x14c52530994c2653,0x48a6300914c2412,0x14c2453140c05012,0xca120014ca653,0x480016090202412,0x2400090002400,0x480004000000000,0x703808090000800,0x482412091942408,0x2832974ba65,0x10001d000102428,0x2038080e0203a12,0x7000000e070101c,0x702400090002c1c,0x482412090482416,0x482412090480028,0xa42428000005012,0x482400090027a12,0x24240003c2413,0x100024000900004,0x1983a000e9980800,0x9000240e0580004,0xa40028140c02c1c,0x533e09800265d,0x90011b120002412,0x2400070381066,0x24001740012,0xc0101c0e0200000,0x174cc30948482520,0x205000000a26266,0x70101c04070101c,0xc024300e000001c,0x482412000a06012,0x10a628000005028,0x14c08120914c2412,0x10241d298742404,0x14c24530b14c2453,0x14c2453090482416,0x48a62929848a613,0x482412328482428,0x482412090502412,0x482453298482453,0x4824162994c2c53,0x14ca65d2e94c2412,0x14c24530914c5028,0x14ca6532994ca653,0x48a65309048a653,0x14ca628090482412,0xa026271404ca653,0x4c50130a0502828,0x4fc502814010a628,0x14c50530c0a00813,0xa0a6282984c5013,0x14ca6741414c2628,0x10a6279509e4227,0x14c3a53020a03a28,0x14c50282994c2613,0x14c5053299d0a674,0x60501629d005037,0x14ca65d2994c5053,0xa0a6531b94ca629,0x14e8228090a05053,0x14cba13098a4a612,0xa45053298a05053,0x14c50132984c2653,0xa400040004ca628,0xa40800020005200,0x58000414874001d,0x2c1c14800ba1c,0x1745212000485229,0x2613000a05053,0xa41029148023829,0x4c0029000a4005a,0x2900000a600,0x49244080e0701029,0x14c265d0994e592b,0x70105300000a629,0x7038080e0203808,0x4ca65d0e0008200,0x14ca6000014ca613,0x450132984c0028,0x500246138044e46,0x9c0214010089a27,0x416013a804ea01,0x1d4a6013a8700253,0x1182e01010084e01,0x14c8c76231d84e27,0x708c1c2994c160b,0x80542021d88c53,0x8ee021309c8c04,0x70041a05868040b,0x5004260e0082826,0x1004020a8541a02,0x14ca60b0594c2802,0x1dc0402a194c381c,0x2c17440e02c4e53,0x144c260e02c0402,0x980a25108144203,0x140605130740a1d,0x140a040280c0a04,0x1418050e8140a05,0xc4a03128740a1d,0x140825018940805,0xc0a25018940a03,0x940625060944a0c,0x48220d088440a03,0x142219088140805,0x982c0c3c9e41811,0x400a03018144c16,0x14200c09814260c,0x50221102d142214,0x14320c028302205,0x1e41811088143211,0xc060101808f20c,0x3806030080c0417,0x1432030100c0625,0x8260b080082203,0x9c3803010401603,0xc06010a0700602,0x80403008940601,0x40a01028043a01,0x14c021c00830020b,0x940605018080425,0x30160b060140625,0x440405298703825,0x83802058081602,0x14180505814041c,0x2c380b0614c0a1c,0xc4a20018a40625,0x4018290e82c1620,0x30200c0182c080b,0x30160b060301209,0x2c16253d0783c7a,0x101603058401803,0x30180904830200c,0x78f4100602c060b,0x2c400b0802cf41e,0x2c120b060401613,0x1e8200b05880160b,0x4816100602c3c0b,0x40200b0882c200c,0x2c200c1002c200c,0x24180c0582c1814,0x8160c05830120c,0x40041b018400210,0xc20250700c2001,0x4818100107c2002,0x40200b088302002,0x702002138702002,0x9406010180c0214,0x43a01010080601,0x30020b008300209,0x804253d0043801,0x2c180c048241803,0x30f41c0e1e8180b,0x81602058081202,0x2c160c01070041c,0x2c18090e070180c,0x161c]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_4 : List (List Nat) := [[w101,w118,w147,w183,w213,w226,w249],[w6,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w175,w176,w183,w213,w226],[w8,w101,w118,w147,w175,w183,w213,w226],[w13,w101,w118,w147,w175,w183,w213,w226],[w101,w118,w147,w159,w183,w213,w226],[w101,w118,w147,w183,w213,w226,w229],[w36,w101,w118,w147,w183,w204,w213,w226],[w13,w36,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w169,w183,w213,w226],[w67,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w183,w213,w226,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_4 : LevelN true n100_T 8 n100_d8_4 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 512 7 [0x400030080c0001,0x21d008080403,0x40001000040001,0x380603008000c06,0xc0601018080602,0xc0608010081017,0x14c3c0b058780603,0x1ec06030194c0c06,0x2c040b010200408,0x7c0402030083802,0x18a61e0582c3c03,0x806020880ca606,0x2c0c060f0480603,0x2c200201808200b,0x606018980c13,0x100c03000100c04,0x180853018180653,0x503804030343816,0x14c24060914c2206,0x4c0c130f0400c11,0x100301818201e,0x4c08000981026,0x100004098001c,0x180c0000020001e,0xcf8080e0701000,0x14c3c2001878067c,0x701003298180606,0x7038080e0783808,0x803c260e0184c06,0x78a6060314c3c20,0x14ca621108780c06,0x14c240529838a605,0x14c4a53008100229,0x10065329884a625,0x944a53340844253,0x14ca6530114c0453,0x14ca603298082005,0x440a53080140426,0x14c18050c824a609,0x2cf41e0f1e81853,0x14c381c2994ca60b,0x4a6532982c1621,0x1038030e0043804,0x4438060e008041c,0x7006020300c041c,0x2c161c298704c1c,0x703821108703853,0x700005000383805,0x70101c0e0704a36,0x70381c0e0704221,0x1432230e0702205,0x180c1c0e1e4380c,0x10021c10870381c,0x70081c01870021c,0x70201c030700402,0x703810010180602,0x14c38210e058381a,0x20381c10080160b,0xa438000e0001e1c,0x16c38080e0703825,0x72881c058703853,0x70181c04870180b,0x703806030703853,0x10520403870160b,0x10160b0f8bc0e0d,0xc0e04038401829,0x30180904830200c,0x1e83c1e3d0300e07,0x1c20071001c1607,0x240e10038100e03,0x100e070801c1807,0x40167a038780e07,0x30200b0981c3e07,0x1c3e070582c120b,0x30161e059e8200b,0x440e10060480e10,0x5180e10060402007,0x1c200c0a01c200c,0x241809060304207,0x280e10061f40e0c,0x7c1000068201a00,0x2000080f8003800,0x180000040003c00,0x180806018000006,0x281a1c050100003,0x28420a108281a08,0x180c0405078147e,0x180606020281404,0x70101c0400c1404,0x7c0c0a0e020381e,0xc0c140507c1406,0x84fc1e0f8282c06,0x44140a03018141e,0x28240a088182406,0x4c0c10050280c06,0x100806098282006,0x50140a1404c140a,0x241453050281414,0x28141005008180a,0x40140a02028041f,0x28140a060284a0a,0x10025329828140a,0x28142f05004080a,0x280e0a0394c140a,0x981453a3828040a,0x94140a058703802,0x1c380a128941425,0x80c07050280e07,0x4038060d0703810,0x4380400810041c,0x8041c038704a07,0x2814250e094381c,0x52000e0700e07,0x7038080e03c101c,0x94381c06070121c,0x18381006070381a,0x70381c128943806,0x2c1625128704a1c,0x3408010501c0e0a,0x80426008101a01,0x81c26018044c01,0x5c4c040080c0404,0x41601020040801,0x100853008700253,0x808040b0100402,0x8408030b0100403,0x14ca60b0594c2204,0x4408040114c381c,0x981611010580411,0x524041ca40081602,0x480411088084c1c,0x8200b018082416,0x5038100104c1613,0x14c2802130729402,0x14c381c2994c160b,0x1c200c058701653,0x400e03038401804,0x3008070801c0607,0x580e100652c0e10,0x1c200c0901c200c,0x1c200c080400e11,0x100e1403840194c,0x14ca42f038340829,0x301209060a40853,0x783c7a0601c0e0c,0x240e200394c0e7a,0x100e070801c1807,0x24187a038780e07,0x300e52038301809,0x40187a0f078f410,0x30120c060440e07,0x1c200c2901c1809,0x20000d04034000a,0x111e000700104,0x8000780008,0x100c03000000c06,0x28380a020000606,0x1fc1411050841408,0x100c06020283c0a,0x100c0303010140a,0x7838080e020060a,0x1a9a0605070101c,0x1a94060b02a9c0a,0x78227f0f53c1416,0x28141103018220a,0x481403030480c11,0x2815510301aa00a,0x4c14100304c0c10,0x100806]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_5 : List (List Nat) := [[w38,w101,w106,w118,w147,w213,w226],[w41,w101,w106,w118,w147,w183,w213,w226],[w101,w106,w118,w147,w183,w213,w226,w241],[w42,w101,w106,w118,w147,w183,w213,w226],[w101,w106,w118,w147,w176,w213,w226],[w8,w101,w106,w118,w147,w213,w226],[w101,w106,w118,w147,w183,w204,w213,w226],[w13,w101,w106,w118,w147,w183,w213,w226],[w40,w101,w118,w147,w183,w213,w226],[w41,w101,w118,w147,w183,w197,w213,w226],[w101,w118,w147,w183,w197,w213,w226,w241],[w101,w118,w147,w183,w193,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_5 : LevelN true n100_T 8 n100_d8_5 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 512 7 [0x142205028440a05,0x1406050c0442205,0xc0a03088940a11,0x440a80088442225,0x54c2205a90300a0c,0x142205028442205,0x840a21408140a11,0x990205408980a25,0x150205060150205,0x442205108444a81,0x300a16088440a11,0x942205088141805,0x304a25060844a21,0x1e4f20c108944225,0x1e418260b0982c0c,0x30080406014f20c,0x302005010bc0a0c,0x14181006008e80c,0x1c0e07060940e04,0x64180c060440a0c,0x281954050301805,0x1d01801148302601,0x310426130944a0c,0xa900206030120c,0x30180c061d02c0c,0x30200c0602c340b,0x30180c129e8381c,0x2100e0c0620c1825,0x148180c418301807,0x134ec010b9d80001,0x11e0a26239d8ec00,0x105e26029e0f026,0x202c16022140805,0x601076015240476,0x14c3c0b05878ee76,0x54a676035340c76,0x1694023b010ec05,0x1d8ed56aa9d80802,0x1cec763b0582c76,0x562ae030380c0876,0x5814163f9fc4c77,0x568ee77ac828140a,0x46b6050c9dc2405,0x1c180706576b812,0x280804050142c16,0x280805010bc0a0a,0x1414140500abc0a,0x1d81407050280e04,0x14140a0c8481405,0x28140c0381c1411,0x501401140285001,0x29142613028140a,0x28100201028140a,0x28147a0502c148b,0x28280a0502a9c0a,0x99180a050281423,0x28fe7f05058140a,0x142205029fc140a,0x840a21338140a11,0x47cce05339480a07,0x140e05028140a05,0x440e670299c0a0c,0x140a11028440a21,0xc0a13028682211,0x1c2605098440e05,0x840e11028440a11,0x1c2203128144207,0x1c42070380c0a11,0x1442071081c4207,0x1c181102846be11,0x30fe6bac9fc1807,0x440b60088151e11,0x1480e0c03d841811,0x440a05028140a05,0x142805018142a11,0x4414030280c2225,0x14221102d882205,0x442363060141811,0x142205088140a96,0x14142102884b205,0x1640b202c814b306,0x2814052c8141805,0x142205088144211,0x441414028300a0c,0x28420a0a0441405,0x28140c050941421,0x2818793c830140a,0x28187905028ad5a,0x50141414028260a,0x100b2113828140a,0x28142f05014080a,0x3014740514c140a,0x16c80a050401405,0x30141005028080a,0x2aa00a05028180a,0x28140c05050140a,0x2818390501c1407,0x284c0a0b5981565,0x28180505570187f,0x30180a088280a19,0x30140a050301961,0x140e0a0501c0e07,0x302005030141804,0x14181006018340c,0x1fc1807060940e04,0x301811028302c0c,0x1c0e0a05014320c,0x3c180814830000c,0x241922290944a00,0x30180c04070380c,0x40180c06068180c,0x1e81806a8818180c,0x304a0c060304a15,0x1fc180c3fd741842,0xc040a0381c140c,0x408020b8104201,0xc4a04010380621,0xc0602020940602,0x940802090942202,0x4c0413058400411,0x82c1c0a008200b,0x44203008503821,0x404020b0044a21,0x2c0225008740216,0x94a6010e0044a01,0x844a03018080602,0x2c1625128844a25,0x84a530e0704a25,0x2c040b010482412,0x2c4a020e0083802,0x94a61c0e0944a0b,0x7408090482c380b,0x9412090180c1209,0x581221128241203,0x401202048241209,0x2420090100c1209,0x26ce09048244209,0x2402160b0944a23,0x24182504a5c4a01,0x84a0912830180c,0x241298048240409,0x70f40c0582c1809,0x1182c7710024121c,0x400010b1184e16,0x100616019d4ea00,0x1d88c460ea640803,0x1188c163b8582c16,0x7c062501884ee25,0x587602040081003,0x584623118584616,0x2c3c09128244a16,0x94a6060314c3c0b,0x84a03010244368,0x26d227018581221,0xc4a160b0801220,0x14c4003128840621,0x301209060a43a53,0x30061002040200c,0x78f40c080401810,0x30062529894f41e,0x40180c108241221,0x30200c020940625,0x78f410060940625,0x30180904830f41e,0x40181629880a610,0x783c7a0614ca60c,0x4c181206040187a,0x30181206030200c,0x401809060241810,0x4018203d0401810,0x1e8187a08030287a,32]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_6 : List (List Nat) := [[w10,w101,w118,w147,w183,w213,w226],[w13,w101,w118,w147,w183,w197,w213,w226],[w101,w118,w147,w153,w183,w213,w226],[w101,w118,w147,w183,w188,w213,w226],[w101,w118,w147,w183,w188,w226],[w101,w118,w147,w183,w213,w226,w227],[w22,w38,w101,w118,w147,w213,w226],[w22,w41,w101,w118,w147,w183,w213,w226],[w22,w101,w118,w147,w183,w213,w226,w241],[w22,w42,w101,w118,w147,w183,w213,w226],[w22,w101,w118,w147,w176,w213,w226],[w8,w22,w101,w118,w147,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_6 : LevelN true n100_T 8 n100_d8_6 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 512 7 [0x806020000606,0xc0c03118100c03,0x184e1c108180823,0x484611030583821,0x8c20060a08c0806,0xc0c101184c0c13,0x4208108001003,0x2246000e0004e08,0x10000f0004600,0x703808000180c00,0x944223118844a08,0xc0c230f0944a1e,0x70461c0400c4606,0x180c1c0e020381e,0x1846231288c3c1c,0x180c230908c0c12,0x941203048101223,0x242c094d8244a09,0x242009030241209,0x241210048180609,0x944a20048241221,0x940009000224820,0x244a0c06030120c,0x2537690e0243808,0x18f40c048241809,0x44609048241206,0x5802040b0041a04,0x5806010b0040402,0x10020301010040e,0x40801020042e16,0x14c021c0094c020b,0x102c04010080804,0xc2c040100c0404,0x2c1653108102404,0x1004530e070a653,0x82412090084204,0x5a8041c0102c040b,0xc0411108082c1c,0x8200b088082412,0x5038100104c1613,0x14c28020b072d602,0x14c381c2994c160b,0xa40807058701653,0x14ca60e1781c1a04,0x301809048305204,0x401803038100e10,0x305e070201c200c,0x14c0e7a0f078f410,0x1c18070481c2c07,0x400e040380c0e10,0x1c08070681c2007,0x24187a038780e10,0x1ed807080301809,0x1cc0e10060401816,0x783c7a080302c07,0x4c0e1203840187a,0x1c240708030200c,0x241809060401821,0x5b40e10060402007,0x1c200c0a01c200c,0x100873038401873,0x101c2f02034080d,0x10240409498082f,0xbc082f080bc0810,0x480816020340804,0x102004068404204,0x84241210834080d,0x5ade160805adc10,0x484210108482170,0x2ae410b88402421,0x381000068201a00,0x8c0008938003800,0x180000040003c00,0x180806018000006,0x20141c050100003,0x29380a10828460a,0x28080603010141e,0x28080601818080a,0x703c1c118701003,0x280d73030283808,0x580d6b030581574,0x2846211187aea0a,0x501412050182406,0x28240a088180606,0x4c0c10050280c06,0x100806098282006,0x944281128844225,0x844a11088944281,0x844a250b0844a21,0x844a21128844a25,0x94429d128850225,0x482425018940625,0x584a25128844a12,0x944221128584225,0x593a2510a044281,0x27502250b2053a81,0x844a814ea053a25,0x944a25128944225,0x942c16128844a21,0x953c250b0582c16,0x1d01209080080e9e,0x42002048101207,0x1d00209048a42609,0x242c0201024180c,0x24161a058241809,0x24f41c0e024200c,0xbc0609048100809,0x1c1209bb0941207,0x2442090481c0e04,0x281209048481209,0x582c25128281377,0x941825048301282,0x1d3e07048941209,0x4e609128241209,0x13402160005c0016,0xad4020b020ec16,0x583c160b0601016,0x14ede1e0b02c340b,0x54a616035cc0c16,0x1ed6020b0102c07,0x58ed79bc0580802,0x1e0f016239202c47,0x2840803020bc2c03,0x58ec160b058ec04,0x1c06043b01cec76,0x5938160b5eef403,0x5f0140a050581416,0x482c0912df42c16,0x27017f04886fc25,0x80e160b01c1207,0x101407c08281404,0xa0500a00850040a,0x28140a0a004140a,0x281423050200402,0x2ae07a05028340b,0x50140a055d0140a,0xc140a02010140a,0x581407050280e2f,0x8c140a09024140a,0x2814090381c1421,0x28148a0b058140a,0x58460a0508c140a,0x28469c05058140a,0x1c426703a70140a,0x840e110881c4267,0x1c0e21108244207,0x840e13038682621,0x84ce071081c4207,0x1c4ce0e3881c4267,0x241271338265067,0x19ce267388240e07,0xc4a071081c4207,0x1c42070380c1207,0x2442071081c4207,0x1c1221048870421,0x253816be0581207,0x841383108242412,0x1cc0e0903e101221,0x8c4a23128844223,0x9414031280c460a,0x844a23108970a23,0x482423c308c4a23,0x28425905084b20a,0x28420a108282211,0x501421128284225,0x84b20a0a028140a,0x140b20e280284259,0x284a502c8965259,0x84142105028a059,0x28140a128284a0a,0x5f414250b2704a0a,0x14254e0281416]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_7 : List (List Nat) := [[w22,w101,w118,w147,w183,w204,w213,w226],[w13,w22,w101,w118,w147,w183,w213,w226],[w55,w101,w118,w147,w183,w213,w226],[w3,w101,w118,w147,w183,w213,w226],[w41,w56,w101,w118,w147,w183,w213,w226],[w56,w101,w118,w147,w183,w213,w226,w241],[w13,w56,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w173,w183,w213,w226],[w101,w118,w147,w183,w213,w226,w237],[w101,w110,w118,w147,w183,w213,w226,w241],[w101,w118,w147,w160,w183,w213,w226],[w58,w101,w109,w118,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_7 : LevelN true n100_T 8 n100_d8_7 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 512 7 [0x50140a1404c140a,0x1d01453050281414,0x2814100501c120a,0x40140a020280f87,0x30140a0d024140a,0x28140a050281410,0xc080a0202a5427,0x30140a050285e0a,0x101407c40281407,0x628158905094120a,0x5fc129c050581416,0x28121205024140a,0x241384048241421,0x1c0e0704828140a,0x2420070301c140a,0x1c1210048183409,0x940e03048101204,0x242c094e0240e09,0x242409048244209,0x12090381c140a,0x30180f040240029,0x301209040703809,0x401809048681209,0x2ac4a253d0180c09,0x244a0c12824192b,0x2412094e6004a09,0x400a0a0381c1425,0x940605080140605,0x143e53080140610,0x30221002858a610,0x144e7a080142010,0x14060302850f410,0xc0a53018144a03,0x400a05028140a1d,0x94f4050f0141805,0x2412030280c4a53,0x1e81825128300a03,0x141209029e83c1e,0x783c7a0614ca60c,0x240a0c028300a7a,0x18f40c3d0301205,0xc0a030300c0a03,0x7c38030300c0625,0x4406050b0700606,0x300606098302006,0xc00050c80c0c10,0x140003028000605,0x140a05028143a00,0xc06028000a00,0x940605040703808,0x304a25060140625,0x203805018180c25,0x18381c040701805,0x141805060143806,0x780c06060440c06,0x8320c060400a02,0x300a0302830200c,0x300605060303a04,0x300a79060941825,0x33160c060300a0c,0x2418010604c028b,0x30180c0b008040c,0x1e8381c06030160b,0x3018970f8804a25,0x30180c128304a0c,0x11003018ac,0x200402040582c01,0x14c3c0b05878ec76,0x64061f0294c0c06,0x1dc3203010143202,0x1184e1f231dcee19,0x10061f029d4ea1f,0x1d88c460eab40805,0x1dc4a4623058ec16,0xec061f018940621,0x22d168b0b22c2c3b,0x331827090142405,0x140c160b1e41879,0x4018060d0301810,0x1418040280c0a0c,0x315c0c128304a0c,0x301805060300a16,0x30100000030f20c,0x3018080e0701809,0x180c0c06030180c,0x30192c100944a7a,0x315d8c060941825,0x4400400880180c,0x40402100040820,0x10040e1000c0226,0x42e20020040602,0x14c020b008100204,0x80804298043801,0xc0404020800802,0x104204018800802,0x80a60b1002ca621,0x402002298703853,0x8200b010640421,0x731a020e040040b,0x802402088840426,0x4c0410058440412,0x8281c08008260b,0x2ca614010983820,0x14ca61c0e14ca60b,0x2040000502c380b,0x3800100200020,0xf40004000112e,0x6030000008,0x100003030100c03,0x28420a04028380a,0x80f40a100801421,0x28140403018080a,0xc14040300c0c04,0x20387a0e0203808,0x681406c7018141c,0x282c06100182c0a,0x18147a10880f58f,0x182406088281406,0x180c10050481411,0x182606080281410,0x420100304c1410,0x9a1e0085c3c00,0x14ca64d2991cec76,0x783c2f0f00ca61e,0x783c0b058103c04,0x7830080f00b1a02,0x783c1e0f1dc3c16,0x1c2a1e0f01b1c06,0x80e2001078201e,0x687653100783c10,0x780e530f078160b,0x78401e0181c3c04,0x28140a0f028a61e,0x303c1e04830120c,0xc021e0f01c1807,0x83e010387c021f,0x383e030087c0202,0x7c0801018080802,0x1c021d008740217,0x1ca6010e004a601,0x100e03018080602,0x1c0607020080602,0x1c0e070380c0e03,0x4020022981c3807,0x8200b012bc0426,0x7320020e0400407,0x2bc24020887c041f,0x4c0410038440412,0x8281c080082607,0x1ca6140107c3991,0x14ca61c0e14ca607,0x1418070281c3807,0x1c1807038480e07,0x1c0e100281c0e0c,0x300e0c0381c200c,0x1c0e07048240e07,0x1c0e070381c3a03,0x1c0e0c038240e09,0x1c0e210381c0e10,0x1c0e07038240e09,0x301807060240e07,0x1c18090381c2007,12]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_8 : List (List Nat) := [[w101,w109,w118,w147,w183,w213,w226],[w101,w118,w147,w183,w213,w226,w233],[w4,w101,w118,w147,w183,w213,w226],[w38,w58,w101,w118,w147,w183,w213,w226],[w41,w58,w101,w118,w147,w183,w226],[w58,w101,w118,w147,w183,w213,w226,w241],[w58,w101,w118,w147,w176,w183,w226],[w8,w58,w101,w118,w147,w183,w213,w226],[w13,w58,w101,w118,w147,w183,w226],[w101,w118,w147,w174,w183,w213,w226],[w101,w118,w174,w183,w213,w226],[w61,w101,w118,w147,w183,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_8 : LevelN true n100_T 8 n100_d8_8 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 512 7 [0x140605020140605,0x1c42051080c0a04,0x165e1d02874a405,0x300a07028140a05,0x1c08050e8143a05,0x440a040380c0a03,0x142c09088172409,0x142407080142010,0x64c1214028400e13,0x1c06070a0242205,0xc0a07018240a03,0x1c06070381c0e07,0x440a090c8240a03,0x7f287f0601c0e0c,0x401805038400a7f,0x301211028641205,0x204e000381c1807,0x3800138200027,0xf400040001130,0x6030000007,0x100003030100c03,0x1c06070401c3807,0x180e070381c0e03,0x180807019e80c03,0x701003038100c03,0x703807039e83808,0x6440c160e0700c06,0x1c0e7a138702c06,0x44f47a03018f47a,0x1e8247a088182406,0x400e07080180c10,0x182607080182606,0x180600080182010,0x1806101280c0010,0x5838100307c3810,0x302006090302006,0x682006080401811,0x2000030400c0008,0x181d000700003,0x8000300009,0x20381c040000c06,0x944a0c06024120c,0x70187a03018f40c,0x7038080e0303809,0x30181a0e0183e06,0x30120603030180c,0x30200c011e80c06,0x301811038082c07,0x30181d020301810,0x300e0c1281c0603,0x1c200c060301809,0x303c0c060840e0c,0x2c160106048027a,0x30180529808040c,0x301811028301816,0x14c4a2529870380c,0x2c4a0b060941853,0x3018530614c180c,0x40200c06030a60c,0x40181006040180d,0x94200c080401810,0x40a604080941810,0x84180c060401820,0x30f41006654f40c,0x404a10080305210,0x14c181029840181a,0x30180c060302c10,0x2c84ab13d030f410,0x14c3eb21287d6429,0x301209060a52e53,0x94a6253d0783c7a,0x78f40c0482418b2,0x1e8180904830f41e,0x241809061e83c1e,0x78160b008000001,0x60101e01640041e,0x783c1eca0782c1e,0x783e060f0182a1e,0x332202038403c0c,0x7c3f960f01c2002,0x14c3c532989ca646,0x78081e0f00c3c03,0x2c340b0f118a61d,0x1c3c0d0f01ca61e,0x78341e2980c3c03,0x1e8f47a0f1e8a61e,0x78120c04830341e,0x780e0ccb8783c1e,0x783c07080781820,0x84202508030200c,0x40180c29830a60c,0x30200c080301a10,0x40181006048200c,0x956c7a061e8200c,0x3cd025109a04268,0x40200c14aa4a653,0x78f40c04824180c,0x30d02529894f41e,0x302004128404a10,0x1e8182104824420c,0x14f3053061e83c1e,0x1e8180904830200c,0x304210061e83c1e,0x24187a08033327a,0x1c181006018120c,0x40180c0881c0d9a,0x304a0701830080c,0x3018260614c1807,0x840e0c03840180c,0x14000002824180c,0x14101c0e0304a0c,0x440a0c06064180c,0x94460603030180c,0x301825064c44e25,0x30180c060681825,0x30180c0f1e8180c,0x401810060542010,0x94200c08030200c,0x14c1804080941810,0x30200c29840181a,0x3040103d084180c,0x303410128401810,0x30180c0614c1853,0x40f40c081e8200c,0x944e5b1496c4a14,0x3052b72994c4e5b,0x1e83c1e3d0301209,0x24120c2d894a625,0x24187a0f078f40c,0x1e83d970f1e81809,0x10020906024181a,0x98280102034020d,0x100214010100508,0x81c26018066626,0x5c4c040080c0404,0x41601020040801,0x100853008700253,0x341a0401034040d,0x81a0d02010c226,0x104c03068100403,0x14c160b298840821,0x82a530e0343853,0x643202108840804,0x68041a058840419,0x8281c0d008340b,0x444214010543815,0x2c2202090642402,0x4004130584c0410,0x82c1c0a808281c,0x70a6530582ca603,0x10161c0594ca61c,0x66c2804068101a04,0x500814ce0102804,0x1028040a0102804,0x34080d068100814,0x680821020840861,0x50080d0a8103404,0x6834210c8644215,0x8428150a850341a,0x5042150a068421a,0x4008100a0542a14,0x682004080682014,0x4042100d0403410,0x101a04020502015,0x10280484850080d,0x1028040a0102934,0x101a04068100814,0x500815020840821,0x542a14108643221,0x14108542814]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_9 : List (List Nat) := [[w38,w101,w118,w147,w183,w213,w226,w238],[w41,w101,w118,w147,w183,w213,w226,w238],[w101,w118,w147,w183,w213,w226,w238,w241],[w101,w118,w147,w183,w213,w238,w241],[w42,w101,w118,w147,w183,w213,w238],[w47,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w176,w183,w213,w226,w238],[w8,w101,w118,w147,w183,w213,w226,w238],[w101,w118,w147,w179,w183,w213,w226,w238],[w101,w118,w147,w179,w183,w213,w226],[w101,w118,w147,w183,w208,w213,w226],[w101,w118,w147,w148,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_9 : LevelN true n100_T 8 n100_d8_9 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 512 7 [0x2038000e800381c,0x70380a0e00c1403,0x283c1c10070101c,0x70220a010280c06,0x283803030080606,0x70021c0e0844216,0x703825108842401,0x84381c0e070a61c,0x14041c01070381c,0x58381202870221c,0x70381c05870160c,0xc101c00074001c,0x70381c05070060a,0x18141e0e0843819,0x183810050081406,0x1d0141c080180403,0x43c970e0704020,0x704a1e5904c021c,0x70381c0e1e8381c,0x838020e070381e,0x30381c04870380c,0x68380b0e02c201c,0x9c380004000381c,0x40006030000000,0x180606000000c06,0x54101c0e8180006,0x18a615031180c06,0x180606030340c0a,0x182a060e0783803,0x844060e0540c1c,0x540c0ace8180406,0x580c06cf0540c06,0x180c1e0c8180c21,0x183c0b030183c1e,0x180c06030183c06,0x80c03010181a06,0x7c0008018180c04,0x4283e46040003e08,0x101f001183800,0x8000780008,0x7c001f000183e06,0x11838085c0000c06,0x118ec463b118101c,0x542a460f0ec8c1e,0x11808060367c0876,0x703c1c04070101f,0x7c2c1c0e0ec103b,0x54381f0e0580c06,0x183e1e1d8ec3c15,0x78ee0603680ee06,0x183c1e0f8180da1,0x181a22068183c06,0x54100a0b0180806,0x28140405054100a,0x20141f0a870080a,0x28100a04028100a,0x7c101f5d0284c15,0x7c101c0e07c100a,0x2176085d8217608,0xa0141c1407014bb,0x29740a04028380a,0x5014ba052e814ba,0x70101c040701014,0x58381c0b0283808,0x70141a5e2f0340a,0x68381c0d028141c,0x5c081f0080c040a,0x81c030f8040802,0x1014030100c1404,0x4810110100c0602,0x2c2002088202402,0x5004100584c0413,0x4280a020081a0a,0x7c020a0f8043e03,0x43a010f8040402,0x7002530082c021d,0x200403010281401,0x2c14030500c1403,0x20140a05028a60a,0x81602058081002,0x14c041f0e674040a,0x28381c0514c160b,0x80422105070160a,0x780a00040003d35,0x28061e018282405,0x78d021108781a1e,0x78f47a3d078f425,0x782c1a0f070101c,0x283c1e10878a61e,0x78200a028280c06,0x283c10030140606,0x780a1e0f07843a2,0x78321e048141211,0x78181e08078181e,0x1800060f078341e,0x180c03018180c00,0x1838060e0181a0a,0x180c1e030780c0a,0x180606030100c06,0x20000d030180606,0x28000603014001c,0x184606030184a0a,0x183806030703806,0x182206028184206,0x180c0c0c8184606,0x74060a050180c1e,0x14060500020000a,0x28140a05028140a,0x28140a05028140a,0x283e1c0e028101c,0x280c060500c060a,0x280c06050781420,0x180c1e0f048140a,0x2806060280c0c03,0x14140a05030060a,0x42c0a0a108144203,0x1406059b0740a1d,0x140a040280c0a04,0x1418050e8140a05,0xc1403050280a1d,0x14080a018280805,0xc0a0a018940a03,0x28140a060284a0a,0x5823a3088440a0a,0x142219088142205,0x678140c3c9e41811,0x400a0301814141f,0x14200c09814260c,0x481404028341414,0x14320c028302205,0x1e4140a088143211,0x80062901828140c,0xa43a5329880060a,0x40200a06024120c,0x3820030806c2004,0x28181008030200a,0xc1453050283c1e,0x28200a06028120a,0x941410050101403,0x28140a080301403,0x40140c04824180a,0x30200a0b14c4053,0x7814100614c4053,0x30200a0d0283da1,0x401810050441812,0x30120a06080180c,0x28200a08040180a,0x1e81413050401420,0x340801050401820,0x80426008101a01,0x81c26018044c01,0x5c4c040080c0404,0x41601020040801,0x101008008700253,0x80808040100402,0x840803040100403,0x14ca60b0594c4204,0x10040d298701a1c,0x81602040081004,0x98382701070040b,0x481012010441002,0x2c26020802c2202,0xc04140e0400413,0x2c16530a0084c1c,0x2ca6530e070a653,0x161c]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_10 : List (List Nat) := [[w101,w118,w147,w183,w207,w213,w226],[w5,w41,w101,w118,w147,w183,w213,w226],[w5,w101,w118,w147,w183,w213,w226,w241],[w101,w118,w147,w161,w183,w213,w226],[w101,w118,w147,w191,w213,w226],[w101,w108,w118,w147,w183,w213,w226],[w101,w108,w118,w147,w213,w226],[w38,w62,w101,w118,w147,w183,w213,w226],[w62,w101,w118,w147,w183,w213,w241],[w101,w118,w147,w183,w198,w213,w226],[w12,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w183,w202,w204,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_10 : LevelN true n100_T 8 n100_d8_10 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 512 7 [0xbc0e0d020a40807,0x2418290214ca627,0x1c0807080301809,0x300e07060401803,0x1ca6073d0783c7a,0x400e0c038240e20,0x1c20070201c0607,0x780e070201c0e10,0x30180904830f407,0x40181603e900e10,0x1e8200c038680e0c,0x480e10061e83c1e,0x1c200c080302207,0x241809060304207,0x680e10060402007,0x680e0c0981c200c,0x7020020301c200c,0x838040e0184e1c,0x703829098700210,0x8041c3d070e801,0x70380c0e024381c,0x70200c0e02c340b,0x70000400070381c,0x1c0e1c1281c5e08,0x7838250e0943807,0x704a25050180c0a,0x70381e12879041c,0x700e1c038703825,0x180c17000180c1c,0x80c06298189a01,0x580c270e0180427,0x183c0605818ee06,0x80c04030183e06,0x9c0c06020080c03,0x270e0001000,0x180c2f030000006,0x180c080e0100c00,0x180c040301c0c15,0x18381e0e09c0c03,0x180c25030280c06,0x1c0c060f0183c19,0x7c021f018040c06,0x8050d0f80c0203,0x383e030087c0203,0x7c0801018080802,0x2c021d008740217,0x1d8a6010e004a601,0x7c06030100c041f,0x1004030107c0876,0x1d806763d87c0603,0x70a6530582ca603,0x84c0301808a61c,0x8016200102c0477,0x50041c010503802,0x8247709008221f,0x4c1613010401611,0x702a020a0702002,0x14c160b298100416,0x701653298703853,0xc32030c80c060b,0xe701d018741c03,0x74061d01874061d,0x25806160e80c3a03,0xc40030900d2c03,0x580615018500620,0x682c200b0582412,0x48321a0a0582a14,0x482a120a0483420,0x1406050a0544014,0xc0a040280c0a04,0x761c05128840a21,0x740a0302ce43a05,0x143a050e8140605,0x100a23028740a0c,0x140823018140623,0x58461102e944611,0x4c18100280c0605,0x8c0805080302605,0xc4a14118440a12,0x8c0623088140625,0x304a250600c0a21,0x8c2205118940623,0x1e41811028644619,0x1446150a88c1879,0x681811028801811,0x8c22050a88c2805,0x740623061e41814,0x40006fa0180c3a03,0x4e83a030ec3c0603,0xc3a030e80c3a03,0x69822210180c221d,0x503411100443e11,0xc4203108502215,0x840614018840621,0x54281a100803403,0x82815100502815,0x14c04162994c060a,0x10a65301828a611,0x14c14030194ca61d,0x8c1a0a2994c0603,0x1e8a6533d084a623,0x14c24010514ca60a,0x14c0402298703801,0x14a6530b048a605,0x944a0c0582c1811,0x84a6532994c4221,0x8ca61c128704a21,0x7c8c532994c4653,0x14c3e15231182a53,0x58a6462994c2c46,0x14c2a15298542a53,0x54a61a2994ca615,0x1183e460f9188c26,0x118a6538807c8c46,0x14cea463a9183e75,0x14ca61f2314c8c75,0x14c8c530f9d97a75,0x1d88c763d87c8c46,0x10ec531d918a646,0x7c8c042994c1ba7,0xeca653299dca626,0x14c28142994c7653,0x1dca653d414c763b,0xa424252994ca653,0x2c160e0b0943216,0x301809048305212,0x401803058101610,0x783c7a0602c160c,0x6418160582c4a7a,0x2c200c060641209,0x2c1810060101603,0x783c7a080301619,0x40160b0482c187a,0x2c200b0982d800b,0x2cf4100582d800b,0x2c240b08030161e,0x2c240b060401813,0x2c120c04830200c,0x33520b080302010,0x301610060501610,0x18080001819800b,0xc46040300c0004,0x702c060208c0606,0x440c140e0440c24,0x182823090182423,0x4046130304c4610,0x203200040482406,0x3800070200019,0x3c00118001024,0x200006030000008,0x8c46190c820381c,0x8c3cc1608783219,0x70461c0408c0c06,0x900c1c0e020381e,0x8d82230f3083806,0x8c2423030480c23,0x14ca6391c88c0c06,0x242609048501214,0x240212048480228,0x28120a048e41216,0x30a609108e41220,0x240409060301809,0x7038020b024a7aa,0x24120904824160b,0x8200a048241209,0x2805ab048242409,0x241209080301210,0x70142304828181a,0x2c381c0582c161c]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_11 : List (List Nat) := [[w13,w101,w118,w147,w183,w202,w213,w226],[w101,w118,w127,w147,w183,w213,w226],[w37,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w154,w183,w213,w226],[w101,w118,w147,w183,w213,w226,w231],[w1,w101,w118,w147,w183,w213,w226],[w38,w101,w118,w147,w183,w204,w213,w226],[w13,w38,w101,w118,w147,w183,w213,w226],[w101,w118,w128,w147,w183,w213,w226],[w101,w118,w146,w147,w183,w213,w226],[w101,w118,w147,w183,w213,w226,w232],[w2,w101,w118,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_11 : LevelN true n100_T 8 n100_d8_11 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 512 7 [0x71821c008702401,0x24381c010083821,0x838100e018121c,0x68381c080080c12,0x7084420582c121c,0x380007870101c,0x70382504908521c,0x70380c0e0258220,0x3038090582c381c,0x700c060e070121c,0xc06250e02c161c,0xc0603128940603,0x941c030180c2e03,0x7406030180c0603,0xc06251280c0625,0xc4a030180c0625,0xc42250180c4a03,0x940625128440625,0x944225018944a03,0x9406031280c4225,0xc06211280c0604,0x9406250c0440625,0x942025018940803,0x504a101284c4a03,0x940603108940603,0x942c16128944221,0x944a250b0582c16,0x804a21128844a25,0x102001080084025,0x38061000840041b,0xb5803080942002,0x40040d020404a10,0x40200b088400ac0,0x702002d68702002,0x944201108c00214,0x45201010098601,0x30020b008140205,0x804253d0043801,0x144209048440a21,0x1e8200c05884160c,0x81202029e8381c,0x70041c0102c040b,0x700a0c0282c0a02,0x2c380b080301205,0x942c16148584ac3,0x302c160582c2c16,0x401803058101610,0x2c160c06024120c,0x2c4a7a0f078f40c,0x2c060b080302c0b,0x241352060401804,0x1e8180b058301816,0x581610059e83c1e,0x24160c0802c260b,0x40160b0b02c160b,0x2c200c05878167a,0x401611058401812,0x4019ae058401810,0x44160b08030280b,0x2c180906024180c,0x5810c400020160c,0x58001c000581000,0x20001e000200008,0xc0000030180000,0x200800018180806,0x84435308820381c,0x14c3c21628782216,0xc0c042994c0c06,0x2038080194c0806,0x18381c040703c1c,0x18281c0b0700c16,0x583c160e0580c12,0x440c060894c3c11,0x440c1203044a653,0x783c06030782453,0x400c13036bc2c10,0x4422060d058261e,0x82e04088040602,0x10040e018440204,0x940602d800c2225,0x144811010340811,0x8260b080082211,0x42c11030401613,0x900200108044200,0x40a01120040402,0x180200008000205,0x141002010200006,0x2c1805108944a11,0x14a60603094180b,0x81602058081002,0x14160501018041c,0x181853030180a0c,0x305013060301606,0x28182505050280c,0x40140206030120c,0x30220c01058180c,0x70181006070200a,0x28181e05030340c,0x3024012994c4a25,0x94180c0b0300217,0x14c180c060944a0c,0x30a7b106008180c,0x14160b0e0700416,0x70380c060300a0c,0x18161c0e02c160b,0x700c160e0702002,0x702401088083810,0x838250e0943801,0x700a1c060143802,0xa4001c0e02c160c,0x704a1c078203800,0x30380c0e0703825,0x94380603070181c,0x304a25060703825,0x70160b06070381c,0xc060312870160b,0xc0603018944a03,0xc4a0e0180c0617,0x943a030180c0603,0x940603128940603,0x4020250180c0603,0x94061f1280c0625,0x404a25bb0940625,0xd8e25080944a25,0xc06041280c0625,0x4406250180c3425,0x6424031280c4bb2,0x940625080940625,0xc0614128404a04,0x20d06250180c4e25,0x7d8e25648804a25,0x944a25128958e26,0x804a2012b1c4a83,0x144a21028846005,0x100a03028100a03,0x14e830028c0e805,0x300a30028140a05,0x240805180146005,0x844a03028101203,0x300a09048144225,0x844a21060944225,0x143409088144225,0x142010028481213,0x401813028481810,0x242205d98242805,0x440a093a0240a14,0x58e816061e4f20c,0x401805060400aca,0x1e7680c048141205,0x219800041d0f20c,0x38003a0200074,0xf400040001074,0x6030000008,0x100003030100c03,0x5decf54040703808,0x654f41a0d068f58b,0x18087a3d0180c7a,0x7010033d0100c03,0x324101a0e1e83808,0x6838063a018381c,0x702c0609818281c,0x18f47a0d068f41a,0x182406089e8f406,0x1962103d048f411,0x1d0207a589e82006,0x4cf4100304c0c22,0x42002080400cb1,0x4002100106c0810,0xc2025080081c03,0x3408101284005b5,0x481810010682002,0x40200b088302002,0x45200008682006,0x4040226804004d,0x200008000229,0x200006030040001,0x301209060200402,0x1e8200c05868160c,0x81202061e80c06,0x70041005840040b,0x30160b060080c02,0x18200c048180c0c,0x2c41606]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_12 : List (List Nat) := [[w41,w101,w118,w147,w183,w213,w226,w251],[w8,w41,w101,w118,w147,w183,w213,w226],[w41,w101,w118,w147,w183,w204,w226],[w101,w114,w118,w147,w183,w213,w226,w241],[w101,w114,w147,w183,w213,w226,w241],[w101,w114,w147,w183,w213,w226],[w101,w118,w147,w183,w213,w226,w241,w249],[w0,w101,w118,w147,w183,w213,w226,w241],[w63,w101,w118,w147,w183,w213,w226,w241],[w63,w101,w118,w147,w183,w213,w226],[w63,w101,w147,w183,w213,w226,w241],[w63,w101,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_12 : LevelN true n100_T 8 n100_d8_12 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 512 7 [0x20380009000381c,0x7038210e20c3816,0x70121c04870121c,0x70201c010700c06,0x703810030082406,0x259a1c0e0590674,0x681283098043801,0x7038200e0704a09,0x30041c01070121c,0x70381c04870381c,0x70161c05840380c,0x70200203070381a,0x838110e018e81c,0x9438010e04c0210,0x703802010704a1c,0x70161a05870380c,0x38050e070200c,0x94380e028700036,0x7018050e0704a1c,0x700c060e0303805,0x30181a0e0704a25,0x30381c0e0304a25,0x70381c0e030381c,0x943810080702010,0x4038ce080704a1c,0x40181cda030380c,0x70200c080704410,0x4038100e2c4201c,0x3404a0f680a59e25,0x24182967870380f,0x5c2029080301809,0x70387a080302010,0x2418d10e0704a7a,0x304a1f128301809,0x70187a0e070f410,0x14c201c080303809,0x706e1c0e0702016,0x30180c06031621c,0x562103d024381c,0x9a760085cec00,0x184ec01691d80001,0x1e04c47890988e00,0x105e04178985e78,0x8ec080100808d2,0x58ec27041d80415,0x2c340b3b078ee16,0x880c7629ed83c76,0xc3e760a94cec06,0x20ec02a1008ec08,0x2c3c773b1dcec61,0x1b3e063b14c3c0b,0x1f6e023b69ca676,0x2f97db9dc1d80802,0x94140a050981426,0x1c4bbbdd0644a19,0x3480001131f00e25,0x44cc24a00800c201,0x261009280402,0x40001000040001,0xbc026100018c206,0x45e0202008c261,0xb780204349a404,0x78ee763b9d8c208,0x18a7be0f02f7a0b,0x1ef73b8d394c0c61,0x8160204008107b,0x3584c1c012f816be,0x359ac026b0084c06,0x180c530f02c161e,0x840419010877e53,0x7040c06e00783277,0x70c04be01708160b,0x100826130197c0b,0x10c22f02034080d,0x105e0417984082f,0xbc082f020bc082f,0x341a04068340804,0x357c04108104204,0x101a0d020341a04,0x9842190c8841ad6,0x3584c616b1857cbe,0x8432210c8857c21,0x400d65f2f9acd6,0x40c020109c0401,0x802020100c0401,0x4040226808021d,0x1d8a606040082e02,0x7c06020180b6e02,0x80c0205808f602,0x7133a02010080402,0x580402e29dc0402,0x2c16020102c0c0b,0x80c020302c0402,0x40402020080426,0x1d8044d008080417,0x82c02138080461,0x18040b0102c0477,0x4020001808041f,0x402060100a2802,0x100401010085e02,0x100407298181002,0x81602e3008ec02,0x84a02010080406,0x8040b0302c3202,0x9a010f8080c07,0x11804020085c001f,0x202802230084e08,0x7203e16e38583e1f,0x14c8c1e0582c3dc9,0x1d8a616031180c15,0x57a1f000040876,0x1184e1f23000f61f,0x74061f019d4ea1f,0x88c080eaf43a03,0x7eae27041180427,0x14c3c0b058783f7a,0x7ca6460307c0c46,0x1d8060201ee77076,0x99a8261d8ef8c02,0x1df9677e5351a8d4,0x9841ce107379827,0xc060e0180c0626,0xc06030b80c0603,0xc2a030180c0603,0xc0603018100603,0x4406030180c3212,0xc06130184007cf,0xc4e030180c2003,0xc0603018100603,0xcf6030180d7a03,0x7406030180c0603,0xc06030180c0603,0x7c06030180c0603,0xc06030f80c0603,0xc077b0180c0758,0xc40030180c4003,0x9c060301b500603,0x803e773b8980603,0x3504c1f6a0804020,0x9ceed4100804020,0x1ec02201008040d4,0x84e0800af40000,0x7fa3d00f821a802,0x14c3c0b0587ba7d2,0x6e770530f8180c1f,0xa2a7b138041a61,0x400013d8044e02,0x180200008000200,0x1ec06013d8000c7b,0x74020301074047b,0x2c0408010217abd,0x7c38026382d8e02,0x35004d40107c0cd4,0x18a61e0582c3cd4,0xbac02eaf50a606,0x180dda0f767b1d7,0x84002ee02c17db,0xc3e1f0308017dd,0x7c06035e80c067b,0x78007dfef00c3e03,0x9c06200188007e1,0x74061d3d80da803,0x74061d01874067b,0x7c3a030e80c3a03,0x1ec40200f9ec3e7b,0x8041e26a07cf6d4,0x81a8d4f2f91a9e3,0x40c7]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_13 : List (List Nat) := [[w101,w118,w147,w176,w183,w213,w226,w241],[w25,w101,w118,w147,w183,w213,w226,w241],[w101,w118,w147,w183,w213,w226,w241,w251],[w8,w101,w118,w147,w183,w213,w226,w241],[w101,w118,w147,w180,w183,w213,w226,w241],[w101,w118,w147,w180,w183,w213,w226],[w101,w118,w147,w183,w213,w226,w241,w255],[w1,w101,w118,w147,w183,w213,w226,w241],[w28,w101,w118,w147,w183,w213,w226,w241],[w101,w118,w147,w183,w204,w213,w241],[w13,w101,w118,w147,w183,w213,w241],[w101,w118,w147,w183,w210,w213,w226,w241]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_13 : LevelN true n100_T 8 n100_d8_13 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 512 7 [0x14ca64d299209a31,0x14a61e000040001,0xa43c12028781c1e,0x5643c760f8785c53,0x784a530f078357c,0x7bc41e100783c21,0x8301e047983c02,0x1e8f41e3d14c3c1e,0x183c1e0f02c167a,0x83c100f0143c06,0x7a03c1e080080be7,0x443c050f02c1616,0x783c190f0240a09,0x78201e060783de9,0x43c1e0d0783c0c,0x1d83c770f0040000,0x203c02f50083c1e,0x183c1e0f02c1618,0x83c100f0303c06,0x7b03c1e0800819eb,0x14ca648298582c77,0x783c160f058a61e,0x58ee16298483c12,0x783c190f094a61e,0x8ca61e0f78c3c20,0x58161e1188c461e,0x241809f6878180b,0x303c0c0f078241e,0x700008000783c1e,0x180000030000048,0x42406000180c16,0x58ee080e0000c06,0x180c19030842a06,0x1dc0c063b7900c77,0x700c06030703c1c,0x80c02110183806,0x440c060305bdc06,0x480c090301bde06,0x180c09030780c53,0x2c0c06f80183c1e,0x180c06030183406,0x180c12030084406,0x180006088180412,0x180c760307c0c01,0x18441c0300be202,0x180c1e0302c0c53,0x182402030440c06,0x200019030182202,0xc00004583800,0x180006030380c05,0x540d7dad0203836,0x184e06030840c25,0x180c060e07839e5,0x140c16030180c1c,0x640c23030182206,0x183c06030300c1e,0x1222e33240cc6806,0xcc6600008000233,0xd06005180cc6605,0x7cec1f3b0ce8634,0x978821df89751a0,0x8100204757a9ca,0x59da16653280402,0x2c3c02013b5daed,0x58a6060314c3c0b,0x580c060f0782416,0x7cc2c1101017e402,0x582c79061e419f4,0x144a21028846005,0xc0a33180146033,0x140805018140805,0x300a30028140a05,0x944225180146005,0x104a03128100a21,0x300a25128140605,0x844a21128304a25,0x1424110a8442205,0x440a11198440a14,0x586616061e4f20c,0x302005088440aed,0x500a100604c0a13,0x142411088144411,0x440bed060141811,0x30f20c088440bef,0x89002008040079,0x82c02008040c02,0x1340401090080202,0x200417010040402,0x640419298182c77,0x8edd6011dc0402,0xbec023b80805f5,0x8040201018040b,0xbe4020b7b80402,0x1816020b0480409,0x7dc040b05808040b,0x80c1a0102c0402,0x82202010900406,0x13402020105c0202,0x1d80402fc07c0402,0x86602f880805f9,0x82c060102c040b,0x4600401008002402,0x900401008180402,0x200436010040402,0x8404252981afd5b,0x2c05d70172c0402,0x140402010080c02,0x2ff4020b0082202,0x80c0b010081606,0x58ee16008000001,0x80408010081076,0x180c530f02c161e,0x582c77088cc2c53,0x59dcee0b0589016,0x49de120b0482c16,0x64ee193b9dc2c77,0x805d9ec1dc3277,0x8c4616118582cf0,0x242c06030783c23,0x7f3f7fa010582402,0x502c1678025e009,0x502828268507428,0xdc50140582c9a4d,0x134281e140505014,0x782a1e0a8502e15,0x2c164d0a078160b,0x9c1627059d07428,0x543c27bf89eb827,0x2c161e0a8782a1f,0x7684e0b05f03741e,0x2c2c1e059d01674,0x2c16180a858a615,0x2c340b0d068340b,0x542a1e0a0501637,0x78340b05fa43c1e,0x682a1efd82c17f3,0x68260b059d02a1e,0x6800060982ffa0b,0x18341a030017206,0x18340b0b018341f,0x680c1a03058341c,0x4c0c16030542a1e,0x101a0d0680c06,0x1349a08001341043,0x2082002682c004d,0x16000f0001000,0x208600030189a00,0x5a6ba410402e880b,0x78161a0587b1980,0x76f9806037077797,0x68160b058201608,0x782a150582c340b,0x7f00c06fa078160b,0x4c16060981bfc0b,0x2c9a0b26934741a,0x14c3c0000800020b,0x2c520b059341674,0x78160b0f0dc1629,0x2c17c205894a61e,0x54160205f7017cd,0x68160201068160b,0x2c160b3d02c040b,0x2c3c1e0582c3c0b,0x2c04020482c160c,0x2c2c06058182a1e,0x1816060584c160b,0x40040b0d00817fe,0x2c3c0b]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_14 : List (List Nat) := [[w101,w118,w147,w183,w210,w213,w226],[w2,w101,w118,w147,w183,w213,w226,w241],[w101,w118,w129,w147,w183,w213,w226],[w101,w118,w145,w147,w183,w213,w226],[w101,w118,w147,w183,w194,w213,w226],[w101,w118,w147,w176,w183,w199,w213,w226],[w101,w118,w147,w183,w199,w213,w226],[w101,w118,w147,w176,w183,w213,w226,w250],[w101,w118,w147,w183,w213,w226,w250],[w7,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w176,w183,w204,w226],[w101,w118,w147,w155,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_14 : LevelN true n100_T 8 n100_d8_14 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 1024 6 [0x944d0a4290a425,0xa42902c0b13429,0x400c030090240c,0x400c00c0b0100b,0x787a0300b02c0c,0x1d00b02c251e81e,0x400c030090240c,0x400c0100b00c0b,0x787a0300b02c0c,0x2c0902c0c1e81e,0x54100540b0400b,0x2c1002c1004c0b,0x2c1002c100680b,0x300b0780b1e810,0x301102c1202c10,0x680b02c1003010,0x2c09030090300c,0x680b0400c04010,0x2c0c04c0b0400c,0x80202c100301a,0x134010080205c01,0x8027fc1f00802,0x81a0080280076,0x80b00a0100816,0x13008021d006,0x8021340200401,0x84d0080100406,0x20020a40200402,0x82514c060780b,0x7740273802009c3,0x8020180202c02,0x24020080c00802,0x2c06019fd0180b,0x680202c0204002,0x200300c0a00806,0xc0800c0a02803,0x380300c0805c03,0x200800c0800c0a,0xc0800c0807408,0x200a00c0800c08,0x280300c0a02808,0x280807c0a00c03,0x28030280302803,0x280a0281402803,0x28030200402803,0x2011028030201f,0x28030201202803,0x20130280302010,0x28030281402810,0x208c0200302804,0x2820020200201f,0x800a0540805408,0x20080282008020,0x140a020080280a,0x14250840508430,0x14030140401403,0x20050202401404,0x14050140501424,0x14080140c01430,0x8c0308c0401423,0x94210200301404,0x842308c1101408,0x8c0c0942503005,0x8c110142302008,0x141208c1101424,0x4c0c0400505014,0x50050400c04c05,0x50230440504823,0x440508c2408c05,0x2023030081e40c,0x30050300508c08,0x50230142305005,0xc2508c0c0200c,0x940300cfb00c03,0xc0300c0300c03,0x942500c030941d,0x940300c0300c03,0xc2500c0309403,0xc210940300c03,0x44030940300c25,0x94030940309425,0x94250402504010,0x940300c2504025,0x94210842500c21,0xc0300c0308425,0x94200802508425,0x442526c1f07c9b,0xc2500c2506803,0x94250940301025,0x94210942109425,0x94040940309410,0x940300c1409410,0x94200940300c21,0x45314c2108420,0x38530145300429,0x14c2914c1201453,0x94210445308421,0x14c530842109453,0x40050085304005,0x300c0140501405,0x14c5302c0b0781e,0x701c14c5314c16,0x44090140901453,0x14c530305302c0b,0x14c7a0781e1e80c,0x300010c42900453,0x402008c000421,0x411004160042e,0x8040080e30003,0x4170c40400403,0x41c004530040b,0x44160080208453,0x8411608210855f,0x808040080300804,0x14c0b3000b14c03,0x44530701c14d98,0x8110081600811,0x2c020400b04010,0x71e60081c04002,0x4802044110082e,0x2c530481604c02,0x14c1c0705314c0b,0x4c0b04c020400b,0x79c020501c04002,0x810530500280c1c,0x84213000b0700b,0x80007a14c53,0x847a1e80507805,0x1e821084111e821,0x707a1e81e0787a,0x1e81e0787a07008,0x1e8051e87a0447a,0x1e87a0400601410,0x1e87a1e8110507a,0x24050240501405,0x307a030101e80c,0x1e87a0307a0407a,0x3f00002005014b6,0xf2020003c808,0x20000213b0001c,0x20001e800,0x18030000001806,0x20040000301804,0x8560044080701c,0x681a1e81160c21,0x18061e9991e821,0x1803018041e87a,0x201c020031e804,0x701c0201c1e81c,0x18160701c01806,0x1ea0507016019e7,0x18111e87a0441a,0x18111e87a04406,0x1e8121e81301812,0x1e810018062d810,0x1819818101e8b6,0x2d8131e81001813,0x14100181004006,0x18030141001804,0x94100180309410,0x1a070701001804,0x44100141607010,0x6810018100400c,0x210142100005,0xa4000140011005,0x50140501405,0x60180500005,0x44050201c07008,0x940c0142102409,0x187a0400c09421,0x1409070051e806,0x181c070080700c,0x30050300507006,0x400c0240601805,0x3cc252d87a01806,0x3cec0940f3b029,0x400c0a4f314c53,0x30090240c03010,0x3010040100400c,0x14c2508c1e07823,0x30250940c22425,0x3184024095840c,0x400c096080940c,0x14c0c08c1e07823,0x240c0400c14e04,0x14c1014c0c03009,0x79e90782303010,0x30f40400c2d823,0x400c064100400c,0x2d8101e80c0400c,0x300c040230400c,0x400c0400c04012,0x40230240c0240c,0x580106412004b6,0x4020081600412,0x80e0580300416,0x58040040300804,0x4120041200417,0x41c004530040b,0x58160080205853,0x58040080300804,0x5812048191e403,0x14c5302c0b14c79,0x4010008530701c,0x8120481200879,0x400202c020400b,0x816071ea0081c,0x48120480204479,0x4c020400b04402,0x501c0400204c0b,0x50020581c7ac02,0x705314c0b02c53,0x2c1c02c5314c1c]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_15 : List (List Nat) := [[w101,w118,w147,w183,w213,w226,w228],[w101,w118,w147,w183,w195,w213,w226],[w101,w118,w147,w183,w200,w213,w226],[w49,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w183,w211,w213,w226],[w101,w118,w147,w183,w211,w226],[w101,w118,w122,w147,w183,w213,w226],[w8,w101,w118,w147,w150,w183,w213,w226],[w101,w118,w147,w150,w183,w213,w226],[w8,w101,w118,w147,w183,w205,w213,w226],[w101,w118,w147,w183,w205,w213,w226],[w101,w118,w147,w156,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_15 : LevelN true n100_T 8 n100_d8_15 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 1024 6 [0x190201900008,0x4f0000700003808,0x7a0002300008,0x60180000008,0xc060100600c00,0x201c0700801000,0x1e41908c2306479,0x18231e8791e47a,0xc060102308c06,0x700800c2301006,0x70080707a07023,0x581c070060181c,0x8241c058067ac06,0x182308c7908c7a,0x50230482301812,0x48230440604806,0x8c100180604023,0x400604c0604023,0x28100400604c23,0xc0a00c0300c03,0x941d00c0300c03,0xc030282500c03,0x94030280300c03,0xc030282500c03,0x2803028030280a,0x28030940a09411,0x28030940a00c03,0x280a0500a09421,0x94210842500c0a,0xc0300c030840a,0x9420080250840a,0x440a028150540a,0x100a00c2500c25,0x840a0942509425,0xc250400a02825,0x500a0402504c0a,0xc0a0100a00c0a,0xa001028250800a,0x50010a03300434,0x4140080246433,0x4280042800433,0x8040080e0cc03,0x4170d00400403,0x41c004530040b,0x580209c0208453,0x84110842104427,0x9c040080300804,0x14c5302c0b14c03,0x811044530701c,0x50140081100816,0x81a02c1a0080b,0x5002070020501c,0x44020480204411,0x14c0b02c5304816,0x400b14c1c07053,0x400204c0b04c02,0x581c054020501c,0x2c1c02c5304802,0x5c040580100c02,0x38030580101002,0xc0200c0801002,0x8120480201008,0x20120081202011,0x81302c1000811,0x70140081002c13,0x4140701100816,0x4120580106412,0x4160040200816,0x40b0041200412,0x20080041c00453,0x48190580800802,0x2c0b14c1605812,0x20530701c14c53,0x2c020480804802,0x7b8020700202c02,0x2c0b14c020581c,0x14c530701c14c53,0xa4120940b0700b,0x14c0e0582506416,0x24090302904853,0x4004040100300c,0x40100301003003,0x1e8100301604012,0x94530947a0781e,0x64090241903016,0x9403094100300c,0x94100301003004,0x1e8100301a0941a,0x24090307a0781e,0x14e0a14c100300c,0x14c100301003016,0x1e8100301614c1a,0x30100307a0781e,0x30100301303012,0x301a0301203010,0x30090300903010,0x687a0400c04010,0x400c04c7a0400c,0x2d87a0400c0687a,0x48190581904816,0x4f4120581203816,0x48100481204812,0x48160481604016,0x64190581906416,0x64100641904812,0x2d819064b604019,0x82c100581204816,0x2d8167c01604016,0x48b60401a04810,0x2d8108181004819,0xcfd00c0300c25,0x8c030940309403,0xc030940308c03,0x941d00c0300c03,0xc030942508c23,0x942300c0308c25,0x94030842500c03,0x8c1100c2500c03,0x942500c2500c23,0x940300c2309425,0xc230842508c21,0xc2300c2308425,0xc2300c2305411,0x8c100940308c04,0x8c1008c1309403,0x8c2108c0308c04,0x942508c2309403,0x7c1f08c2508020,0x8c230942309423,0x942008c2308c23,0x70010702300423,0x441c0182307023,0x701c0701100806,0x2c0b0702307016,0x70080841c07023,0x14000381c0141c,0x701c0203607000,0x14060182304408,0x8c1c0140601805,0x701c0201c03005,0x8c1c0701c01806,0x90010d8240041c,0x4020082400421,0x80e0900300424,0xd8040040300804,0x4110042300417,0x41c004530040b,0x20080080202023,0x20040080300804,0x6142308d6204403,0x8c5302c0b14c11,0x4411008230701c,0x440208c0204408,0x81c0080b0080b,0x4423008f6071f1,0x50020482304802,0x4c0b04c020400b,0x48020501c04002,0x2c53050020641c,0x8c1c0702308c0b,0x8c0c02c1c02c23,0x8c0c08c0c08c0c,0x300c08c0c08c0c,0x400c018130300c,0x240c0440c0180c,0x54f84409425,0x940c08c0c00005,0x70080700c03025,0x3005030050701c,0x8c0c0300c01405,0x8c060180c01806,0xa4290a42501806,0x14c531102909444,0x30090240c0a429,0xc10010100400c,0x30100400c0400c,0x14c2508c1e07823,0x240958c0c3dc25,0xc250400c03186,0x940c0400c01025,0x8c1e0782303025,0x400c030090240c,0x400c0585383053,0x400c14c1a14c0c,0x400c08c1e07823,0x400c0440c0480c,0x30110300c0400c,0x400c0240c0240c,0x301a08c1003010,0x687a0301308c10,0x6412004230400c,0x58140041205801,0x5801050020080e,0x10020381600c01,0x5c160100100c02,0x2c010480104801,0x14c010700114c01,0x58160081900816,0x100200c0201016,0x58120481600c16,0x705314c0b02c53,0x58120480214c1c,0x2c020481204802,0x70020580b06802,0x58140081c00814,0x8120481200811,0x2c130081002c11,0x8140701000813,0x14c140081607015,0x701c14c5302c0b,0xb0700b14c53]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8_16 : List (List Nat) := [[w101,w118,w147,w183,w213,w218,w226],[w101,w118,w147,w183,w213,w221,w226],[w101,w118,w183,w213,w221,w226],[w17,w101,w118,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l8_16 : LevelN true n100_T 8 n100_d8_16 :=
  levelStep_fast (nl := 286) (nx := n100_x7) (hintWords 1024 6 [0x280300c0300c0a,0x740300c0300c03,0xc250940300c25,0xc0300c0a09403,0x380300c0305c03,0x280300c0a00c0a,0x940a00c0a00c0a,0x400a0958802803,0x400a0402502825,0x280a0281402810,0x94250e43909403,0x281f0942008020,0x280300c0300c16,0x281507c150281f,0x80250960809415,0x94030941102825,0x94150281202803,0x9403094100280a,0x80200280402810,0x28140280a05425,0x4030280402803,0x428134010e828,0x8280084d13414,0x5400dc2800414,0x40b0042800428,0x80e1340300453,0xe8040040300804,0x1d0530041c00417,0x9d470082700837,0x14c276242759427,0x8048345302c0b,0x14c0309c0400803,0x8371d0530701c,0x2db1008371d1aa,0x8c902c1a00810,0x501c0401000810,0x50020541c05402,0x460e14c0b02c53,0x4a0f0440204802,0x400b14c1c07053,0x4c0b0400204c02,0x501c02c1c02c53,0x4c020581c05402,0xa04d050ff0a014,0xa0100a0140a014,0x50281341404014,0x50140501484028,0x681009d8a09d66,0x9e1209e110401a,0x68100501505414,0x85a15852130401a,0x68100501505414,0x50100541032410,0xc050501505414,0xc050100501005,0xc0500c0901005,0x85c090440501009,0x40050580904405,0x14120301001410,0x24130141003013,0x14140241101412,0x14250840508430,0x15410c0050c044,0x14300140501405,0x9423014140140c,0x24110142109421,0x94250300508409,0x14230942108c0c,0x1e4790300502409,0x14230541508c0c,0x14100300503010,0x30140240502414,0x2303079]) n100_cfg n100_l7 n100_len7 rfl (by decide +kernel)
def n100_d8 : List (List Nat) := ((((n100_d8_0 ++ n100_d8_1) ++ (n100_d8_2 ++ n100_d8_3)) ++ ((n100_d8_4 ++ n100_d8_5) ++ (n100_d8_6 ++ n100_d8_7))) ++ (((n100_d8_8 ++ n100_d8_9) ++ (n100_d8_10 ++ n100_d8_11)) ++ ((n100_d8_12 ++ n100_d8_13) ++ (n100_d8_14 ++ (n100_d8_15 ++ n100_d8_16)))))
theorem n100_l8 : LevelN true n100_T 8 n100_d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n100_l8_0 n100_l8_1) (LevelN_append n100_l8_2 n100_l8_3)) (LevelN_append (LevelN_append n100_l8_4 n100_l8_5) (LevelN_append n100_l8_6 n100_l8_7))) (LevelN_append (LevelN_append (LevelN_append n100_l8_8 n100_l8_9) (LevelN_append n100_l8_10 n100_l8_11)) (LevelN_append (LevelN_append n100_l8_12 n100_l8_13) (LevelN_append n100_l8_14 (LevelN_append n100_l8_15 n100_l8_16)))))
def n100_x8 := toC16 n100_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_len8 : 196 = n100_d8.length := by decide +kernel
def n100_d9_0 : List (List Nat) := [[w118,w143,w147,w183,w213,w226],[w51,w118,w147,w183,w213,w226],[w89,w118,w147,w183,w213,w226],[w74,w118,w147,w183,w213,w226],[w101,w118,w147,w175,w183,w213,w226],[w36,w101,w118,w147,w183,w213,w226],[w101,w106,w118,w147,w183,w213,w226],[w101,w118,w147,w183,w197,w213,w226],[w22,w101,w118,w147,w183,w213,w226],[w56,w101,w118,w147,w183,w213,w226],[w101,w110,w118,w147,w183,w213,w226],[w58,w101,w118,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l9_0 : LevelN true n100_T 9 n100_d9_0 :=
  levelStep_fast (nl := 196) (nx := n100_x8) (hintWords 512 7 [0x601a170683c1e0f,0x341e0d0c834320d,0x6030fe06bf41afc,0x6432170c0602e17,0x5c2e170783c2e17,0x602e190c8602e17,0x5c30170c05c1e0f,0x40433000c83c32ff,0x3c1e0f8183e0419,0x601e0e0783c1c17,0x381e0e07064320e,0x601a0f0703c1c0f,0x34320d0c834300d,0x4141b040683c1a0f,0x3c1e0f0c0643218,0x641e180c060300f,0x3c33070cc18320f,0x3a100f0703c1e0f,0x381c180783c1e0f,0x3c1c0f078381c0e,0x3c1e0e0783c1c0f,0x381d090c0603018,0x432160f0783c1f0a,0x3c300e070621d0d,0x621e180c03c1e0f,0x4401c0f0703c3018,0x3c1e0f0783a220e,0x3c30180c4483018,0x6030180c0601e0f,0x6030180c0601e0f,0x45629130c0603018,0x46a33180783e2f16,0x6030180c062391b,0x6030180c0601e0f,0x486411f8f03c1f1d,0xc060f9203e4722,0x743003018600617,0x3c300e018603a03,0x5c30030700c3003,0x74061d018740617,0x343a030e80c3a03,0xc300306834300d,0x80060d018343018,0xc1a030680c4003,0x603219130341a0d,0x49430260c0804026,0x6407261309c3026,0xe50209380c3219,0x544d2901868401a,0x4b02a039589a5403,0x665a19138644020,0x101a04104b84027,0x34080d0205c300d,0x341a0d068101e0e,0x340819108340818,0x10340d068103221,0x4c01a15024bc1a1a,0x3408040a8341a04,0xbc0818178101a04,0xbc082f020bc3004,0x105e04178105e04,0x601a0d068341a04,0x101a04108104204,0x64420d02034080d,0x9830263e8984219,0x644219108604c18,0x4c8fb310c8843221,0x5c1a1702034087d,0x101a04078341c04,0x4245e04068101a04,0xbc0811898105e04,0x105e04178105e04,0x34080d06810082f,0x44300d06812660d,0x10340d06810320d,0x4d41a15024d01a1a,0x101a040a8341a04,0x441a040c834420d,0x34080d02034080d,0x4432190c8441a04,0x4e04d37131484d36,0x6422199d0467226,0x6676110c8642219,0x640603294f4a53c,0xc3a0e0180c3203,0xc3a030e80e281d,0x38061901864060e,0xc3a030e80c3a03,0x3442031080c421d,0x640619018342419,0xc42031080c4219,0x844212090840621,0x4f84219018640618,0x5a80169f8584016,0x842421068342427,0x5044212108484212,0x8432030d0843403,0x540742108640615,0x101a041050c4027,0x34080d0205c1c0d,0x34080d068101e0e,0x483016068128816,0x681a0d06810320d,0x51a8a0d06868080f,0x341a04a38342a04,0x101a04068100815,0x4a2a04178101c2f,0x105e04178102404,0x101a04020bc082f,0x34420d090340816,0x34080d020340819,0x842419090841a04,0x5282d490b1cc2d48,0x484212a60869616,0x4a9a210c8484219,0xc1c0339d3ce74e,0x6406190185c0619,0x49c06190c8600619,0x540060d068443219,0xc32200d00c3420,0x543351018643215,0xc0619018640603,0x7407160e80c3b0a,0xc3a030e80c3a03,0xc420310874061d,0x641a210c80c1a11,0x840621018840621,0x803e110c8642203,0x444e1fa987ea420,0x642219088642220,0x101a10105504027,0x3c1a0e0205c1a0f,0x34080d020101a10,0x45c082f0203c5e04,0xbc0810020bc082f,0x680804178105e10,0x34215510034201a,0x403221068403020,0x401e0d08064420d,0x54400d085584015,0x104204100104004,0x4034040d0344021,0x64422002080080d,0x682020100404219,0x404220080684d57,0x4040100d0843221,0x6c200f018382020,0x60201a0d00c1c03,0x40301f94842b01f,0x56ab219080643350,0x56c4e15080341a10,0x3f006030a86ab810,0xc3a0f0180c1e03,0x403a030e80e301d,0x74061d01840061d,0x34060d01834060d,0x34401a018342003,0x643e030680c341a,0x40400f10042ba19,0x580201a0fd7c355e,0x584321a0803c4020,0x82c41007880201a]) n100_cfg n100_l8 n100_len8 rfl (by decide +kernel)
def n100_d9_1 : List (List Nat) := [[w101,w113,w118,w147,w183,w213,w226],[w101,w118,w147,w183,w213,w226,w238],[w5,w101,w118,w147,w183,w213,w226],[w62,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w183,w202,w213,w226],[w38,w101,w118,w147,w183,w213,w226],[w41,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w183,w213,w226,w241],[w42,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w176,w183,w213,w226],[w25,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w178,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l9_1 : LevelN true n100_T 9 n100_d9_1 :=
  levelStep_fast (nl := 196) (nx := n100_x8) (hintWords 512 7 [0x102e150b8102a04,0x1008150203c2a0e,0x12161402034080d,0x1028040a4640814,0x500814020500814,0x542a04068540804,0x542a1502592c615,0x1032210a8103018,0x542a15020644215,0x682a150a8101e1a,0x341a040a8542965,0x840821021841a04,0x541a150d0103404,0x6432210a8502a04,0x54281a0d0683421,0x5034210d0842815,0x502a150a0504215,0xc070401bf40603,0x74071a0e80c3b0c,0xc3a030e80c3a03,0x5c060e01874061d,0x34060d0b80c1c03,0xc40030680c1a03,0x341a15068540620,0x643e150a80c2a03,0x56ce201007ecc19,0x603f6a0a87ed368,0x5b2d61f1100e5403,0x56da190a8644020,0x66a2030c80edf6e,0x5c040200d0802a19,0x343420ae00c3403,0x5c1a04068101a0d,0x3c1c0d020340817,0x5c41a0d020542a04,0x841a040c0341a04,0x340819108340819,0x36e40d0d010341a,0x34080d02011f40d,0x46c082f024345e04,0xbc082f020bc082f,0x340804178105e04,0x104204108101a04,0x341a1502034081a,0x843219108541a15,0x9ae815b98683426,0x644219108684215,0xc2a1a0d0542a21,0x3806150185c0615,0x5d42a1501be82a03,0x542a030c0542a03,0x542a1501dd83215,0xc34200a80ef177,0xc2a150a0684015,0x43806038280dfc03,0xc3a038e074061d,0x74061d01874061d,0xc1a033d8343a03,0xc40030680c1a7b,0x542a030a8500620,0x6af2190c87c2a0d,0x56f4150a0684020,0x503420100682a14,0x502a200a0502a15,0x5824190b0642416,0x48241809058240e,0x481e19070482412,0x5c320e090642419,0x582416090582416,0x6432160c8642c12,0x481a190c8642412,0x6432190c8342419,0x5832190c8643219,0x5832160c8483218,0x583016600583218,0x643219090602c18,0x4832120c8483212,0x4834190d04af619,0x5f03219090543219,0x45817e605f42a12,0x6022170c05c2c0e,0x841a11078383016,0x642c0d10c9c237f,0x5b00110c0602219,0x5423810b068221a,0x842a16c18470416,0x602c210c0582e18,0x582c110c0582c16,0x602cc30b30c2c11,0x442c210c0843016,0x30c4211a40844336,0x46f221b3086ba21,0x598cc60b0642c18,0x602c180b0602cc3,0x442c110b0442c11,0x3820c3c2b0f0816,0xa436100b83c2e29,0x618e80d0803c1c0f,0x68341a069d25210,0x1d032100c9d30010,0x1d02a10078602187,0xa4e8150d6242188,0xa41e741483ce817,0xa4e8293a0605274,0x681e101483c5210,0x1d030183a0a4e829,0x3c3410a95267f37,0x6ae7670d578201a,0x6830100c1d03074,0x1d0301a64b25921a,0x62834100d068201a,0x68201ac6040358b,0x60304d0b8609a0f,0x1349a18878609a4d,0x134304d0c1343018,0x13430180a934341a,0x601e18071343015,0x5c2e180c0389a18,0x4e030180c4943018,0x57c341aabd4e9540,0x636f415ba5a6d015,0x37232ac863f1c0d,0x603018cae532792,0x60341a0d0683018,0x542a22110543015,0x65c341acb0542a15,0x673379a0ae673015,0x67c2a19cf60f3a19,0x6b45a10ae80341a,0x88441a0d627461a,0x5c30150a0542822,0x501e0e0a8502a14,0x342a150a6902a15,0x642a150a0602a15,0x542a14d28542a14,0x54281a0a854281a,0xa030140b8a02815,0x5030280a0a03014,0xa028280a0a02828,0x602a140a0602814,0x9e96279c89c3027,0x5a82a140d068341a,0x6030180c0542815,0x542a140d068341a,0x68341a0a8882a15,0x5428140a854281a,0x3fc52210a0682a15,0x38520f070841e0e,0xa41e29070423a29,0x4432290886c200e,0x38521a080a45210,0x34202e10cb04229,0x46a010068874c21,0x682011a6084433a,0x86d821b0040420f,0x605da8d3860201a,0x4022190c8470010,0x685d960d040341a,0x403219080683411,0x5435ab086ab5215,0x64201a08868321a,0x6b58100d0443211,0x3824190803c3410,0x641a10070483210,0x64200d0c8642019,0x4830160c8435a16,0x54200f0c840341a,0x582a1a0c8435c19,0x382c120c8583212,0x4824128f0482c12,0x482c100b0482012,0x642c190c8582416,0x6820190c8482419,0x5834190c868201a,0x402c1a080582412,0x4832100d05b2e16,0x64241a0d064341a,0xa0281a080682012,0xa22014144182900,0x5c28150a47c5014,0x5050140a8501c14,0x5028280a0a02828,0x504e21138842814,0x54280d10ebc4215,0x843421088844211,0x54281410854281a,0x442a140c0576015,0x68341a0d0443219,0x3ec2a110a0542a14,0x542a140d0542a14,0x4434110a854281a,0x502a110a8642a1a,0x140a8542815]) n100_cfg n100_l8 n100_len8 rfl (by decide +kernel)
def n100_d9_2 : List (List Nat) := [[w101,w118,w147,w183,w213,w226,w251],[w8,w101,w118,w147,w183,w213,w226],[w27,w101,w118,w147,w183,w213,w226],[w101,w118,w147,w183,w204,w213,w226],[w13,w101,w118,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l9_2 : LevelN true n100_T 9 n100_d9_2 :=
  levelStep_fast (nl := 196) (nx := n100_x8) (hintWords 512 7 [0x5824190b0642416,0x48252009058240e,0x582416090582412,0x64240e090482c12,0x643216070483212,0x643212090643216,0x6432150c8683419,0x342419090343215,0x582c12090583219,0x542d980b6282c1a,0x5832120c8483016,0x642a120d04833b1,0x542415090643215,0x6c832150d0682a15,0x6832120d04b6619,0x4432fb0c83c321a,0x381c170885c6c0e,0x86a211da0841a11,0x60c23b6da888220d,0x6ac22150a8443024,0x6771b70d044341a,0x41c1d011b0843219,0x484480e124441c21,0x68340e088643211,0x4b44215070d82a44,0x53442219d8444821,0x5b44361108684211,0x9022190c8442a21,0x5449990ae2c341a,0x642a110c8443411,0x6834150abe02a19,0x54240e090542415,0x4832150a8481c12,0x6e42c15090342a15,0x642a120c0582a12,0x542a120d0542a12,0x6424140a854281a,0x50240e0a0483214,0x5024120904a4412,0x4828120a0482812,0x4824190b0643216,0x54281a0d0683419,0x582c12090582815,0x502c150a0682c1a,0x482a1409068241a,0x542a140abe02a15,0xa01e14810a02814,0x5246280a0a01e14,0x3c2815080a02828,0x401e15070502e15,0x5028100a0a02015,0x4f04f31138dc2814,0x6e82a150809e9c27,0x6834100a8401a15,0x5f46e140a8542810,0x5776150a8430837,0x5420180a8602bbc,0x5318100d0683410,0x5420150a0573e15,0x402a10de8543215,0x5428100d06835ac,0x54281a0a8402815,0x502a100a8682a15,0x6c201a148382015,0x40341a068403429,0x68342208068355c,0x6b56100d06b1210,0x54201a0d064201a,0x40c520f0d0683415,0x3c520f078a41e0f,0x40520f1483e4829,0xa434290a8405229,0x53e873d20cca5c41,0x588201a0d0682154,0x106fc410a8683415,0x682a100d0682185,0x6834100d05435a0,0x5420150d0682a10,0x150d054341a]) n100_cfg n100_l8 n100_len8 rfl (by decide +kernel)
def n100_d9 : List (List Nat) := (n100_d9_0 ++ (n100_d9_1 ++ n100_d9_2))
theorem n100_l9 : LevelN true n100_T 9 n100_d9 := (LevelN_append n100_l9_0 (LevelN_append n100_l9_1 n100_l9_2))
def n100_x9 := toC16 n100_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_len9 : 29 = n100_d9.length := by decide +kernel
def n100_d10_0 : List (List Nat) := [[w101,w118,w147,w183,w213,w226]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_l10_0 : LevelN true n100_T 10 n100_d10_0 :=
  levelStep_fast (nl := 29) (nx := n100_x9) (hintWords 512 7 [0x3c2efb07be82e0f,0x5c1efd0c03c30fc,0x3c1e0f0783c2e0f,0x61fefe0c05c1e17,0x3c1f0481c0a0300,0x42831098441e0d05,0x62180f078621618,0x4401e0f87c38310d,0x4581f158a44e2511,15]) n100_cfg n100_l9 n100_len9 rfl (by decide +kernel)
def n100_d10 : List (List Nat) := n100_d10_0
theorem n100_l10 : LevelN true n100_T 10 n100_d10 := n100_l10_0
def n100_x10 := toC16 n100_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_len10 : 1 = n100_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n100_L : LowN true n100_R n100_T 11 :=
  lowSearch n100_B n100_l10 (by decide +kernel)


def raw : Nat := 18389301329428213551
def wit : Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [1]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [14, 13]⟩, ⟨.not, [12]⟩, ⟨.or, [16, 15]⟩, ⟨.or, [17, 8]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n100_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 5) (p3 := 7)
    (by decide +kernel) (by decide +kernel) n100_B n100_L h hlt

end PEqualNP.Outside.V_meta_128120__k13

theorem PEqualNP.Outside.V_meta_128120__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389301329428213551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389301329428213551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128120__k13.upper, PEqualNP.Outside.V_meta_128120__k13.lower⟩
