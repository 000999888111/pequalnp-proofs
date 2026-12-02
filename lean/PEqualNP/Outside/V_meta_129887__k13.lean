import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129887__k13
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
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
abbrev BitStream := Nat × Nat × List Nat
def bsRefill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1 + 63, ws)
def bsAdv (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n, s.2.1 - n, s.2.2)
def rdSt1 (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse, st)
  | n + 1, st, acc =>
    let s := bsRefill st
    let word := get16D words (s.1 &&& ((1 <<< width) - 1))
    rdSt1 words width n (bsAdv s width) (word :: acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def rdSts (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n + 1, st =>
    let s := bsRefill st
    let used := maskWords roots s.1
    let p := rdSt1 words width ((s.1 >>> nw) &&& 15) (bsAdv s (nw + 4)) []
    mergeWords used p.1 :: rdSts roots words width nw n p.2
def decStates (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  rdSts roots words width roots.length n (0, 0, data)


def wBank : List (List Nat) := [[0xfffff0f0fffff0f0,0xaaaa0000aaaa,0xaaaaa0a0aaaaa0a0,0x2222222222222222,0xeeeeeeeeeeeeeeee,0xaaaaaaaa,0xf0f00000f0f0,0xff00f000ff00f000,0xfffff000fffff000,0xffffccccffffcccc,0xffffff00ffffff00,0xa0a0a0a0a0a0a0a,0xffffaaaaffffaaaa,0xff000000ff0000,0x3333303033333030,0xcccceeeecccceeee],[0x5555505055555050,0xeeee0000eeee,0xffff0a0affff0a0a,0x3300330033003300,0xa0a0a0a0a0a0a0a0,0xcc00cc00cc00cc00,0x222200002222,0x3030303030303030,0xaa00aa00aa00aa00,0xffffffffcc00cc00,0xffff2222ffff2222,0xaaaa0a0aaaaa0a0a,0xaa0aaa00aa0aaa,0x3333000033330000,0x5555000055550000,0xcccc0000cccc],[0xaaaa0000aaaa0000,0xaaaaaaaa00000000,0xf000f000f000f000,0xff000000ff000000,0x5500550055005500,0xffff3030ffff3030,0xfafafafafafafafa,0x8888888888888888,0x3333222233332222,0xfafa0000fafa,0xfffff000,0xa0a00000a0a,0xffffaa00ffffaa00,0xffff4444ffff4444,0xfcfcfcfcfcfcfcfc,0xe0e0e0e0e0e0e0e0],[0xaaaaa0a0,0xaaa00000aaa,0xaaaaaaaa88008800,0x22aa22aa22aa22aa,0xf000f000f000f0,0x4444444444444444,0xa0a00000a0a0,0xfc00fc00fc00fc00,0xcceeceeecceeceee,0x2222202022222020,0xffff5050ffff5050,0x5050505050505050,0xfffff0f055555050,0x88888a8a88888a8a,0xddddccccddddcccc,0xffffa0a0ffffa0a0],[0xcece0000cece,0xffffaaaa,0xffff5500ffff5500,0xccccceeeccccceee,0xaaaa2222aaaa2222,0xffffffff0000cccc,0xf0f05050f0f05050,0xcececececececece,0xa0f0a0f0a0f0a0f0,0xaaaafafaaaaafafa,0xfffff0f0,0xff000000ff00,0xffccfcccffccfccc,0x8a8a00008a8a,0xddddd0d0ddddd0d0,0xeeeeeeee],[0xff003300ff003300,0xcc44c444cc44c444,0xf0f0fafaf0f0fafa,0xdddddcdcdddddcdc,0x8a8a8a8a8a8a8a8a,0xeeee0000eeee0000,0xffaaffaaffaaffaa,0xeeeee0e0eeeee0e0,0xaaaa2020aaaa2020,0xcccccececccccece,0xcccc4444cccc4444,0xfa00fa00fa00fa00,0xccccfcfcccccfcfc,0xf0f00000f0f00000,0xfffffaaafffffaaa,0xcc0ccc00cc0ccc],[0xeeeeececeeeeecec,0xaaaaaaaa00000aaa,0xffffcc00ffffcc00,0x3232323232323232,0xdcdcdcdcdcdcdcdc,0xaaaaffaaaaaaffaa,0x33ff30f033ff30f0,0xaaaaaaaa00000a0a,0xaaaaaaaa00008888,0xee00ee00ee00ee,0xbbbbaaaabbbbaaaa,0xaa00ff00aa00ff00,0xcc00ff00cc00ff00,0xffccffccffccffcc,0x33ff330033ff3300,0xfcccfcccfcccfccc],[0xbbbbbababbbbbaba,0xaa00aaaaaa00aaaa,0xf000f000f000f00,0xeaeaeaeaeaeaeaea,0xff55ff00ff55ff00,0xee00eeeeee00eeee,0xccffccccccffcccc,0xaaaaa0a000000000,0x22ee22ee22ee22ee,0xffffffff55555050,0xe0e0e0e0e0e0e0e,0xd0d0d0d0d0d0d0d0,0xffffffff44444444,0xffffeeeeffffeeee,0xff00f000ff00f0,0x8888aaaa8888aaaa],[0xaa00aa00aa00aa,0xf2f2f2f2f2f2f2f2,0xf0f00000f0f0000,0xddccddccddccddcc,0xf000f0f0f000f0f0,0xee00ee00ee00ee00,0xff22f222ff22f222,0x55ff50f055ff50f0,0xfffffa0afffffa0a,0xffff3030,0xff003000ff003000,0x888800008888,0xfffff4f4fffff4f4,0xbb00bb00bb00bb00,0xffffffff55005500,0xc0c0f0f0c0c0f0f0],[0xaaffaaaaaaffaaaa,0xff33ff00ff33ff00,0xfff00000fff0000,0x55555000fffff000,0xfffff00000000000,0xee0eee00ee0eee,0xfffff0f0cc00c000,0xcc00fc00cc00fc00,0xbaba0000baba,0xffffffff00008888,0xaaa0aaa0aaa0aaa,0x3030baba3030baba,0xf0f0a0a0f0f0a0a,0x5555aaaa5555aaaa,0x6666666666666666,0xeeeececeeeeecece],[0x2222323222223232,0x2020202020202020,0x202020202020202,0xeecceecceecceecc,0xfffffcccfffffccc,0xaaaaaa00aaaaaa00,0xa0aaaaa0a0aaaaa,0xc0c0c0c0c0c0c0c0,0xf3f3f0f0f3f3f0f0,0x1f1f00001f1f0000,0xf0f000f0f0f000f0,0xf0f0f000f0f0f0,0xffffffff00000aaa,0xcccc6666cccc6666,0xf000faaaf000faaa,0x1111101011111010],[0xdd00dd00dd00dd00,0x2a2a2a2a2a2a2a2a,0xfafaf0f0fafaf0f0,0xbbbbb0b0bbbbb0b0,0xaa0aaa0aaa0aaa0a,0xcceecceecceeccee,0xecececececececec,0xaaaaeeeeaaaaeeee,0xcfcfcccccfcfcccc,0xff110000ff110000,0xf0c0f0c0f0c0f0c0,0x5555550077ff7700,0xff0aaa00ff0aaa,0xff00fcccff00fccc,0xaa22a222aa22a222,0xff00faaaff00faaa],[0xfaaa0000faaa,0x3322322233223222,0x5555101055551010,0xaaaaa000aaaaa000,0xbaba3030baba3030,0xff00f500ff00f500,0x2222eeee2222eeee,0x22aa000022aa,0x2a2a00002a2a,0xaa00fa00aa00fa00,0xff007700ff007700,0x2200222222002222,0xbabababababababa,0x2222aaaa2222aaaa,0xffff3300ffff3300,0xffff5a5affff5a5a],[0x7777707077777070,0xffaafaaaffaafaaa,0xaaaaaa00aaaaaa,0xfc00fc00fc00fc,0x5050f0f05050f0f0,0xa0a0aaaaa0a0aaaa,0xf0a0f0a0f0a0f0a0,0xf0fff0f0f0fff0f0,0xfff0f0f0fff0f0f0,0xdddd0000dddd0000,0xa2a2a2a2a2a2a2a2,0xeeee0e0eeeee0e0e,0xeeeecccceeeecccc,0xcccc0000cccc0000,0xfff0fff0fff0fff0,0xc0c0c0c0c0c0c0c],[0xff1fff00ff1fff00,0xe000ff00e000ff00,0x1f001f001f001f00,0xa0f0f0f0a0f0f0f0,0x55000000550000,0xf00ff000f00ff00,0xf0f0c0c0f0f0c0c0,0x5500000055000000,0xbbaabbaabbaabbaa,0x5555444455554444,0xaaff0000aaff0000,0xa0a22aa2aaa,0x5555505077ff70f0,0xf0f05a5af0f05a5a,0xccccc444ccccc444,0xfffff00055555000],[0xf2f20000f2f2,0xffff2020ffff2020,0x22022200220222,0x22aa20a022aa20a0,0x3222322232223222,0xaaaaaaaa00008a8a,0xffffffffff00f000,0xf222f222f222f222,0xffff0aaaffff0aaa,0xffff0202ffff0202,0xffffd0d0ffffd0d0,0x3b3b0a0a3b3b0a0a,0xffff0e0effff0e0e,0xffffbabaffffbaba,0xffffaa00,0x323200003232],[0x3030323230303232,0xcc00eeaacc00eeaa,0xffffc0c0ffffc0c0,0xb0b00000b0b0,0xffffee00ffffee00,0xffffceceffffcece,0xe0eeeee0e0eeeee,0xeecceeeeeecceeee,0x3333101033331010,0x3333202033332020,0xaaffa0f0aaffa0f0,0x5a5a5a5a5a5a5a5a,0x8888808088888080,0xaa00a000aa00a000,0xfaaafaaafaaafaaa,0xffffdcdcffffdcdc],[0xffffddccffffddcc,0xffffeeccffffeecc,0xfa00fa00fa00fa,0xf0a0f0a0f0a0f0a,0xa0a0f0f0a0a0f0f0,0xf5f5f0f0f5f5f0f0,0xfafafafa,0xa2a20000a2a2,0xfcfc0000fcfc,0xa8a8a8a8a8a8a8a8,0xffffffff50505050,0xffff8888ffff8888,0x2222020222220202,0x2222f2f22222f2f2,0xeeaaeeaaeeaaeeaa,0xaaaa8888aaaa8888],[0x2200220022002200,0x2222000022220000,0x3333330033333300,0x33ff22aa33ff22aa,0xfcfc0000fcfc0000,0xeeeeffeeeeeeffee,0x5511550055115500,0x7733550077335500,0xffff00eeffff00ee,0xeeeeee00eeeeee,0xff00cc00ff00cc,0x11ff000011ff0000,0xffaa0000ffaa0000,0xffcc0000ffcc0000,0xffe0ffe0ffe0ffe0,0xff0f0000ff0f0000],[0x5544554455445544,0x5555550055555500,0xfff0ff00fff0ff00,0xff00aa00ff00aa00,0xffaaaaaaffaaaaaa,0xeeeeeeeecc44c444,0xaaaaaaaaaaa,0xccffceeeccffceee,0xf00aa00af00,0xbb33ba30bb33ba30,0xdd55d050dd55d050,0xdd55dc50dd55dc50,0xffffffff00008a8a,0xcccccccc,0xffff2222,0xf0f02020f0f0202],[0xfcfcdcdcfcfcdcdc,0xe0e00000e0e,0xf0f01010f0f01010,0xeee00000eee,0x5a5a00005a5a,0xccccc4c4ccccc4c4,0xfcfcf4f4fcfcf4f4,0xffffffffcccccccc,0xe0e00000e0e0,0xf0f0fefef0f0fefe,0xffff3232ffff3232,0xf4f40000f4f4,0x3300300033003000,0x222022202220222,0xa0acece0a0acece,0xeee0eee0eee0eee],[0xffff2200ffff2200,0xffffdd00ffffdd00,0x22222a2a22222a2a,0xcc00cf00cc00cf00,0xaa00af00aa00af00,0xceeeceeeceeeceee,0xcfcf8a8acfcf8a8a,0xffff4e4effff4e4e,0xffffb0b0ffffb0b0,0xffff3a3affff3a3a,0xffff8a8affff8a8a,0xfffff0f0ffff5050,0xaa000000aa00,0xff005500ff005500,0xf0f0f0f050505050,0xaaaafafa],[0x303000003030,0xc0caeae0c0caeae,0x4444eeee4444eeee,0x5050fafa5050fafa,0xb0b0b0b0b0b0b0b0,0xc0c0eaeac0c0eaea,0xfafa5050fafa5050,0xffff0c0cffff0c0c,0xf4f4f4f4f4f4f4f4,0xaeaeaeaeaeaeaeae,0x22002200220022,0x202222202022222,0x8888cccc8888cccc,0xbbbb0000bbbb0000,0xffffffff55550000,0xceceeeeececeeeee],[0xcccc8888cccc8888,0x2020222220202222,0xff22ff22ff22ff22,0xfcfcccccfcfccccc,0xffccccccffcccccc,0x3322332233223322,0x3330333033303330,0xf0f0a0a0f0f0a0a0,0x3333300033333000,0x88aa88aa88aa88aa,0xeeceeeceeeceeece,0xeeeeeecceeeeeecc,0xccccc0c0ccccc0c0,0xee0eee0eee0eee0e,0xeeeeee00eeeeee00,0xccfcccfcccfcccfc],[0xff50ff50ff50ff50,0x33ff000033ff0000,0x3333203033332030,0x5f0f4c0c5f0f4c0c,0xaa55ff00aa55ff00,0xf5f0d5c0f5f0d5c0,0xee000000ee0000,0x55ff550055ff5500,0xffff0000ffff00,0xf003f000f003f00,0xf3f00000f3f0000,0x4444004444440044,0x4444554444445544,0x4444ff444444ff44,0x4455000044550000,0x5050005050500050],[0x5544000055440000,0xe0e0f0f0e0e0f0f0,0xee00ff00ee00ff00,0xff11ff00ff11ff00,0xeeccffcceeccffcc,0x5f0f00005f0f0000,0x7755330077553300,0xecfcecfcecfcecfc,0xffffa0f0ffffa0f0,0xaa88ffccaa88ffcc,0xaaff88ccaaff88cc,0xaaffaaeeaaffaaee,0xeeee00eeeeee00ee,0xff00ffeeff00ffee,0xaafaaaaaaafaaaaa,0xf0000000f00000],[0xff00aa00ff00aa,0x1111000011110000,0xccff0000ccff0000,0xf0000000f0000000,0xf0f0f000f0f0f000,0xff000f00ff000f00,0xff00cc00ff00cc00,0xff00fff0ff00fff0,0xccccffccccccffcc,0xaaaaa0f0880080f0,0xfffff444cc44c444,0xfffffa0a,0xaaaaaaaa88888888,0xd2d20000d2d2,0xa0a0a0a00000a0a,0x33ff300033ff3000],[0x55555500fffff500,0x55559a9a55559a9a,0x99999a9a99999a9a,0xaaaaaaaa22222222,0xeeeeeeeeccccceee,0xaafaaafa88f088f0,0xbb00bababb00baba,0xf0f01e1ef0f01e1e,0xffffd2d2ffffd2d2,0xcceec0e0cceec0e0,0xaaaa,0xaaaa2020,0xffaafaaa,0x32fa000032fa,0xff007500ff007500,0x33330a0a33330a0a],[0x3333a0a03333a0a0,0x50505a5a50505a5a,0x5555a0a05555a0a0,0xfafa5a5afafa5a5a,0xff003100ff003100,0xffff313100000000,0xffffffff0000cece,0xff00ffceff00ffce,0xceee0000ceee,0xff00f100ff00f100,0xff003700ff003700,0xffffffff0000c8c8,0x202cece0202cece,0xc0c2e2e0c0c2e2e,0x1133103011331030,0x7777727277777272],[0x2233203022332030,0xbb00ba00bb00ba00,0xffff3000ffff3000,0x3333baba3333baba,0x4444cece4444cece,0x5050a0a05050a0a0,0x55005500ff007700,0xa0a05050a0a05050,0x5555d0d05555d0d0,0x5555dcdc5555dcdc,0xa5a50000a5a50000,0x7733753077337530,0xffffa000ffffa000,0xfafafafaf0f0f8f8,0xffaaffaaff00ff88,0xfafafafaf8f0f8f0],[0xaaaaafaf00000000,0xba003000ba003000,0xbb00b000bb00b000,0xcccc2222cccc2222,0xcccc4e4ecccc4e4e,0xcccc8a8acccc8a8a,0xd2d2d2d2d2d2d2d2,0xdd22dd22dd22dd22,0xdddd2222dddd2222,0xeeee2020eeee2020,0xf000feeef000feee,0xf0f07272f0f07272,0xf2f2d0d0f2f2d0d0,0xfafafafa0000c8c8,0xfafafafac800c800,0xfb33fa00fb33fa00],[0xfd55fc00fd55fc00,0xfdfd2020fdfd2020,0xff003b00ff003b00,0xffffffff0000c4c4,0xffff303055551010,0xffffaaaacc008800,0xffffce0affffce0a,0xff33fc00ff33fc00,0xff00b000ff00b000,0xff00f400ff00f400,0xfffff0f011111010,0xfffff0f044444040,0xfffff0f055005000,0xfffffcfcdddddcdc,0xfffff4f400000000,0xff44f444ff44f444],[0xffffffff0000aaaa,0xfd00fc00fd00fc00,0xdddddcccdddddccc,0xaaaaaa00,0xf0f0a0a0f0f0,0xff00aa00ff00,0xf000f000fa00fa,0xf000f000fa00fa00,0xffffff00ff55ff00,0xfffff0f0f5f5f0f0,0xffffccccddddcccc,0xffffa0a0,0xf0f0d0d0f0f0d0d0,0xf0f0f2f2f0f0f2f2,0xa8a80000a8a8,0x3030b0b03030b0b0],[0x3333aaaa3333aaaa,0xccccececccccecec,0xcccceecccccceecc,0xfcfc5454fcfc5454,0xffccddccffccddcc,0xffffffff00000a0a,0xaeae0000aeae,0xc4c40000c4c4,0xc8c80000c8c8,0xeaea0000eaea,0xee000000ee00,0xeeaa0000eeaa,0xff001100ff001100,0x2222a2a22222a2a2,0xeeeeaeaeeeeeaeae,0xeeeefefeeeeefefe],[0xf5000000f500,0xfa000000fa00,0xa0a0a000a0a0a,0x22222200222222,0xfafafa00fafafa,0x2020a0a02020a0a,0x20a020a020a020a,0x8080a0a08080a0a,0xa0a02020a0a0202,0xc0c0e0e0c0c0e0e,0xfff0aaa0fff0aaa,0x1010f0f01010f0f0,0x2020303020203030,0x2020f0f02020f0f0,0x2202220222022202,0x2222220022222200],[0xd0d0f0f0d0d0f0f0,0xdd00ff00dd00ff00,0xfd00fd00fd00fd00,0xff02ff02ff02ff02,0xff22ff00ff22ff00,0xf2f2f0f0f2f2f0f0,0xfdfdf0f0fdfdf0f0,0x2232223222322232,0x2233222222332222,0x22f222f222f222f2,0x22ff222222ff2222,0x2323222223232222,0x2f2f22222f2f2222,0x3232222232322222,0x3232fafa3232fafa,0x32fa32fa32fa32fa],[0x3322222233222222,0x3333020233330202,0x3333110033331100,0x3333220033332200,0x3f3f2a2a3f3f2a2a,0x4444f4f44444f4f4,0x4e4e4e4e4e4e4e4e,0x5555500055555000,0x88888c8c88888c8c,0x55aa55aa55aa55aa,0x5f5f0a0a5f5f0a0a,0x7272727272727272,0x7373505073735050,0x7575303075753030,0x7777222277772222,0x8080a0a08080a0a0],[0x8a8a00008a8a0000,0xaaaa0202aaaa0202,0xaaaa2200aaaa2200,0xb3b3a0a0b3b3a0a0,0xc0c0e0e0c0c0e0e0,0xc8c8fafac8c8fafa,0xccccfefeccccfefe,0xcceeeeeecceeeeee,0xce0ace0ace0ace0a,0xcece0000cece0000,0xcece0a0acece0a0a,0xdddddd00dddddd00,0xddddddccddddddcc,0xe0e0eeeee0e0eeee,0xececeeeeececeeee,0xeeeeeaeaeeeeeaea],[0xfefef0f0fefef0f0,0xf0f02020f0f02020,0xf2f22222f2f22222,0xf3f3a2a2f3f3a2a2,0xf5f5a0a0f5f5a0a0,0xfafa3232fafa3232,0xff00fc00ff00fc00,0xff0a0a0aff0a0a0a,0xff222222ff222222,0xffff22aaffff22aa,0xffff2a2affff2a2a,0xffff5454ffff5454,0xfffff5f0fffff5f0,0xffffa2a2ffffa2a2,0xffffa8a8ffffa8a8,0xfffffaf0fffffaf0],[0xffffececffffecec,0xffffff0055555500,0xff00f0f0ff00f0f0,0xeeffeeeeeeffeeee,0xfdfdfcfcfdfdfcfc,0xf0f0f0f0fafafafa,0xff00ff0055005500,0xff00ff00ffaaffaa,0xffff000055550000,0xffff0000ffffaaaa,0xffaaffaa,0xffffff00,0xcccc0c0ccccc0c0c,0x3030f0f03030f0f0,0x5454545454545454,0x5550555055505550],[0xaa22aa22aa22aa22,0xaa88aa88aa88aa88,0xaaa0aaa0aaa0aaa0,0xaaeeaaeeaaeeaaee,0xaafaaafaaafaaafa,0xafafaaaaafafaaaa,0xcc00cccccc00cccc,0xcc44cc44cc44cc44,0xeeeeaaaaeeeeaaaa,0xfafaaaaafafaaaaa,0xfffffcfcfffffcfc,0xff00ffccff00ffcc,0xff44ff44ff44ff44,0xfcfcf0f0fcfcf0f0,0xcc00cc00cc00cc]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 3 2 2 4 5 0xf n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := decStates n0_I wBank 10 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x1a1a1a1a1a1a1a1a
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n1_B n0_B n0_L (by decide +kernel)
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,8,0x10]
def n1_QM : List Nat := [1,4,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 1 1 31 3 5 32 0x421 0x7fff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d3_0 := decStates n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 2 [0x1e0]) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x1e1e1e1e1e1e1e1e
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n2_B n0_B n0_L (by decide +kernel)
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4,8,0x10]
def n2_QM : List Nat := [1,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := decStates n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 2 [0x2e0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0x2c2c2c2c2c2c2c2c
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,0x20]
def n3_QM : List Nat := [1,2,0x10,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := decStates n3_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 2 [0x1e0]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x2e2e2e2e2e2e2e2e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,0x20]
def n4_QM : List Nat := [1,0x10,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d2_0 := decStates n4_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 0 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 := lowSearch n4_B n4_l2 (by decide +kernel)

def n5_T : Nat := 0x3e3e3e3e3e3e3e3e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n5_B n0_B n0_L (by decide +kernel)
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x10,0x20]
def n5_QM : List Nat := [1,0x40,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 1 1 7 5 3 8 0x1249 0x7fff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d3_0 := decStates n5_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 2 [0x1e0]) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 := lowSearch n5_B n5_l3 (by decide +kernel)

def n6_T : Nat := 0x6e6e6e6e6e6e6e6e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n6_B n0_B n0_L (by decide +kernel)
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,0x20,0x40]
def n6_QM : List Nat := [1,0x10,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 1 1 7 5 3 8 0x1249 0x7fff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d3_0 := decStates n6_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 2 [0x1e0]) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0x7e7e7e7e7e7e7e7e
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[0],[0,1],[1],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,0x10,0x20,0x40]
def n7_QM : List Nat := [1,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 3 6 2 4 0x555 0xfff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0,11,7,1,2,9,6,10,15,8,3,12]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d2_0 := decStates n7_I wBank 10 3 [0x408b15070081394]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 0 []) n7_cfg (LevelN_nil true n7_T 1) rfl rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
def n7_x2 := toC16 n7_d2
set_option maxHeartbeats 0 in
theorem n7_len2 : 3 = n7_d2.length := by decide +kernel
def n7_d3_0 := decStates n7_I wBank 10 3 [0x83c271e058f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 := levelStep_fast (nl := 3) (nx := n7_x2) (decHints n7_P 4 [0x21]) n7_cfg n7_l2 n7_len2 rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
def n7_x3 := toC16 n7_d3
set_option maxHeartbeats 0 in
theorem n7_len3 : 3 = n7_d3.length := by decide +kernel
def n7_d4_0 := decStates n7_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4_0 : LevelN true n7_T 4 n7_d4_0 := levelStep_fast (nl := 3) (nx := n7_x3) (decHints n7_P 12 [0xba9280176543]) n7_cfg n7_l3 n7_len3 rfl (by decide +kernel)
def n7_d4 : List (List Nat) := n7_d4_0
theorem n7_l4 : LevelN true n7_T 4 n7_d4 := n7_l4_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 5 := lowSearch n7_B n7_l4 (by decide +kernel)

def n8_T : Nat := 0xacacacacacacacac
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,0x20,0x80]
def n8_QM : List Nat := [1,2,0x10,0x40]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 15 4 4 16 0x1111 0xffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n8_d2_0 := decStates n8_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 1) rfl rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 3 := lowSearch n8_B n8_l2 (by decide +kernel)

def n9_T : Nat := 0x2e002e002e002e
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,0x20]
def n9_QM : List Nat := [1,0x10,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d3_0 := decStates n9_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 0 []) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 := lowSearch n9_B n9_l3 (by decide +kernel)

def n10_T : Nat := 0x2ee02ee02ee02ee
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200]
def n10_QM : List Nat := [1,0x10,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d3_0 := decStates n10_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 0 []) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 := lowSearch n10_B n10_l3 (by decide +kernel)

def n11_T : Nat := 0x3ec03ec03ec03ec
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := [(0x3333333333333333,4,[0,3,2],false),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x505050505050505,3,[1,3],false)]
set_option maxHeartbeats 0 in
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n11_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n11_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n11_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n11_B n0_B n0_L (by decide +kernel)
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [4,8,0x20,0x40,0x80,0x100,0x200]
def n11_QM : List Nat := [1,2,0x10,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0,1,3,2]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n11_d5_0 := decStates n11_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l5_0 : LevelN true n11_T 5 n11_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 15 [0x7e011131132e13e0,0x1e2]) n11_cfg (LevelN_nil true n11_T 4) rfl rfl (by decide +kernel)
def n11_d5 : List (List Nat) := n11_d5_0
theorem n11_l5 : LevelN true n11_T 5 n11_d5 := n11_l5_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 6 := lowSearch n11_B n11_l5 (by decide +kernel)

def n12_T : Nat := 0x3ee03ee03ee03ee
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n12_B n5_B n5_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x100,0x200]
def n12_QM : List Nat := [1,0x10,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d4_0 := decStates n12_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 2 [0x5e0]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 := lowSearch n12_B n12_l4 (by decide +kernel)

def n14_T : Nat := 0xaee0aee0aee0aee
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x800]
def n14_QM : List Nat := [1,0x10,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d3_0 := decStates n14_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 0 []) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 := lowSearch n14_B n14_l3 (by decide +kernel)

def n15_T : Nat := 0xefa0efa0efa0efa
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n15_B n5_B n5_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800]
def n15_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d4_0 := decStates n15_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 2 [0x5e0]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 := lowSearch n15_B n15_l4 (by decide +kernel)

def n16_T : Nat := 0x1aba1aba1aba1aba
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n16_B n1_B n1_L (by decide +kernel)
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,0x10,0x20,0x80,0x200,0x800,0x1000]
def n16_QM : List Nat := [1,4,0x40,0x100,0x400,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d4_0 := decStates n16_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 2 [0x5e0]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 := lowSearch n16_B n16_l4 (by decide +kernel)

def n18_T : Nat := 0x1ffa1ffa1ffa1ffa
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := [(0x3333333333333333,5,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n18_B n7_B n7_L (by decide +kernel)
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[2]],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000]
def n18_QM : List Nat := [1,4,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[0]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n18_d5_0 := decStates n18_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 2 [0xcfe0]) n18_cfg (LevelN_nil true n18_T 4) rfl rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 := lowSearch n18_B n18_l5 (by decide +kernel)

def n19_T : Nat := 0x1ffe1ffe1ffe1ffe
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0x3333333333333333,5,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n19_B n7_B n7_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[0],[0,2],[2]],[1,2,3,4,5,6,7,8,9,10,11,12],[0,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000]
def n19_QM : List Nat := [1,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d5_0 := decStates n19_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5_0 : LevelN true n19_T 5 n19_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 2 [0xbfe0]) n19_cfg (LevelN_nil true n19_T 4) rfl rfl (by decide +kernel)
def n19_d5 : List (List Nat) := n19_d5_0
theorem n19_l5 : LevelN true n19_T 5 n19_d5 := n19_l5_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 6 := lowSearch n19_B n19_l5 (by decide +kernel)

def n21_T : Nat := 0x2efc2efc2efc2efc
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n21_B n7_B n7_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13],[0,1,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def n21_QM : List Nat := [1,2,0x100,0x1000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d5_0 := decStates n21_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5_0 : LevelN true n21_T 5 n21_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 2 [0xafe0]) n21_cfg (LevelN_nil true n21_T 4) rfl rfl (by decide +kernel)
def n21_d5 : List (List Nat) := n21_d5_0
theorem n21_l5 : LevelN true n21_T 5 n21_d5 := n21_l5_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 6 := lowSearch n21_B n21_l5 (by decide +kernel)

def n22_T : Nat := 0x2efe2efe2efe2efe
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0x5555555555555555,3,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 0) n22_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n22_B n4_B n4_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def n22_QM : List Nat := [1,0x100,0x1000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[3,0,2,1]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d3_0 := decStates n22_I wBank 10 2 [0x10782217]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 0 []) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
def n22_d3 : List (List Nat) := n22_d3_0
theorem n22_l3 : LevelN true n22_T 3 n22_d3 := n22_l3_0
def n22_x3 := toC16 n22_d3
set_option maxHeartbeats 0 in
theorem n22_len3 : 2 = n22_d3.length := by decide +kernel
def n22_d4_0 := decStates n22_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 := levelStep_fast (nl := 2) (nx := n22_x3) (decHints n22_P 4 [0x3210]) n22_cfg n22_l3 n22_len3 rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 := lowSearch n22_B n22_l4 (by decide +kernel)

def n23_T : Nat := 0x3efe3efe3efe3efe
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n23_B n5_B n5_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[1]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n23_QM : List Nat := [1,0x100,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d4_0 := decStates n23_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 2 [0x5e0]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 := lowSearch n23_B n23_l4 (by decide +kernel)

def n24_T : Nat := 0x7efe7efe7efe7efe
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n24_B n7_B n7_L (by decide +kernel)
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[],[0],[0,1],[1],[1,0],[0,1,0]],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n24_QM : List Nat := [1,0x100,0x8000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 7 13 3 8 0x1249249249 0x7fffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n24_d5_0 := decStates n24_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5_0 : LevelN true n24_T 5 n24_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 2 [0xcfe0]) n24_cfg (LevelN_nil true n24_T 4) rfl rfl (by decide +kernel)
def n24_d5 : List (List Nat) := n24_d5_0
theorem n24_l5 : LevelN true n24_T 5 n24_d5 := n24_l5_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 6 := lowSearch n24_B n24_l5 (by decide +kernel)

def n25_T : Nat := 0x88a088a088a088a0
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [0x20,0x80,0x800,0x8000]
def n25_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d3_0 := decStates n25_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 0 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 := lowSearch n25_B n25_l3 (by decide +kernel)

def n26_T : Nat := 0x88b088b088b088b0
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 1) n26_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 4) n26_B n4_B n4_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [0x10,0x20,0x80,0x800,0x8000]
def n26_QM : List Nat := [1,2,4,8,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[3,0,1,2]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n26_d3_0 := decStates n26_I wBank 10 2 [0x9c78341b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 0 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxHeartbeats 0 in
theorem n26_len3 : 2 = n26_d3.length := by decide +kernel
def n26_d4_0 := decStates n26_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 := levelStep_fast (nl := 2) (nx := n26_x3) (decHints n26_P 4 [0x3210]) n26_cfg n26_l3 n26_len3 rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 := lowSearch n26_B n26_l4 (by decide +kernel)

def n27_T : Nat := 0xa8aca8aca8aca8ac
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,0x20,0x80,0x800,0x2000,0x8000]
def n27_QM : List Nat := [1,2,0x10,0x40,0x100,0x200,0x400,0x1000,0x4000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[0]]
def n27_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n27_d3_0 := decStates n27_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 0 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 := lowSearch n27_B n27_l3 (by decide +kernel)

def n29_T : Nat := 0xeee2eee2eee2eee2
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0xff00ff00ff00ff,3,[2,0,1],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n29_B n8_B n8_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[2]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n29_QM : List Nat := [1,4,8,0x10,0x100,0x1000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n29_d3_0 := decStates n29_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 1 [0]) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 := lowSearch n29_B n29_l3 (by decide +kernel)

def n31_T : Nat := 0xffefa000ffefa
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n31_B n11_B n11_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19],[0,2,8,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000]
def n31_QM : List Nat := [1,4,0x100,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 1 1 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[0]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n31_d6_0 := decStates n31_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_0 : LevelN true n31_T 6 n31_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 2 [0x24fe0]) n31_cfg (LevelN_nil true n31_T 5) rfl rfl (by decide +kernel)
def n31_d6 : List (List Nat) := n31_d6_0
theorem n31_l6 : LevelN true n31_T 6 n31_d6 := n31_l6_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 7 := lowSearch n31_B n31_l6 (by decide +kernel)

def n32_T : Nat := 0x2efefe002efefe
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,17,25),(4,4,20)]
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := [(0x3333333333333333,4,[0,2,3,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0x55005500550055,3,[1,2,4],false)]
set_option maxHeartbeats 0 in
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n32_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 16) n32_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n4_B n4_L (by decide +kernel)
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,2,3)]),(4,[]),(2,[(1,0,1)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,21],[0,8,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t := mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n32_QM : List Nat := [1,0x100,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 7 7 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_P : List (List Nat) := [[2,0,1,7,3,10,9,11,12,13,6,16,14,17,15,8],[5,4,18]]
def n32_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n32_d3_0 := decStates n32_I wBank 10 1 [0x211e58]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n32_P 0 []) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
def n32_d4_0 := decStates n32_I wBank 10 11 [0x1a56010692b0d237,0x32e00806958030,0x80e9700405cb817,0x2540ed801b91e3b0,0x320f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 := levelStep_fast (nl := 1) (nx := n32_x3) (decHints n32_P 2 [0x33]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxHeartbeats 0 in
theorem n32_len4 : 11 = n32_d4.length := by decide +kernel
def n32_d5_0 := decStates n32_I wBank 10 12 [0x7e018f8821f81a37,0x61f8763f0747e0b8,0x987e2e8fc041f83,0x83e0b87e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_0 : LevelN true n32_T 5 n32_d5_0 := levelStep_fast (nl := 11) (nx := n32_x4) (decHints n32_P 37 [0xb865b1722126500,0x176b30203b12b91b,0x5a4ba911a812]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_d5 : List (List Nat) := n32_d5_0
theorem n32_l5 : LevelN true n32_T 5 n32_d5 := n32_l5_0
def n32_x5 := toC16 n32_d5
set_option maxHeartbeats 0 in
theorem n32_len5 : 12 = n32_d5.length := by decide +kernel
def n32_d6_0 := decStates n32_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_0 : LevelN true n32_T 6 n32_d6_0 := levelStep_fast (nl := 12) (nx := n32_x5) (decHints n32_P 39 [0x202820b21627b1b1,0x410101512b192420,0x32e04b443b1e071]) n32_cfg n32_l5 n32_len5 rfl (by decide +kernel)
def n32_d6 : List (List Nat) := n32_d6_0
theorem n32_l6 : LevelN true n32_T 6 n32_d6 := n32_l6_0
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 7 := lowSearch n32_B n32_l6 (by decide +kernel)

def n35_T : Nat := 0x3cfeeee03cfeeee
def n35_R : List Nat := [0,1,2,3,4]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,18,26),(4,0,16)]
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := [(0x5555555555555555,5,[1,2,4,3],false),(0xf0f0f0f0f0f0f0f,5,[0,4,1,3],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0x33003300330033,3,[0,4,2],false),(0x5555000055550000,3,[3,2,1],true),(0xaaaa0000aaaa0000,3,[3,2,1],true),(0xf0f0f0f0f0f0f0f0,4,[1,0,3,4],false),(0xf000f000f000f00,4,[0,1,4],false),(0x5500550055005500,4,[1,2,4],false),(0x505050505050505,4,[4,1,3],false)]
set_option maxHeartbeats 0 in
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n35_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 8) n35_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 16) n35_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 17) n35_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 4) n35_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 8) n35_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 8) n35_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n6_B n6_L (by decide +kernel)
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,16,17,18,19,22,23,24,25],[0,4,8,12,20,21,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t := mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000]
def n35_QM : List Nat := [1,0x10,0x100,0x1000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 10 10 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_P : List (List Nat) := [[3,0,4,1,2,5,11,12,10,6,7,15,16,13,8,9],[14]]
def n35_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n35_d3_0 := decStates n35_I wBank 10 3 [0x484a2e01528a4636,0xc4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n35_P 0 []) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxHeartbeats 0 in
theorem n35_len3 : 3 = n35_d3.length := by decide +kernel
def n35_d4_0 := decStates n35_I wBank 10 7 [0x2370a07c0a90453,0xa959241d9703b6,0x605c5a03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 := levelStep_fast (nl := 3) (nx := n35_x3) (decHints n35_P 5 [0x78766]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxHeartbeats 0 in
theorem n35_len4 : 7 = n35_d4.length := by decide +kernel
def n35_d5_0 := decStates n35_I wBank 10 7 [0x6e0a8dc1d1f9043b,0x41f0083e0b876118,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 := levelStep_fast (nl := 7) (nx := n35_x4) (decHints n35_P 82 [0x522a822253392b25,0x443b0b2e0504931,0x23e0221e08a00700,0xb9000334b1b00442,0x55225052e011a095,0x15e2623b0b4b1b50,1]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_d5 : List (List Nat) := n35_d5_0
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := n35_l5_0
def n35_x5 := toC16 n35_d5
set_option maxHeartbeats 0 in
theorem n35_len5 : 7 = n35_d5.length := by decide +kernel
def n35_d6_0 := decStates n35_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_0 : LevelN true n35_T 6 n35_d6_0 := levelStep_fast (nl := 7) (nx := n35_x5) (decHints n35_P 30 [0x5b331111bae10b11,0x86e360201e474333,0x1e42b4]) n35_cfg n35_l5 n35_len5 rfl (by decide +kernel)
def n35_d6 : List (List Nat) := n35_d6_0
theorem n35_l6 : LevelN true n35_T 6 n35_d6 := n35_l6_0
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 7 := lowSearch n35_B n35_l6 (by decide +kernel)

def n37_T : Nat := 0x7ffffaa07ffffaa
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,24,28),(3,0,8),(4,0,16)]
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,6,[0,3,4,1],false)]
set_option maxHeartbeats 0 in
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n37_B n24_B n24_L (by decide +kernel)
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[],[3]],[1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[0,2,4,6,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t := mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,8,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000]
def n37_QM : List Nat := [1,4,0x10,0x40,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 1 1 511 23 9 512 0x40201008040201008040201008040201008040201008040201 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_P : List (List Nat) := [[0]]
def n37_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n37_d6_0 := decStates n37_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_0 : LevelN true n37_T 6 n37_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n37_P 2 [0x22fe0]) n37_cfg (LevelN_nil true n37_T 5) rfl rfl (by decide +kernel)
def n37_d6 : List (List Nat) := n37_d6_0
theorem n37_l6 : LevelN true n37_T 6 n37_d6 := n37_l6_0
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 7 := lowSearch n37_B n37_l6 (by decide +kernel)

def n38_T : Nat := 0x1bfbffea1bfbffea
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := [(0x3333333333333333,6,[0,3,4,2],false),(0x5555555555555555,6,[2,3,4,1],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0x5050505050505050,5,[1,3,4],false),(0x3030303030303030,5,[0,3,4],false),(0xff00ff00ff00ff00,4,[4,2,1,0],true),(0xcccccccccccccccc,5,[0,2,3,4],false),(0xffff0000ffff0000,5,[3,2,1,0],true),(0xff000000ff000000,3,[2,1,0],true),(0x55005500550055,3,[2,4,1],false),(0xcccc0000cccc0000,3,[0,2,3],false),(0x505050505050505,3,[3,4,1],false),(0x4444444444444444,3,[2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n38_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 4) n38_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 4) n38_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 4) n38_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 8) n38_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 2) n38_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 16) n38_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 24) n38_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 18) n38_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n38_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 2) n38_B n4_B n4_L (by decide +kernel)
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(3,1,2)]),(5,[]),(0,[(3,1,2)]),(6,[]),(4,[(3,1,2)]),(7,[]),(8,[]),(3,[(3,1,2)]),(9,[]),(10,[]),(6,[(0,2,3)]),(11,[]),(7,[(0,0,1)]),(4,[(1,1,2)]),(1,[(1,1,2)]),(3,[(1,1,2)]),(7,[(2,2,3)]),(0,[(3,1,2),(2,0,4)]),(3,[(3,1,2),(2,0,3)]),(4,[(0,1,2)]),(0,[(3,1,2),(1,0,4)]),(4,[(2,1,2)]),(3,[(2,1,2)]),(4,[(2,1,2),(1,0,3)]),(0,[(2,1,2),(1,0,4)]),(4,[(2,1,2),(2,0,3)]),(3,[(2,1,2),(1,0,3)]),(3,[(0,1,2),(1,1,2)]),(0,[(0,1,2)]),(3,[(0,1,2)]),(0,[(0,1,2),(1,1,2)]),(12,[]),(0,[(1,0,2)]),(4,[(1,0,2)]),(4,[(3,0,2)]),(4,[(1,0,1)]),(4,[(3,0,1)]),(4,[(0,0,1)]),(4,[(3,0,2),(2,1,3)]),(0,[(3,0,2),(1,1,4)]),(3,[(0,0,2)]),(0,[(3,0,1),(2,2,4)]),(4,[(2,0,2)]),(1,[(3,2,3)]),(4,[(0,0,2)]),(0,[(2,0,1)]),(4,[(2,0,1)]),(1,[(3,1,3)]),(0,[(2,0,1),(2,2,4)]),(4,[(2,0,1),(2,2,3)]),(1,[(3,1,3),(2,2,4)]),(4,[(2,0,1),(1,2,3)]),(6,[(1,0,1)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,27,28],[0,2,4,18,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t := mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x10000000]
def n38_QM : List Nat := [1,4,0x10,0x40000,0x4000000,0x20000000,0x40000000,0x80000000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 58 58 255 24 8 256 0x10101010101010101010101010101010101010101010101 0xffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_P : List (List Nat) := [[13,14,8,3,1,0,16,2,4,10,5,6,11,15,18,26],[9,27,19,21,20,7,33,24,12,41,17,40,39,36,59,58],[60,34,71,61,67,70,62,64,76,49,72,75,68,29,69,73],[65,74,63,66,45,98,88,90,103,116,120,37,87,28,55,79],[112,154,155,117,52,143,140,77,78,119,104,89,107,100,101,102],[106,111,114,121,32,94,93,149,142,50,153,152,95,115,124,118],[123,137,141,91,126,129,125,128,131,132,108,113,139,84,86,138],[80,105,146,144,145,83,156,99,43,25,22,53,54,56,150,47],[97,148,151,51,157,147,136,109,110,133,42,135,134,127,130,122],[46,82,81,96,158,85,92,172,173,35,23,30,57,48,38,44],[31,160,174,168,161,162,163,167,165,164,166,159,169,170,171]]
def n38_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n38_d3_0 := decStates n38_I wBank 10 3 [0x542f308aa3995268,0x41cce1381c02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n38_P 0 []) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxHeartbeats 0 in
theorem n38_len3 : 3 = n38_d3.length := by decide +kernel
def n38_d4_0 := decStates n38_I wBank 10 19 [0x3c0d34a4a3286874,0x1a4041cce23c0aa1,0x20e6549e0550bca9,0x1a82433090c11640,0x3b063b08d2623846,0x14c6a120b411a4e4,0x3ce129b08371d0e3,0x4e2c28ece00bca61,0x40bce20205e70,0x154730bcf07]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 := levelStep_fast (nl := 3) (nx := n38_x3) (decHints n38_P 10 [0x3c5cd3f4c5c34c3c,0x4c3]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxHeartbeats 0 in
theorem n38_len4 : 19 = n38_d4.length := by decide +kernel
def n38_d5_0 := decStates n38_I wBank 10 101 [0x284b27808068226d,0x8c31746b390ae3,0x64041a4da2a8d25d,0x2525d4a0041a4da5,0x140d2b8ca1a15804,0x1a7324035034f87,0x34b6c381a5712024,0x1a571ac0d2b8900,0x540d2785e0696c6c,0x1a6d0102f034f22,0x205e122545701055,0x174c516ce6624b6c,0x445b0112b2ea563f,0x4b60205e711e42f3,0x1c040bca93c85e54,0x900e96c230901d3,0x301d278ac1183a67,0x1541a9646562cb89,0x74900d4b83286a5c,0x65e6387ec68f58c1,0x242d8e87395c6563,0x61219ce6090b65d0,0x261f8d4121780908,0x63b1c60f16d901fa,0x576441e2d8ac3583,0x6259740f16d92078,0x4f1d023078ce5503,0x62eb260f15d2d078,0xf17890078bcca03,0x3078cc3503c5e3a0,0x4a96c233a49e2b04,0x416d961fa4e3f121,0x120b6418905b3a84,0x10905b1b4482db2e,0x24482db302416c4,0x647e718ec0a120b6,0x46a27b363f6687ec,0x5c1796c230bcb611,0x22f24423238ea3f4,0x550bcb20525e472e,0x179e4230102f3c8,0x1c1e8083a9752e01,0x2ce8085d2a8042cb,0x4d2e4042e9720213,0x52e0443295928010,0x4f0f925194b8020c,0x20e6179e1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 := levelStep_fast (nl := 19) (nx := n38_x4) (decHints n38_P 260 [0x2b2b1112bac12b,0xb6b1b0020f4c1b1b,0x3b003c23c219b04f,0x31c7cfc235ceb228,0x31dcc9c8cbc6d0d2,0x8b020f02d8b1150b,0x6b02d8b20126661,0x3d1e02212200228b,0xd267cc1d264d68ac,0x54160666128403d5,0x31b2b0066014452,0x62668d67deb3369c,0x3f2b0bcc2b76e3f7,0xf2b115d0be5f2b4f,0x1f91f12b30f30f04,0x88ecdc0b1b91f0b9,0xc2b3c1228c1339d1,0x1006f1551f5ff3f0,0x2b04f12e61602e10,0xe2b30f30f14f14f,0x5e124f24f18b121,0x15fb06b06b20f1e,0x20f10116b01e1335,0xc62e366114c01e10,0x16fdc33bc65]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_d5 : List (List Nat) := n38_d5_0
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := n38_l5_0
def n38_x5 := toC16 n38_d5
set_option maxHeartbeats 0 in
theorem n38_len5 : 101 = n38_d5.length := by decide +kernel
def n38_d6_0 := decStates n38_I wBank 10 117 [0x3c3412cae020225d,0x4ba0e8964f0344b2,0x16570784b2786a25,0xe42f80825974221,0x692e8d23f3907e0f,0x6110685b67c7e020,0x3f028342b8ba1a16,0x5034be0981a5f2ac,0x1201a5f0d40d2e83,0x70780d2f8480695c,0x2f8ec0697c90034b,0x697c22034be0201a,0x349e2e81a5f2100,0x68ac0695c0d1f846,0x2543f6807e0201a5,0x245f3947e2e9ca5f,0x41e684be490fc222,0x3e1203a5f078132f,0x25f08c1d2783c0e9,0x352e8ac0e97c2307,0x47397c0a0d4ba118,0x5f120242d9ce3f07,0x42b9061217cea090,0x1217c6d090be1184,0x2090be048485f108,0x2fa603f158242f01,0x713c3e078be3583c,0x78be1183c5f08c1,0x303c5e1b41e2f8e8,0x903b4c47e748fc5,0x7e750fc651f8d63f,0x41f8d43f3a07e480,0x2147e178eda21f8d,0xc7e118085f1547e,0x141117c08088bed,0x743b2107e0504457,0x532174be118ba5f2,0x3f39876550ecaa1f,0x703023278463f690,0x2b8141193c0908c9,0x7a663f6947e2b046,0x47e978fda71fb4c3,0x341fa583f1d07e48,0x16a07a990fd2d1fa,0x2e80842974040bcb,0x217423010ba020aa,0xca3e0280]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_0 : LevelN true n38_T 6 n38_d6_0 := levelStep_fast (nl := 101) (nx := n38_x5) (decHints n38_P 2450 [0x134f16336214554,0x226f144f44f28b22,0x6b1bcb1b4c122212,0xb7774b4b1b6b6b8d,0x4b6b1b1b003b0b1,0xb04b1b4b4b6b6b0,0x151e1001e17e040f,0x10b1113c2b111551,0xf4b050e4b114b4b1,0x4400a1f004550054,0x18b000b1f6033306,0x8b0004b0004b8b1,0x50f600600440047b,0x60f006b4e01e100,0x3e03b0077007772e,0xf014fb0004b01e4b,0x64f1122211441170,0x101101c1f6133316,0x10116b03e10104b,0x65225a0b5c0b080f,0x55400aa007b0b677,0xb22677650444254,0xe1f2d1f1b0b1910b,0x112e1f222090f90f,0xcc8c226336204554,0xe1f74f02f7d1f1f1,0x2290f90f84f84f2,0x6694f664112bc222,0x63b6665562226544,0x57788331b0b1e6cb,0x83300b1b6773e377,0x65e3661677669668,0xe0b3b0b1b1b77066,0xb9b73b770ba0f1b0,0x70b3b1b9b9b3b9b3,0x6522546640b4b3b7,0xb606e6cb77607766,0xb2b5225523b1b1bc,0x12fa1d45abab54d0,0xab008b8b633644aa,0xb7c5b7b8b08b0aaa,0xba0b0066447bac00,0x480f044aaa113dd,0x10b1d040ba1bfc0b,0xf220b52252b52aba,0x73b3b90d5b6dabb0,0x9c0b676776fb5b6,0x4aa44e0950a2b2b0,0x1ea001167765225,0x44a14664a0b4101,0xaa410101ba0baaa0,0x116336a4f228c4,0xcc0fdbdcaaa5baba,0x77652254aa410104,0x1092ea00444aa116,0x776522540bb4f410,0xbab200b555aba226,0x3b1910b2ab22d0f0,0x7706522540041e67,0x4b4b3e0711766960,0x661b73b19c00606,0xb7677652254dbdb4,0xb5b5bdb66775ba1f,0xb0fb0661b0e5b0ed,0xdd4f22fc4f3e0f5f,0x2442fad232f21c29,0xd01f8524f0f0252f,0x2b62f524e0f5452b,0x72f0b2b52b5bb50e,0xb52bbbbdcdbb0e2b,0x1b525211bb2bbb52,0xfcd52020b212b520,0x4bbbb05bb50bb182,0x8b0a00036362e040,0x7b48b43b58b51100,0xba8b08b036363b3b,0x21fa11f31ba008,0xe4f607770652250,0x92f0307331e0a00,0x2e3b2f0a2f033eb,0x400b2fdb11b3d033,0x4041e092feb5200a,0xdd00040400011041,0xff4fc2f825a066bd,0xf8a40a10a2f9b331,0xf0dd341f05f220d2,0x51e403a0ae2f3bd0,0x55eb220b044331b0,0x151f455467765222,0x20110b0beb1e22c1,0x41ced495c07b2eb,0x42b2b09521c0f2f,0xd0004042e003f404,0x1b01b4a40006600f,0x411b00b21f0991b4,0xf15f2251f250403f,0x100f2f1b0971f361,0xfd1b0441e344909,0x5222551c2210101b,0xe2455400b0b06776,0x1981f29111b1b1c1,0x144a7b4677652251,0x9b9b117b0b7b7b41,0xe3eb625f61e39090,0xc2f0be345f635f61,0x2f001febd2feb0eb,0x2220540190047c0e,0x4e04114006776550,0xf10011fc06b0d3f,0xe06b06b0a1f2d017,0x6776550222059112,0x4a4906b041140440,0x67765225aaa1baaa,0xba0055f55f004a14,0xa0badb12fe3faaa0,0x4a146776522580fa,0xe0c3e200044a,0x56776550c222542f,0xf3e20c2ad110544,0xe0f2cf0f2c36f2c0,0xb067765500f2225,0x200f2200f544500b,0x5000204043c62f8b,0x25115226776501e2,0xd414ab24d04b0202,0x677622ab2252510a,0x385e31015b225a15,0x1623f613f626e8ee,0x454026d1143f33f6,0x7620224054245005,0x4ec21165f1102267,0x2ec41542459d1545,0x10b1067762122ec2,0xf2b2b2525bb0d122,0x4662b2b21b20cb43,0x666cb625254e646,0x73b05b660fb605b6,0xb0e9b3b3b9b00b5b,0x7fb5bfbfb3b0b3b3,0x625252e646466007,0x5b5b776765b7665b,0xe6888288fbfb5b66,0xae861f61631f60b2,0xb111b75f6161e82,0x66760666701b7676,0x64b1625254e64646,0x16064b676170771e,0xe6b1f4b6c1f164b6,0x4b1650f969160602,0x616064b62e14b106,0xb2e688828891104b,0x1b62ae8961641f61,0x4646691191e853f6,0x63b7663b62525666,0x404006163b76177,0x1176762b2b25252e,0x2b900044000110a0,0xbb2b0110a011662b,0x11e2b5581f2bdd1b,0x2b0b4e00b2b2b1b1,0x9040f901100b2b,0x66cd1bfd1b3e0404,0x2e0404000110a000,0x7701e67676112525,0x625250004040011a,0x4040211a44011767,0x227676222525000,0xdb4dbdb5bdb11a55,0x9767666252511db4,0x6ccb6ca77011665b,0xcb25250e6c46c46c,0x1b17cb70667676cb,0xb2660b1ba0f1b0b7,0x252263f40b40b2c3,0x1b0b2276763b3b25,0x510b1553b0b0b72f,0x250b46f7b4141e7b,0x1b00ba76769b9b25,0x404004101447b0b0,0x767682f1b2525000,0x5251b4e0a0004140,0xbb2a440414076762,0x22252571f151f414,0xb9b220b151507676,0x6766625259b49b43,0x5f2e271170b1b667,0xe29112e056f04b08,0x91104b11901b4b09,0x73f68e382e395f33,0x83f2e210f616a5f6,0x205454dc1193f1e2,0x11022633621e0f4f,0xec545411201e2a3f,0x106336219d1ecec2,0xbc22283f9d22218c,0x40cbbb0c0f12122,0x2b25d206c93f2e04,0x8b0110a01136362b,0x2124e17b4143b3b1,0x111a111036369b9b,0xf06b0b5f2d1b3f10,0x1016b12d9112e0c3,0x8d1b6b60f02e12d,0x9911906b119]) n38_cfg n38_l5 n38_len5 rfl (by decide +kernel)
def n38_d6 : List (List Nat) := n38_d6_0
theorem n38_l6 : LevelN true n38_T 6 n38_d6 := n38_l6_0
def n38_x6 := toC16 n38_d6
set_option maxHeartbeats 0 in
theorem n38_len6 : 117 = n38_d6.length := by decide +kernel
def n38_d7_0 := decStates n38_I wBank 10 19 [0x7e1a0fc4b1f80c3f,0x51e83a3f04c7e068,0x107e0f0fc241f86,0x7c231f8ba3f0887e,0x23f0307e368fc561,0x41e8143f02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7_0 : LevelN true n38_T 7 n38_d7_0 := levelStep_fast (nl := 117) (nx := n38_x6) (decHints n38_P 1060 [0x679752e85842e343,0xe377794f99666f99,0x2e75e81e77e31e73,0xfa2f904191192e79,0x86f2915144909176,0x9717794b91559121,0x99102f90c1f64f9,0xe06b04b0bc4b15d1,0xb1014b14b7d91912,0x1b4bcc08c1191114,0x95c991904b11903c,0x77c752e85842e343,0x396f1b9691bac61e,0x5e81e77e31e7373e,0xd0b1b1e7fc3e77c7,0xbd2f75f4a0b3c1b4,0xb20b265f5ab4a9c0,0xfa5f75b75bac0b5a,0x3fa02f10f1b99983,0xadba5bac0fabacda,0xfa9a40fd0fa01f0b,0xab0bab5bab5bab53,0xb5b23fdcab9ab0d,0x910f1b5b95b33f5b,0x54222e2f24295c99,0x2225558878788852,0x1e855525505f2229,0xe84e524e5ad112e0,0x4222e4f2420d1105,0x6f22288787888525,0xe855522e515f222a,0x1f112cc3f2cdd2c1,0x855523e525582e52,0x55dc8c1131f41f5e,0x63ff0f5e39e49e54,0x2d4f504ed4c0fbc,0x3f2f373771e35eb2,0x90903f11f044425f,0xe34e4edae435fc4f,0xfeb71feb0eb50f01,0xd0f022f61f07e3c3,0x54f2e0f51c49440f,0xf51f3373733351c2,0xf42f9c8db6f45f11,0x344493e432fce4c2,0xf991cad1c52f1c1e,0x3f7d99fd81f7e321,0x558e43444e541e55,0x5552555355535554,0x3b4f323255525552,0x1d22262f23377337,0xf5e322922243f222,0x3433344e3a3f1113,0x7885888588e32e73,0xf61e77c75e81e78,0x1e785f12f96972fb,0xfcc0a0fd1f03e77c,0x32e733433344e323,0x81e787885888588e,0x6c6fa4fb0f67975e,0x2e7fc4e7a1fb1fac,0xf13f033f9973f779,0x406c0cb0f0fbb0c5,0xb3f0011f040d6f0,0xbfd81f0f1f9061f0,0x5bb21b50cbbbcbb,0xfbb60f9bb0bb1b02,0x6d1b7cbb0f031f41,0xcb9cb73f01bcb070,0x970f9bd10f1b990,0x4ed44edde410f1b9,0xc00c0b0c1e332f2e,0xc1b0c2050c20b50,0x4441e3733376e3dd,0xe6f001f0b00bb3f0,0x85552559c0b9090b,0x2224250f0b0b2c1e,0x27e552f112c80f24,0x7893f23e822e5255,0x111b5551e8787888,0x2fe4229222f6f20b,0xe11b100f1e394490,0x73337ae321512153,0x919195f99911f1f9,0x1e855525544482f9,0x242911971f1b1b2c,0xe82552be5b2f2422,0xf97878887834f27,0x5b5f2e207f299116,0x7b63f3b1d5f13b55,0xb22f7b0b7b9b3b3b,0xb92f9419147b9117,0x2153e13b13b13b13,0x4d0b3ba0fd1f2151,0xb917174f93b1193b,0x919bd1e91970f973,0xe317f38e43445559,0x324c237f23d227f1,0xcd5dd5fc5f5e]) n38_cfg n38_l6 n38_len6 rfl (by decide +kernel)
def n38_d7 : List (List Nat) := n38_d7_0
theorem n38_l7 : LevelN true n38_T 7 n38_d7 := n38_l7_0
def n38_x7 := toC16 n38_d7
set_option maxHeartbeats 0 in
theorem n38_len7 : 19 = n38_d7.length := by decide +kernel
def n38_d8_0 := decStates n38_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l8_0 : LevelN true n38_T 8 n38_d8_0 := levelStep_fast (nl := 19) (nx := n38_x7) (decHints n38_P 42 [0x7c43474cc54dc9c5,0xfc585758d44d45d4,0xd75c71d7d56d5bc5,0x8c3c0dac74c73]) n38_cfg n38_l7 n38_len7 rfl (by decide +kernel)
def n38_d8 : List (List Nat) := n38_d8_0
theorem n38_l8 : LevelN true n38_T 8 n38_d8 := n38_l8_0
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 9 := lowSearch n38_B n38_l8 (by decide +kernel)

def n41_T : Nat := 0x55555e4e77ff7e4e
def n41_R : List Nat := [0,1,2,3,4,5]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,4,12),(4,0,16),(5,13,45)]
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := [(0xffffffff,9,[4,2,3,1,0],false),(0xffff,6,[3,1,0,2],false),(0x3333333300000000,6,[3,4,2,0],false),(0xf0f0f0f0f0f0f0f0,7,[4,3,1,5,0],false),(0xf0f0f0f,6,[4,1,0,3],false),(0xff00,5,[0,1,2],false),(0xffffffff00000000,7,[1,3,4,2,0],false),(0x333300000000,4,[3,0,2],false),(0xf000f0000000000,4,[1,0,4],false),(0xf000f000f000f00,6,[1,5,0,4],false),(0x300030003000300,4,[0,4,5],false),(0xffff00000000,5,[1,3,0,2],false),(0xf000f00000000,4,[1,0,4],false),(0xf0f0,3,[3,1,0],false),(0xff0000000000,4,[1,0,2],false),(0x330000000000,3,[0,2],false),(0xff00ff00ff00ff,7,[1,4,2,5,0],false),(0x3000300000000,3,[0,4],false),(0xff000000ff00,6,[1,5,0,2],false),(0xf000f000f000f0,4,[4,1,5,0],false),(0xaaaaaaaa,5,[1,3,2,4],true),(0x2222222222222222,4,[5,2,4,3],true),(0xcccccccc,4,[0,3,2,4],true),(0xa0a0a0a0a0a0a0a0,4,[4,3,1,5],false),(0x22002200220022,3,[5,2,4],true),(0x8888888888888888,4,[2,4,3,5],true),(0xf0f0f0f0,5,[4,3,1,0],false),(0xff,3,[1,0,2],false),(0xa0a0a0a0,3,[4,3,1],false),(0x88008800880088,3,[5,2,4],true),(0x3333,3,[3,0,2],false),(0xf0f0f0f0f0f0f0f,7,[1,3,5,0,4],false),(0xf000f00,5,[0,1,4],false),(0xff00000000,3,[1,0,2],false),(0xff00ff00,6,[2,4,0,1],false),(0x300030000000000,3,[0,4],false),(0x88888888,3,[3,2,4],true)]
set_option maxHeartbeats 0 in
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n41_B n38_B n38_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 4) n41_B n32_B n32_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 40) n41_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 40) n41_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 40) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n35_B n35_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 4) n41_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 1) n41_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 1) n41_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 2) n41_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 5) n41_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 1) n41_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 3) n41_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 4) n41_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 5) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 3) n41_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n37_B n37_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 32) n41_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 40) n41_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 3) n41_B n8_B n8_L (by decide +kernel)
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(3,[(2,0,1)]),(11,[]),(12,[]),(3,[(2,0,1),(3,3,4)]),(13,[]),(14,[]),(3,[(1,0,1)]),(15,[]),(16,[(1,1,2)]),(17,[]),(3,[(2,0,1),(1,1,2)]),(5,[(1,1,2)]),(18,[(0,2,3)]),(5,[(0,0,2)]),(16,[(1,1,2),(0,4,5)]),(16,[(1,1,2),(0,4,5),(1,0,4)]),(16,[(1,0,4),(1,1,2)]),(5,[(3,1,2)]),(5,[(3,1,2),(2,0,3)]),(5,[(3,1,2),(1,0,3)]),(19,[]),(5,[(1,0,1)]),(5,[(3,0,2)]),(18,[(3,2,3),(1,0,4)]),(1,[(3,1,2)]),(20,[]),(3,[(3,3,4)]),(21,[]),(22,[]),(3,[(3,2,4)]),(23,[]),(24,[]),(25,[]),(16,[]),(5,[(2,0,2)]),(26,[]),(18,[(1,2,3)]),(16,[(1,0,4)]),(3,[(3,3,4),(1,0,1)]),(27,[]),(26,[(1,0,1)]),(3,[(1,0,1),(3,3,5)]),(4,[(0,0,2)]),(18,[(2,2,3),(1,0,4)]),(3,[(3,1,4),(1,0,1)]),(5,[(2,0,1)]),(28,[]),(0,[(3,3,4)]),(29,[]),(16,[(3,2,4)]),(0,[(1,0,1)]),(0,[(1,0,1),(3,3,4)]),(0,[(1,3,4),(1,0,1)]),(0,[(3,0,1)]),(20,[(2,2,3)]),(30,[]),(3,[(1,0,2)]),(3,[(3,0,4)]),(0,[(3,0,1),(2,3,4)]),(31,[(2,3,4)]),(31,[(2,3,4),(1,0,5)]),(32,[(1,0,2)]),(0,[(1,3,4),(3,0,1)]),(0,[(2,3,4),(1,0,5),(3,0,1)]),(0,[(2,3,4),(2,2,5),(3,0,1)]),(0,[(3,0,1),(2,3,4),(1,5,6)]),(0,[(3,3,4),(3,0,1)]),(4,[(3,1,2)]),(0,[(3,0,1),(0,3,4)]),(32,[]),(4,[(1,1,2)]),(16,[(1,0,1)]),(16,[(3,1,4)]),(3,[(3,0,2)]),(0,[(1,0,1),(0,2,5)]),(5,[(1,0,2)]),(3,[(3,1,2),(1,0,1)]),(3,[(3,1,4),(2,2,5),(1,0,1)]),(33,[]),(3,[(3,0,2),(1,3,5)]),(3,[(3,0,2),(1,1,5)]),(3,[(3,1,2)]),(3,[(1,1,2)]),(3,[(0,2,4)]),(3,[(3,1,4)]),(3,[(3,1,4),(2,2,5)]),(3,[(3,1,4),(1,2,5)]),(0,[(3,3,4),(1,0,1),(0,2,6)]),(0,[(0,3,4),(1,0,1),(0,2,6)]),(18,[(0,2,3),(1,2,3)]),(5,[(2,0,2),(1,1,3)]),(0,[(1,0,1),(3,3,5)]),(26,[(0,2,3)]),(0,[(1,0,1),(0,3,5)]),(0,[(1,0,1),(2,3,4)]),(0,[(1,0,1),(3,4,5)]),(0,[(3,3,4),(1,0,1),(3,4,6)]),(9,[(3,2,3)]),(0,[(1,0,1),(0,4,5)]),(0,[(3,3,4),(1,0,1),(0,4,6)]),(0,[(1,0,1),(2,3,4),(2,5,6)]),(0,[(2,3,4),(1,0,5),(1,0,1)]),(0,[(2,3,4),(2,2,5),(1,0,1)]),(0,[(0,3,4),(1,0,1)]),(0,[(3,0,4),(3,1,5)]),(9,[(2,2,3)]),(34,[(0,2,3)]),(4,[(3,0,2)]),(35,[]),(4,[(1,0,1)]),(4,[(3,0,2),(2,1,4)]),(9,[(2,2,3),(1,0,4)]),(4,[(3,0,2),(1,1,4)]),(9,[(0,2,3)]),(16,[(3,2,4),(1,1,5)]),(16,[(1,0,4),(3,1,5)]),(0,[(1,0,3)]),(0,[(1,0,3),(3,0,4)]),(0,[(1,0,4),(3,3,5)]),(0,[(1,0,3),(2,4,5)]),(0,[(1,0,3),(3,3,4)]),(0,[(3,0,4),(1,3,5)]),(0,[(3,0,3)]),(0,[(1,3,4),(3,0,5)]),(0,[(3,0,4),(3,3,5)]),(0,[(3,0,4),(0,3,5)]),(0,[(3,3,4),(1,0,5)]),(0,[(3,0,3),(3,1,4)]),(0,[(3,0,3),(2,2,5),(3,1,4)]),(0,[(3,0,3),(3,1,4),(1,5,6)]),(0,[(3,0,3),(3,3,4)]),(0,[(3,0,3),(2,2,5)]),(0,[(3,0,3),(2,4,5)]),(0,[(1,0,3),(0,4,5)]),(0,[(1,0,3),(0,4,5),(3,1,4)]),(0,[(3,0,4),(0,3,4),(1,0,3)]),(0,[(3,0,4),(1,0,3),(2,3,5)]),(0,[(3,1,4),(1,0,3)]),(0,[(3,1,4),(0,3,4),(1,0,3)]),(36,[]),(0,[(0,3,4),(1,0,3)]),(0,[(2,2,3)]),(0,[(2,2,3),(2,3,4)]),(0,[(2,3,4),(1,0,5),(2,2,3)]),(0,[(2,2,3),(1,3,4)]),(0,[(2,2,3),(2,4,5),(1,3,4)]),(0,[(2,2,3),(2,4,5)]),(0,[(0,2,3)]),(0,[(0,2,3),(0,4,5)]),(16,[(0,3,4)]),(20,[(0,0,1)]),(0,[(0,2,3),(1,3,4)]),(32,[(1,0,1)]),(0,[(0,2,3),(2,4,5)]),(31,[(0,3,4),(1,3,4)]),(31,[(3,3,4),(1,0,5)]),(0,[(3,1,3)]),(0,[(3,0,4),(3,1,3)]),(0,[(3,1,3),(1,0,5),(3,0,4)]),(0,[(3,0,4),(3,1,3),(2,5,6)]),(0,[(3,0,4),(3,1,3),(1,5,6)]),(0,[(3,1,3),(1,0,5)]),(0,[(3,1,3),(2,4,5)]),(0,[(1,1,3)]),(0,[(1,1,3),(3,0,5)]),(0,[(1,1,3),(0,2,5)]),(0,[(1,1,3),(0,2,5),(3,0,4)]),(0,[(3,0,4),(1,1,3)]),(0,[(1,1,3),(0,4,5),(3,0,4)]),(0,[(1,1,3),(0,4,5)]),(0,[(1,0,4)]),(0,[(3,0,4)]),(0,[(2,2,4)]),(0,[(1,1,4)]),(0,[(2,3,4)]),(0,[(3,0,4),(3,1,4)]),(0,[(3,1,4),(1,0,5),(3,0,4)]),(0,[(3,0,4),(2,3,4)]),(0,[(2,3,4),(2,2,5),(3,0,4)]),(0,[(3,0,4),(3,3,4)]),(0,[(3,0,4),(0,3,4)]),(0,[(3,0,4),(0,3,4),(1,3,5)]),(0,[(3,0,4),(1,1,5)]),(0,[(3,0,4),(2,3,5)]),(0,[(1,0,4),(0,3,5)]),(0,[(0,3,4),(1,0,4)]),(0,[(2,2,4),(1,3,5)]),(0,[(0,2,4)]),(0,[(0,2,4),(1,3,5)]),(0,[(3,1,4)]),(0,[(3,1,4),(2,3,4)]),(0,[(3,1,4),(1,0,5),(2,3,4)]),(0,[(3,1,4),(3,3,4)]),(0,[(3,1,4),(0,3,4)]),(0,[(3,1,4),(1,0,5),(0,3,4)]),(0,[(3,1,4),(1,3,5),(0,3,4)]),(0,[(3,1,4),(1,0,5)]),(0,[(3,1,4),(1,3,5)]),(0,[(1,1,4),(3,0,5)]),(0,[(1,1,4),(3,0,5),(0,3,4)]),(0,[(1,1,4),(0,2,5)]),(0,[(1,1,4),(3,3,5)]),(0,[(0,3,4),(1,1,4)]),(0,[(1,3,4)]),(0,[(2,3,4),(1,0,5)]),(0,[(2,3,4),(2,2,5)]),(0,[(2,3,4),(1,1,5)]),(0,[(1,3,4),(0,2,5)]),(0,[(0,3,4)]),(0,[(0,3,4),(1,0,5)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[1,2,3,6,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,28,29,30,33,34,35,38,41,42,43,44,46,48,50,52,54,56,58,60,62],[0,4,5,7,8,15,27,31,32,36,37,39,40,45,47,49,51,53,55,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t := mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,0x40,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x200000000,0x400000000,0x800000000,0x4000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x400000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def n41_QM : List Nat := [1,0x10,0x20,0x80,0x100,0x8000,0x8000000,0x80000000,0x100000000,0x1000000000,0x2000000000,0x8000000000,0x10000000000,0x200000000000,0x800000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 221 221 8388607 41 23 8388608 0x100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_P : List (List Nat) := [[7,5,1,2,13,18,41,37,20,12,15,6,36,16,43,39],[46,0,4,8,38,50,57,65,3,42,68,59,40,35,23,70],[31,19,9,33,25,45,10,49,44,17,32,83,72,53,27,84],[94,67,14,47,103,48,26,51,24,64,118,56,58,11,61,130],[54,90,223,258,243,240,71,66,126,227,235,237,260,267,80,221],[225,226,232,233,231,238,246,247,28,116,95,257,253,234,236,252],[245,241,248,271,409,376,285,300,433,132,224,228,261,230,242,244],[251,269,345,29,388,97,362,363,417,60,182,255,256,229,259,254],[266,239,249,250,270,434,438,431,274,287,291,421,334,418,89,82],[222,262,268,264,265,272,372,286,281,296,55,303,307,315,318,323],[322,432,435,343,425,344,399,367,125,696,184,263,375,385,412,371],[368,275,277,282,283,288,293,373,310,316,317,320,324,401,337,346],[355,379,389,383,393,413,427,527,93,479,484,562,606,695,135,73],[321,52,410,444,429,415,439,390,273,384,382,280,284,289,290,381],[294,299,391,403,295,292,297,301,308,374,312,313,416,319,358,326],[420,394,335,398,340,341,342,352,353,369,392,400,405,414,419,454],[555,1033,480,486,505,506,528,538,78,543,588]]
def n41_d3_0 := decStates xRoots6 wBank 10 6 [0x124cc100893070c2,0x6000085d982000a,0x84d4c1001a92,0xd500004182]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n41_P 0 []) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxHeartbeats 0 in
theorem n41_len3 : 6 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g4 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 6) (nx := n41_x3) hs n41_cfg n41_l3 n41_len3 rfl
def n41_d4_0 := decStates xRoots6 wBank 10 48 [0x440080081c0c102,0x3802a04038700106,0xe00201510020020,0x4040040e0548100e,0x2902030070082a40,0x1054650bc038041,0x102028003acc3178,0x183861810038049b,0x800877071020009,0x2400404201038810,0x207102020510081c,0x7001038900104a00,0x200200c5f480080,0x44a9c4001262f986,0x300200c0d4800800,0x19e0040045e1c42,0x400866480bd008,0x20203724005,0x6e38400010021b92,0xe0112661800300,0x30640a0000404140,0x5d906050007618,0x8be388042ec950,0x3870010ee88010,0x8d201c380840244,0x38c201204038c20,0xe102061008ca020,0x417e011c4040a201,0x23c008218023880,0xe218049000e218,0x23c00810c023a008,0x2004a000e9b80,0x2051085010640a0,0x2050000206480800,0x82505140]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 := n41_g4 (decHints n41_P 19 [0xb41f0ebd0e41f55f,0xfbd70f570ff2faba,0x561f70f055f51]) (by decide +kernel)
def n41_d4_1 := decStates xRoots6 wBank 10 3 [0x5344190280018101,0x4b0088080003a6,0xa0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_1 : LevelN true n41_T 4 n41_d4_1 := n41_g4 (decHints n41_P 1 [0x51f]) (by decide +kernel)
def n41_d4 : List (List Nat) := (n41_d4_0 ++ n41_d4_1)
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := (LevelN_append n41_l4_0 n41_l4_1)
def n41_x4 := toC16 n41_d4
set_option maxHeartbeats 0 in
theorem n41_len4 : 51 = n41_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 51) (nx := n41_x4) hs n41_cfg n41_l4 n41_len4 rfl
def n41_d5_0 := decStates xRoots6 wBank 10 48 [0x44807008010c112,0x1a18206038040e06,0x8030c11201c020,0x60400e010608180e,0x405448080083032,0x103802a24038040,0x4000201c0150301c,0x2a06050000e00a81,0x30151201c020340,0x4380a8180e010,0x3020070080540c0a,0x5a02936040040299,0x14cb09412014cb3,0x2440100299604024,0x14d9000070e00544,0x1282444996000700,0xd3000080702a40c,0x3804152060380415,0x3020020a8cb0200,0x54818000600e152,0x482a32c5e00007,0x5465910040546581,0x334430a89d178000,0x43566581021854,0x2ccb020ee0ace922,0x4086159d2560101,0x4f2000eb26ceb17c,0x380418a440380418,0xf020020c4ea0200,0x20644062559de189,0x44e1030000801d36,0xe0102c790140007,0x925c06005210]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_0 : LevelN true n41_T 5 n41_d5_0 := n41_g5 (decHints n41_P 64 [0xcd41f2bcda41f55f,0x14070f1570ff2f2b,0x151f115acf2f170f,0x51f1114f161f404f,0x61f103f1102f1e0f,0x103fcd1e0f650df4,0x4f50f507f12b550f,0xf2b07f34f65f13f2,0xa123]) (by decide +kernel)
def n41_d5_1 := decStates xRoots6 wBank 10 48 [0x1488090080e00528,0x400a440480e0100,0xf002004da020070,0x4009b807864009b8,0x28090c801330040c,0x183e98004071307,0x2109c4037007008,0x58322013ad60805e,0x720080e044f86b47,0x640893a03804089,0x63a8090080301928,0x340100c750041400,0x3c0ab01032018d90,0x47900e01180791e2,0x8770711201c023c,0x3842010388900e0,0x1c4c0080081c38c,0x60040e1e4038a201,0x1c388080081c3c84,0x700103898010010,0x1000080841c40c07,0x3890800040a20e24,0x2501c40c0a000510,0x40700e24200010,0x400a000380712100,0x2fa4203804018be9,0x217ce30000800c,0x1800040422fa0604,0x153c8000209417d0,0x412a7180e011,0x20d0d502800254e3,0xe0100606a440206,0x13003035210]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_1 : LevelN true n41_T 5 n41_d5_1 := n41_g5 (decHints n41_P 63 [0xb0abab2b00e9b34f,0x12fbd09b33f002ba,0x81f80f181f44f71f,0x1f22f32f22fbd70f,0x54f32f51ff0f41f7,0x22f850df581f91f1,0x32f50f54f0f175f,0x1f42f01f3d01fbd,0xf564f164fbd5a1f,0xa0fa]) (by decide +kernel)
def n41_d5_2 := decStates xRoots6 wBank 10 48 [0x40401303560,0x42000080102606ac,0x35280006004c0d4,0x101a658080101c,0x352213002034e30f,0x2b81a7180e020040,0xe301c022f0f201c,0x40c2d7196000105e,0xb32c081840b32c0,0x43b80689010778,0x201c210080344807,0x66d0100380401a4,0x200200cea0f0020,0x401a6037804019f0,0x1c0200d301300700,0x78898010067c0120,0x3cce3000bd00c,0x10140002019a4405,0x334840a000020cd2,0x83c24205000020,0x203c0205cf802800,0xe01182790047a17,0x8283c802304ba0,0x47c000d781c7180e,0x10020392803c0203,0x7c014010cc718140,0x41992101002198,0x1800080dc7181400,0x41b8e1000021b8e,0x126619ea6113c000,0x1028000410300007,0x14000080a820b003,0x17c1900004041180,0x1d8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_2 : LevelN true n41_T 5 n41_d5_2 := n41_g5 (decHints n41_P 78 [0xa0fbdb1fbd52f43f,0x2b462f1562f85fbd,0x3fa0fa0f01f11f44,0xf9cbd0009c9c903,0x3f103d90f03d90f9,0x3d1152f010b1f9c4,0xfc0fc43f52f00055,0xc1f91fab1e130fc0,0xf72fab911a1fabcd,0x72f72f43]) (by decide +kernel)
def n41_d5_3 := decStates xRoots6 wBank 10 48 [0x22cbb15c003b09b,0x4439c6d88fc0036,0x6103001b22e80a0,0x1e03081814000ce,0xc07008be3c80a00,0x7a8b04f0000417c7,0xc32ac07008443c8,0x1810038043ba0644,0x23c80801c210090,0xe288047880ed98,0x70090311407008d3,0x165e804598104a00,0x200238c0a0f0023,0x20c81400004819ec,0x5402580070e0023c,0x780479014000080,0x12201c38008f201c,0x2004750100380801,0x23c8f7008ba0200,0x10c038047917e038,0x7008f23e007008f2,0x100600e012440d00,0x2e85e02007009220,0x2f010011d443004,0x1002370070e0023c,0xc800020048c0320,0x49d0000714421444,0xe1c0428895a10,0x6134c000b06732c0,0x10038c281800038,0x206132c00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_3 : LevelN true n41_T 5 n41_d5_3 := n41_g5 (decHints n41_P 81 [0xf2b8b1e2b553f74f,0x2bab112bab2b2b84,0xf42f42fab2bab2b5,0x1f171f1c1fcc460d,0x23ff0f2b180f81fc,0xf9c95f9ab063f33f,0xbd95f52f90ff2f44,0x62f11f34fbd64fbd,0xf12f03fe0f62f61f,0x4f94fbd95f0ebd55,0xb14f41104f1944f5,0x2b02f4112]) (by decide +kernel)
def n41_d5_4 := decStates xRoots6 wBank 10 38 [0x71a0d3021b4184cd,0x644b81e3413a0000,0x3540a0003230db50,0x20646c81402064,0x1b62ac12310ab00,0xaa42050009c9c60,0x8144e102800180,0x59c6050009d1c600,0x801c5738c0a0013,0x1c6db8f6040ae558,0x20bf38c250488a,0x167d1f255b703d80,0x208638c000f02c3,0x4618140010c71800,0x74991649d0280025,0x669582193a9e0b24,0x710cf12b00810c,0x48000400e21a4200,0x386e4f10000810ce,0x1b20000e9b9e2038,0x1258042741900060,0x22020012c021b,0x640a0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_4 : LevelN true n41_T 5 n41_d5_4 := n41_g5 (decHints n41_P 74 [0x74fab0ab998770df,0xb021f84f2bab2b2b,0xdf21f021f53f02ba,0x50df80f63fb1fe10,0x850df575f6e554f8,0x2f11f134f1d11995,0xbab2b2b9924fab08,0x50f07f50f65f13f2,0x2f95f0082f63f85f,0x5082f53d0fc021f7,0]) (by decide +kernel)
def n41_d5 : List (List Nat) := ((n41_d5_0 ++ n41_d5_1) ++ (n41_d5_2 ++ (n41_d5_3 ++ n41_d5_4)))
theorem n41_l5 : LevelN true n41_T 5 n41_d5 := (LevelN_append (LevelN_append n41_l5_0 n41_l5_1) (LevelN_append n41_l5_2 (LevelN_append n41_l5_3 n41_l5_4)))
def n41_x5 := toC16 n41_d5
set_option maxHeartbeats 0 in
theorem n41_len5 : 230 = n41_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 230) (nx := n41_x5) hs n41_cfg n41_l5 n41_len5 rfl
def n41_d6_0 := decStates xRoots6 wBank 10 48 [0x6161bb27c596e8bd,0x21823401002181b,0x8060c0db000020,0x4f8000101a18216,0x78000e43036c390c,0x18608d004018606,0x40205c3036c00008,0x10606d804070606d,0x5301c020c0db0880,0x41821603804181,0x71182b014db02800,0x101880a678620293,0xd80536c4d0149f0,0x60d80c0080a8d0a4,0x151a000060040542,0x80a8d092030020,0x1b0040537800040,0x80a8d0040080a6f,0x370040535c000080,0xa6b80e0080a6b8,0x704801014cf31401,0x20299e160020299,0x70040544c080,0x293e2c802029ba,0x151a0a406014db10,0x300a6d8180d80c0,0x51304806014db008,0x600a6d8000383802,0x400d0150b0001,0x206000040680a858,0x3014db0000703405,0x4016029b61281]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_0 : LevelN true n41_T 6 n41_d6_0 := n41_g6 (decHints n41_P 156 [0x241f9a5f0b917f6b,0xf3970f59fa26695b,0xb605b05bf2f0d41d,0x62b2b5b61f62b2b5,0x2b2b772e5b70f61f,0x1f41f655f6f2f646,0x61f2b427fcd270f5,0x7f2b1733b0b6b32f,0x4170b6b41cc150c0,0x2a5f6b6b47cb232f,0xc4bb6b26b7474e0f,0x74170bbbe0f7461c,0x3f715a0f7662292,0x9f29a23f7062f24f,0x4141117d2b1191f5,0xb401fbb11557d91f,0x78bcca1fb]) (by decide +kernel)
def n41_d6_1 := decStates xRoots6 wBank 10 48 [0x2014db0200b014cb,0x3400072029b60013,0x14de0001000c054,0x100602a3401006,0x6c0001c030151300,0xb80a6d8040b80a6,0x536c9b0149f048,0x2a167d80a4f80407,0x7014db028000400,0x1b60007a029b6001,0x600540c0015005,0x36090400299e0500,0x6c053780006c053,0x4029b62c00a4f818,0x4c070080536c2200,0x100a8580e0100a6,0x4001380536c0a000,0x100a6d8002980a6d,0x540cae0149f0482,0xe02a0600010038,0x30003a014db02800,0x5802996000840299,0x2f4000200532c000,0x6038049e9e62027a,0x4cfc13c9f0484f27,0x3b78698000389e6,0x48927d3f4f89f000,0x493e12816449b626,0x927c582249f3088,0x160027f19e7e9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_1 : LevelN true n41_T 6 n41_d6_1 := n41_g6 (decHints n41_P 224 [0xf1144941df444cd4,0xdf38b48b48b4cc64,0x301f071f71f0d41,0x79d481f42141cd26,0x1e1b5f2b11999d,0xb427cb7141481f4,0xff0f611f0f61126b,0x1f64611770e5b791,0x991f22fe0f603f67,0x1121a1ff0f1427f2,0x2f24f4cc4ab42b2b,0x11cc2b996e155cc2,0xb1141414110023f4,0x1e16616221662b12,0x12b11441422a4f2b,0x5ccf0f14cc2bab2b,0x71df65b3e1412241,0xb46662b119696bbc,0xb61e2b4661e161e2,0xb7b433f42b360fb,0xd917f6b0b93761df,0xb2b43f]) (by decide +kernel)
def n41_d6_2 := decStates xRoots6 wBank 10 48 [0x6104db0002c3f8cb,0x180d80c20a344e00,0x104de04806104db0,0x2698242093e06036,0x3c310a89f0000710,0x85467810188546,0xcb0200b0a8db020,0x78bc1513e0401615,0x80a8cf0200c0a8c,0x2060000e151a62f0,0xa8cb0000801c2a,0x1400030252060001,0x128cb00042128cb0,0x604062159d600058,0x602b2ec080042b3a,0xb8567c980159764,0x4bb03c170acf9168,0x593e570565d93615,0x313ad400acbb2642,0x1da770625e810058,0x72b03127c083b831,0xe189e6560101899,0x801c3148c000,0x61897a00010189d6,0x4bb020430c4ed10,0x428657a863fa84a,0x163ac000f13836c,0x48000302c7583403,0x3c06058f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_2 : LevelN true n41_T 6 n41_d6_2 := n41_g6 (decHints n41_P 301 [0x4149955991d2b1e1,0x1e146662b1126624,0x1512f1d41342fbb6,0x9f74f4169f44169f,0xcd444841df1e48b6,0x8b48b469f84f1144,0xf4fd2b4153fac8b4,0x469f153ffd414969,0xf1c1f1e12b79f2b1,0x1df441e141569f43,0xab72f90f43e12bb9,0x2b4e1ab85569f52f,0xfab53f143e12b37f,0xe141994551569fb1,0x5c4003e147f2b993,0x22161112b62b1414,0x211ab2b92f2b6616,0x2f85fac65f144142,0x3c4cd14fccac04f0,0xfcb460df1cb06ac1,0xb4f1460df3873fb0,0x8b80c1cc7b0b42b3,0xcc0f384b85fcd44,0xb1df970df58504f5,0xf2b59b1df6b42b38,0x2b715ab1df142b14,0xcc1c4f8bb1df11f1,0xcc141589fac13f14,0xdf0c50f3ac65f12b,0x70df02f50f54b8b1,0x99fb70df9b1df0ca,0x2b41cc10c6b0b74b,0x2472054f98bd0f1]) (by decide +kernel)
def n41_d6_3 := decStates xRoots6 wBank 10 48 [0x40163e8c6058bd,0x40b1f40102c5f00,0x2f45a08416374000,0x60000e0b1e65682c,0x3c163e400068163a,0x6417a0798e5e8000,0x5bd1fc063fcbb03c,0x59baa20f614a885d,0x3e1648b2f40f0848,0x17a2c09a5f184269,0x52dc8a134b71684d,0x1a5da782693edf09,0x134bd1644d2f4001,0x4798200086c7d01e,0x5c010d8f316c010d,0x1b1da038021b1e61,0xaf400362ec3e004,0x480e0106c7993a1b,0x13ac0900c060052,0x1c0300275850030,0x60052a32406004f3,0x3603002950180d80,0x3cc97018013cc090,0x603002798b603002,0x4eb31406004f30d,0xd00c009d60900c0,0x14a459018013e4,0x481e03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_3 : LevelN true n41_T 6 n41_d6_3 := n41_g6 (decHints n41_P 97 [0x2221f791df21f032,0xfa9f1e6cb6cb5c33,0x5bb4f0c50f0c791d,0x51d5c50c3876b57f,0x42b3b9fab4180cab,0xbb9f0c50f294176b,0x6a76a76a76200c85,0xbaba6402064dd6aa,0x7a74a7475faa4a2c,0x2cb2]) (by decide +kernel)
def n41_d6_4 := decStates xRoots6 wBank 10 48 [0x14a8091700600529,0x16009d6048920300,0x900c014a4080,0x6009d60102e009f4,0x4eb6fc012bc1205,0x101c009f4000500,0x4af00009038014a4,0x9f47d80257b8000,0x7a704012ec020ec0,0x2000a3401020009,0x24100052a1e400,0x28009e6e10025780,0x3b807050013cc370,0x20d802770180d802,0x10013f058004be02,0x7d00e010027981e2,0x402004ee11802004,0x9f403804009e404,0x9008014a83a0080,0x1aea2842009ba000,0x50840135cca08401,0x26ea8c108026d98,0x67004db164210,0x2190024f0640093e,0x34012f409404013b,0x9d6000b8009d65,0x412118013ac12088,0x1b8600976768025d,0x148c00024070052,0x78009b600010038,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_4 : LevelN true n41_T 6 n41_d6_4 := n41_g6 (decHints n41_P 90 [0xf73f2068b4cc75fa,0x6742663f063ff51d,0x7e0fdd666746b674,0x611fb81df21fc9f7,0xc82f3c94f41fdd1e,0x4f30c30c94f63f63,0x9b0d9f0b0b0c9b0d,0xf90009abab2b0ab9,0x94f511e92bab9967,0xa5f74182fcc46c4f,0xcb]) (by decide +kernel)
def n41_d6_5 := decStates xRoots6 wBank 10 48 [0x3004bd0001a004eb,0x27a8a0078027a88,0x2640f004dd3280f0,0x6009ba2281e009ba,0x341a03c013b41903,0x780276a04078027,0x4000240f00529188,0x20026e88c1f00276,0x6906409004cd0640,0x428199616806819,0x2ec00038983ac2d,0x3e5e8004c1560013,0x4e0000e41f3e4390,0x60f9f8000200183e,0x200c1f4e00200,0x7c800038060fa620,0x43d07cbd0080e07c,0x103e798001e83e7c,0x790004e07cf901c0,0xc20176000a60f9,0x504c402f403100bd,0x7a108804f84e2017,0x27dc4100b7054402,0x5bb8c2013ee2880,0x207f51c402f5c710,0x30227ca92a4176e,0x4f900006044eb00c,0x660897a0000608]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_5 : LevelN true n41_T 6 n41_d6_5 := n41_g6 (decHints n41_P 120 [0xf09bd9f2e30c50f2,0x9b03309b3999bd4,0x60010c9967f90c0,0x68cb0cb005500,0x411df50cb0cb50cb,0x351df77f5e600110,0xa2f683f683f6677f,0xdf77f5bf9f9ce9f,0xb3611df612941722,0xc0afa611df415b6,0x2b60f0bab15bab41,0x11df6b12b450f6b4,0x4799f6b0b44b7]) (by decide +kernel)
def n41_d6_6 := decStates xRoots6 wBank 10 48 [0x1038112f478044bd,0x20089f40001c089f,0x44fa008112f8000,0x25b86e0896e00004,0x44af724112dc0704,0x895e7e022578240,0x112bd04044af0b0,0x97a0000e089e604,0x1d06404044dd1641,0x121480c75832089,0x600c063e439018bb,0xc7c8200180c7d18,0x803018fa278030,0x6031f207806031f2,0x249f00c063e44700,0x31d2048340180c9,0x900c064a42d00c,0x31f204940031f200,0x41e0063e4040cc0,0xc758123180c7c8,0x10100e018f900028,0x561e80c5d93c0317,0x8063e809008063,0x44d8180100c75008,0x189b1a00626c6701,0x788184b80c798640,0xf018eb02497018,0x9c0317600]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_6 : LevelN true n41_T 6 n41_d6_6 := n41_g6 (decHints n41_P 132 [0x6b747497f87f87f0,0xb97f74d0f61cc41e,0x1af09b09b330fc9,0xb2fe4f0422e05d0f,0x2f20cb00551e0222,0x70cb067c5f20002b,0xf2e6772266b2f83f,0x5b2b05b9995b66c5,0x442b0c0f99944400,0xa7f42b0ab99942b,0xa85ab5a4a1e90099,0x42555ab75f55a]) (by decide +kernel)
def n41_d6_7 := decStates xRoots6 wBank 10 48 [0x315c062ec53018bb,0x181b80c798c00317,0x414062ed4a018bb0,0xd00c7587803136,0x40bb06404018d900,0x601e610a964d9427,0x4b7140292dc0001c,0x493ee58524fb9414,0x292bc190a49f1142,0x525d8c41495e160,0x73c8f30fc292ac3f,0x3879800791760000,0x1c02070f201c020,0x98800038420e226,0x441c3e40001c5107,0x7980026038798002,0x8070e300008070,0x6262050000e1c600,0x38070f9000070e01,0x38062fa62000,0x117d1301c0217cf3,0x40be718000384,0x254bb00007254f30,0x7a808198687a800,0x54320d097010780d,0x5781a75832020686,0x52a00039034eb000,0x181a950000800606,0x80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_7 : LevelN true n41_T 6 n41_d6_7 := n41_g6 (decHints n41_P 275 [0x21455b574a929262,0xb90922cb1e97cb49,0x8582c924e4f7942,0xd5f000fc000a7f00,0x715b505b0005b2af,0xf260f95c05c03af,0x3d2e636b5c0c1496,0x664af93f7173df4f,0xf6af775af03fb7f6,0x1df669aff4f8af7a,0xe5f55faaf6611fd8,0x9c9ca21dfbaf9c9c,0xb7f5b1691df891df,0xaf9af060df53dc2f,0x115e5f5e21df83dc,0xcaf031df5444baf1,0x1f5f11ac118a1df5,0xdff5f5afabab2b2b,0x424fc2ff5ff5fa21,0x44f5ff5f90f06f4,0xab1100e21df131df,0xacababf5ff5f99ab,0xacacf5ff5f46c23f,0x31df6afa3f50f5,0x6f231df3d131df3d,0x1dfdaf231dfc7f61,0x52b2b1e155eaf553,0x531df750dfdaf16f,0xd7f1e5750df5ab55,0x731df713d5750df5,0xb1bf5510bf73dfaf,0x570df1e2b42b2b52,0x1e5853e2b5a31df5,0x29555fc555a31df,0x26f]) (by decide +kernel)
def n41_d6_8 := decStates xRoots6 wBank 10 48 [0x54a40001c0303523,0x1806a46000080181,0x4013035230000e5,0x2000040981a91800,0x34eb0000404c0d48,0x201c06a520101c0,0x50b00810034eb000,0x1a950f20002006,0xf40d3ac000101,0x1a9500e0101a718,0x19c0d32c0001002,0x1a758003801a7580,0x53034eb0004e0,0x69d6000ae069d6,0x70100d48c0018,0x69c600078069960,0x40001cbc3cc00130,0x5806e617a7d1445d,0x6b26c0b2ec00534b,0xd00593e04186059,0x33100b2ec3202c9f,0x4a450167995c0597,0x2cdd0640402cdd0,0x25e806a717a0c812,0x68dd1e07a2f40f73,0x5d8068317a0c8083,0x4000f4af3e80053c,0x39c5d8140015e75,0x3d0e4fa1d4cb2f40,0xee1c9b6000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_8 : LevelN true n41_T 6 n41_d6_8 := n41_g6 (decHints n41_P 210 [0xdf1e51df2e7f26f,0x1dff7f10461df551,0xf5036f0102bf9c56,0xf0053d115580003b,0xc00fc0fc0fcf7f36,0x7f02208f3d7d08f9,0xec2e3c4483f417df,0x6f46f70fdd117d7d,0xf9c56f91fdd9c9c2,0x492b3e9a46f08f36,0xa00aa0022a2b0a99,0x92014e10df05f22b,0xf922bf18f92220df,0xb9992b17d18f3d46,0xb7d007d59f224492,0xdf56fe7f542e5992,0x10df5455610df510,0xeb1df5510df11555,0xfd2f4bf541df7115,0xd8b4971dfcc13766,0xeb842b30cc70df4c,0x431f5cea1df145bf,0x5eb0c00cab1eb858,0x2329419d271dfeb8,0x9d]) (by decide +kernel)
def n41_d6_9 := decStates xRoots6 wBank 10 48 [0x10e4db01c020e4f3,0x727589c1c9760004,0x90e4f9028000,0x4019f2000e01c9f4,0x680205c033e80031,0x1d8067d004070067,0x51a0081000cfa008,0x6950f20002001,0x9040034e00a0001,0x1f40013c019f2000,0xf4033e80073c03,0x6960002a0067d00,0x600348c09080140,0x403804019e605000,0x8033e87b008033e,0x7d044010067d09c0,0x40200cf201c0200c,0x60140000401a5403,0x200d380240200cf,0x338066d800048,0x348c0a000b000d23,0xe01a46000100380,0x3c00cdb028000,0x4019d6002a0019d6,0x2c000b0033ac0010,0x400675800a88067,0x4bd0000f00cf9000,0x4800518067c8ea01,0x400d292100400cf,0x378067c814000,0x34c4001300700d31,0x18019f2000120380,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_9 : LevelN true n41_T 6 n41_d6_9 := n41_g6 (decHints n41_P 90 [0x3271df24129d65d,0xfb41df6000220060,0xf28f15f7bf6bf671,0xdf667726f15f251d,0xdf6621f8bff4fc81,0x231df051dff2fa41,0xf026fc41df77f38f,0x13d0b2f38fb2f15,0x1df516fc41df476f,0xf414145d41df044b,0xf67bf63d22232515,0x51df638f1e7f051d,0xe7f2]) (by decide +kernel)
def n41_d6_10 := decStates xRoots6 wBank 10 48 [0x33a4000241a00d29,0x1816806748001680,0xcfa000cc00cfa2,0x600042a91b6000e0,0x7400280bb06ca02e,0x3f800e81762399a5,0x333e8003ccbb3cc,0x19f4010665f00008,0xa0003338c000083,0x667c814020667a8,0x1028041e0f500004,0x1e5897a000083c1f,0x5cfa0482005ceb0,0x6060040b9f402004,0xf05cf915c172e,0x1365d8b48017a0,0x41b18cbb000f42ec,0x202009a701f8c65d,0x7541c7104cf50000,0x4099f8020e2099,0x500004008134e004,0x6a0996a020ea099e,0x304f30006004cf91,0x5d800609760000e,0x20fa001092ec0042,0x10028141dc000201,0x20a0fa008282f8,0xe141e600]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_10 : LevelN true n41_T 6 n41_d6_10 := n41_g6 (decHints n41_P 128 [0x6005606006655000,0x560506006655000,0x9209c0b6b231e066,0xcbbf09c3abf9c9bf,0x96f9bf00086f0009,0xf0086f0990900f55,0xf56c000f55abfbb,0xf086f0086f000500,0x773f7205bfa6f0a6,0xfbdfc0fcf7f48f36,0xfc11550fcbd36,0x5fc51dfb51df2bf1,0xd51dfc5fd51dfc]) (by decide +kernel)
def n41_d6_11 := decStates xRoots6 wBank 10 48 [0x50391a0083d038fa,0x81e81c9c0001087,0x28000600e48c000,0x43b81c6d83607176,0x38eb08402038db00,0x4804071f2050040,0xe3e8700080e3e8,0x40180101c7d00801,0x210391a01002038f,0x1e68501c5d800380,0x54c0e48c007440e,0x1c5d89c071760500,0x2ec002280e3cc570,0x6003a4071d61f81c,0x300e3ac001080e3a,0x7c8000781c7c8001,0x403929000a3038,0x72521681c5681400,0x2d038e9000090940,0x1764605a071d2000,0x638c02198bb001d3,0x72020cc5e814000c,0x6e28c00010663,0x257ba83f8083716a,0x41231a1d625c9d75,0x2a02091814000300,0x400110103e80a001,0x2820918140102075,0x140103cc0a0001,0x8a000206d8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_11 : LevelN true n41_T 6 n41_d6_11 := n41_g6 (decHints n41_P 226 [0x606760046a1df067,0x411df7663fcbf9c0,0x7f2e6bdbd7700600,0x1df109d08fcbf668,0x7f51df74505220e5,0x633550066cbf3dcc,0x661e05566051e066,0x61e0556606005606,0xdf00606605605066,0x6c1e05c9bfdbf261,0xf058f99095c556c5,0x56c56c000d1f5cdb,0xf261df03d30505c5,0x6c50001001e53d58,0xdf0003bf3e0101e5,0xe010461df5c5c561,0xfc0005111e01a,0xb3417003bf0bc0fc,0xf2b2b8c0f1e2b6b0,0xc2ab49c112b8d4c0,0xfb3fabf100aa1df9,0xc0f910961df461d]) (by decide +kernel)
def n41_d6_12 := decStates xRoots6 wBank 10 48 [0x6040eb06400040db,0x5600058081d60019,0x1042c00188103,0x202a082703c814,0x412a0000f040fa00,0xd0207d014000080,0x9d2bdd7274af000,0x3b25d800ec17623,0x21ce3008872ec0,0x2165dbb485976050,0x76cbb0009e2e4cf,0x42681b6011a05d80,0x3cc070090c3cc000,0x1087a6d80e0104e,0x43d368210f49e00,0x7c8140007a758001,0x40f4fa000090f4,0x21e6000082a1f400,0x1a080143b8370801,0x246050000121a918,0x7060db0280000818,0x14000080c246000c,0x324b30003c060db0,0x6598000397c79836,0x6cb316c1b2cc9706,0xd9d6038365986e0,0xbb228582dc00024,0x417c000b05d9642c,0x305]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_12 : LevelN true n41_T 6 n41_d6_12 := n41_g6 (decHints n41_P 176 [0xb1041961dfc3fab9,0xf0b3fc3f242b1012,0x440011ebf22929b3,0xf8c5cebf9944ab6c,0x8c5c5c446cab6c81,0x206605605066cb8c,0xb0b65b61c61c9d6,0x3f9d83f4b1e9d69d,0xd1e83f5e9d69d998,0xf83f14cc9d83f9d9,0xbff5f166479d9d83,0x9c2b1ebf149c4abe,0x9a4f2b15047f992f,0x7f4cbacb6cb44b5f,0x7744aa44ea44eafc,0x2e4aaa77444cbacb,0x92925ab5444aaa77,0x5a0df]) (by decide +kernel)
def n41_d6_13 := decStates xRoots6 wBank 10 48 [0x2008442f8fd160be,0xe221e600004221f,0x1dcd303c442f4000,0x603842011a603804,0x8bb028000540248,0x1176320045d8b80,0x22dc53008bb138,0x48044f88a0113e28,0x62008af0b0022bc1,0xa0011e6378045d8,0x23cc4c01c023cc00,0x1003804798120380,0x8f351c07008f30,0x60400e011c67b00e,0x6c25008bb130022e,0x6d878011361d0045,0x400008db11400008,0x11d60019c011d60c,0xb0023ac007700,0x45580031004758,0x24e004054023f008,0x1e0117c000080a80,0x8fa0000f008fa0,0x403808011f411008,0x10024a807010023c,0x5d0340117c050000,0xd101c023c90e008,0x180380479]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_13 : LevelN true n41_T 6 n41_d6_13 := n41_g6 (decHints n41_P 284 [0x2b1a2f035a0df57f,0x15e5b775b75b0a2f,0xd6aaf6a41df6dd61,0x15b5b75bdda71dfd,0xb41df63e5b75b461,0x9bf0dd68fdd6b7f6,0xbf78fbbf0107a1df,0x69c9c381df561dfd,0xb930c0b7b2310662,0x67bf019c491df0ba,0x4f6e5f051df9c017,0x4121f694f38f56ff,0x11f682fb6fbaf114,0x81dfbb1bb43f5b3c,0x1df1e13c19ccccc2,0xc9cc41dffbf51fa7,0x3f0cfa21df9c5af9,0x3c9cdaf9c22f68f1,0x1df52f88f9c281df,0x6776269c056f7625,0xf77a5f6d41df6994,0xfb1dff9f97b59f27,0x149c381df1cf9ab0,0x19c2b19c4ab9c01,0x2d1e13c19ccccc9c,0x1df3c9c15f98f61f,0xec3c9cf0f2d65f29,0x491dfb1f2d9c3c3c,0xfbd78f1cf261dfbd,0x98f6bdc9ff51df73,0x1c3e646f98f60ebd,0x6731df6bbbbbdbd6,0xbf78f46ffbf6697f,0x66648f4e6e4f98fc,0xdf4e6bbbb66460df,0xf6bbbb9c9c69cb51,0x63cb6fd51df6e63a,0x66bbbb63c541df]) (by decide +kernel)
def n41_d6_14 := decStates xRoots6 wBank 10 48 [0x68023e8d1008ba,0x426d800270426d80,0x1300708513000530,0x6000100384281800,0x40213688c0b42132,0x4f814000ce658003,0x9f0206123c08184,0x412e000d04fbba34,0x7527c001a09b7786,0x644fbbe1913e129,0xc89b0283225c00,0x121913a020644e80,0x14de036c0c0c89e0,0x6f1166623c25b800,0x1392ec12234b72c,0xe07580e599660,0x52100060054f9028,0x38d85a814000080a,0x632f40001c513c44,0x3c83f8b22d17a07b,0x52ecad1f40f2b4bd,0x660000e079e6003c,0x382ec0001c383,0x6002ac5d800aa976,0x10bb7987b3e47b2e,0x243]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_14 : LevelN true n41_T 6 n41_d6_14 := n41_g6 (decHints n41_P 413 [0xbb9c9c66c51df4e6,0xe4f8bf66460df6bb,0x61dfab4e141610df,0xabcd68fc2fabcd18,0xbb50bb004e1531df,0x5605605060660bb,0xe10df5e63ebb6bb6,0xb5cd996cb66e10df,0xc6f2bcd2b2b22cd2,0xbcd00cdcd2b47f00,0xfabab416b2bcd992,0x48a8f2b2b48b9437,0x1df4551148b741df,0xb8b4abab48b44484,0x47b7b8b42b37f2b2,0xe2b45111c0f0e2b4,0x9c0fc0f2b0c0f990,0x492b2cf92b907b7b,0xb494761df17f7b6b,0x42babc61dfab2b42,0xab2b2b0ab992b48b,0x1e9025fe61df2b,0x992b92b499d3f98b,0x61dfab9abab2b0ab,0x3f92b99009903cfd,0xa0df2e3492bab99d,0x9bd4f9b558833eb1,0xa7f3cfa31dfeb1af,0x990abab2b33eb25f,0x1e92bab09b67f90c,0x90099ab2b0ab3300,0xb519b2e92bab09b9,0x565558555655665a,0x5655776a1df60656,0x10df585656551515,0xdffb1df921ab014e,0xcb3f78f0086f07a1,0x3bf5058f0a6f00f,0x53d0fc11002c1df0,0xdf4af1ea8a050fc,0xa1df586e5691df06,0x6b0f75060df82e58,0x9f7000791dfb0f37,0x4b66fd2f757af78c,0xd5f66f8]) (by decide +kernel)
def n41_d6_15 := decStates xRoots6 wBank 10 48 [0x32ec004e8bb79c77,0x271d6f40de0027,0x3ac790005336c0a0,0x210a91814000a6,0x9f2ede91fc0a00,0x38ae5d8442b9760,0x15ceb01c572cc,0x224605000301d605,0x7011230000801c0,0x1600875814000,0x10eb00104010eb,0x7e768f6f50fe0001,0x7b07f2645227deb1,0x6f78eef70bef68be,0x48502ddf11fdf01d,0x798244f824f916e0,0x47c0489f1141227d,0x78320913e470244f,0x7517d571fc257d09,0x245792c2fbec3fb,0x70b4af108122bc2d,0x76fb8ee041de47aa,0xf72]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_15 : LevelN true n41_T 6 n41_d6_15 := n41_g6 (decHints n41_P 215 [0xa1df2996f295554b,0xb1014220df1402ca,0x11ca1df110b6b25a,0x4611667718fca1df,0xa1df921418fb8f66,0x43dfbf92147a1dfc,0xbf40541ccb8ffaf,0x143d98f5ab2b12b1,0xffd2152b1ccca1df,0x9b460f0b0b26cb32,0xab44abab48b0b0b8,0xbab8ab3baba848b4,0x5c05c255566566a,0xf30c9696260f960f,0xb060b54044195cd6,0xbab0ab99000b0b09,0xc1df5cab2b1e92,0x3e92b4990080fab,0x8b4941df4066b6b7,0x2babab8b407fab11,0x8b448b2bab2bab2b,0xbf2e5ab3b5a82b2b,6]) (by decide +kernel)
def n41_d6_16 := decStates xRoots6 wBank 10 48 [0x30fc5b2ccf1204bb,0x66090de5d87e1b96,0x561f82cc000948a3,0x4039e60017e039e6,0x4c003e0073cc0021,0x1f80e598000d00e7,0x734ca4000073cc,0x18f80000e6988a00,0xc01d230002d01ce,0x100480e91800040,0x3000082500740c00,0xe918bc0001003a4,0xb5f938ca4000080,0x431760017a59918,0x64122ec25048bb00,0x678245d87409176a,0x559094bb220122ec,0x48001d1b6678745d,0x3b0015a2eccf1ec7,0x136003f44d800879,0x436c007f09b001fb,0x7a000786d800ad87,0x94122ac002589b7,0x6040245587409156,0x243a3ac8c7f82d32,0x7580088084758000,0x20eb001110b0,0x2f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_16 : LevelN true n41_T 6 n41_d6_16 := n41_g6 (decHints n41_P 332 [0x6444667766d5f2af,0xb644466771e6bbbb,0x56665ab451766bbb,0x1c4fb81df5661e54,0x1d81df76fc81df71,0x1446677662b18bf7,0xf9f2b1566bbbb641,0xf41e14152b2cf60f,0xb661e2b411662b60,0x3e5855658551e652,0x1cc4414bf4b6f566,0x106fab551555c1f4,0x7e1d7fabcd88f95f,0x2f4bf8d0cf114414,0x65418555ab41cc17,0x5661e5855658551e,0xdfb50dfe9f351df5,0x5b50df555ab55610,0x28f5610df8511585,0xcb6dd6fd6f4b1df7,0x66cbcb464c5ccc76,0x2299692b692b6622,0x2b662299692b692b,0x1c1df99499692b69,0x1df92b990034fab0,0x1f1d99492bab995b,0xbcb33f1d1dea1df0,0xd6fa1fac44acd6fc,0xcecacacaeca11aac,0xbb50666074facc,0xdf2b150006056056,0x2b1cc153f148d291]) (by decide +kernel)
def n41_d6_17 := decStates xRoots6 wBank 10 32 [0x20ab29000020eb,0x7e59814000786591,0x30cf60000838c007,0x3000b25e83205000,0xcad10c7d020432f,0x796a2801e5a8102,0x40f2f41a03cbd328,0x281e4e9320793a12,0x70e0f10640f2744,0x8e4e8001c172000,0x62d400024643e419,0x1c5ec021f16a1b87,0x2b4000244e3e4091,0x67c84a2997a04404,0x6400010dd0000914,0x21b20c814021aa0,0x647d27419000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_17 : LevelN true n41_T 6 n41_d6_17 := n41_g6 (decHints n41_P 306 [0xf8dd6f2b151455ab,0x4f650df1185f971d,0x8d11ec8dec8dd6f6,0x650dfcccc650df8d,0x2bb5f44f650df84f,0xcc54f2b00cc27f22,0xe652bcc2b2b1e92b,0x6515515855658551,0x2bab2b1cd281df56,0x2b1112b1112b512b,0xf0002c1df002b111,0x1e1961df5c5c381d,0x6c11e95e01e9d3f9,0x1e912e95b1df91e1,0xca70df50fb0f89f,0xc50f50f3b4b42f4b,0xa70df0c50f89f9e0,0xc12fb70df0cb70df,0xf00cb0f1e00c0000,0xc33000a9f000a9,0xafa3f93f1e050c00,0xfa0f891dfa3fa3f8,0x8850f0e3da3fdb1d,0xe3d62f560df1ea3f,0xc33a3fa3f8850f0,0xbc85c880af0c84b8,0x5665665556656628,0xabebabebabebeb55,0x6a0df7eabebab35f,0x53d9b491df2220df,0x25f0030c1df58bc8,0x2c1df0bc0fc000,0xcfc3f1cf00055058,0x2c1df050fc0003,0x9b001c1df8053d,0x9b9b2e05eb09b]) (by decide +kernel)
def n41_d6 : List (List Nat) := ((((n41_d6_0 ++ n41_d6_1) ++ (n41_d6_2 ++ n41_d6_3)) ++ ((n41_d6_4 ++ n41_d6_5) ++ (n41_d6_6 ++ (n41_d6_7 ++ n41_d6_8)))) ++ (((n41_d6_9 ++ n41_d6_10) ++ (n41_d6_11 ++ n41_d6_12)) ++ ((n41_d6_13 ++ n41_d6_14) ++ (n41_d6_15 ++ (n41_d6_16 ++ n41_d6_17)))))
theorem n41_l6 : LevelN true n41_T 6 n41_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n41_l6_0 n41_l6_1) (LevelN_append n41_l6_2 n41_l6_3)) (LevelN_append (LevelN_append n41_l6_4 n41_l6_5) (LevelN_append n41_l6_6 (LevelN_append n41_l6_7 n41_l6_8)))) (LevelN_append (LevelN_append (LevelN_append n41_l6_9 n41_l6_10) (LevelN_append n41_l6_11 n41_l6_12)) (LevelN_append (LevelN_append n41_l6_13 n41_l6_14) (LevelN_append n41_l6_15 (LevelN_append n41_l6_16 n41_l6_17)))))
def n41_x6 := toC16 n41_d6
set_option maxHeartbeats 0 in
theorem n41_len6 : 848 = n41_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 848) (nx := n41_x6) hs n41_cfg n41_l6 n41_len6 rfl
def n41_d7_0 := decStates xRoots6 wBank 10 48 [0x83036c020c09f,0x4b0193e000604d80,0x14df0042b014df2,0x26f82c0293e0082c,0x55c014df0043601,0x29b603002029be0,0x40b0040537c06004,0x80a6f8e40080a6f,0x4f05c01014df00c0,0x2029be0e802029,0x537c180040537c14,0x440080a6f81e0080,0x14df11801014df0,0x617002029be29002,0x40537d5d0040537,0x6d8120080a678000,0x4110149f00001014,0x300a6d8160300a6d,0x5b06c06014db00c0,0xc029b62480c029,0x536c0c0180537c04,0x180300a6d84c0300,0x14cb00006014db0,0x24fc08029360000c,0x149f8140525c2901,0x29370300a4b9a40,0x40525d12014972ac,0x292e0001a0299669,0x1f80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_0 : LevelN true n41_T 7 n41_d7_0 := n41_g7 (decHints n41_P 988 [0x377bb70e5b6b5b5b,0xb2b476999773e0f6,0xf6677724f6946962,0x5b51f7781f91f770,0x7963df7bb0e5b25b,0x46962b2b4003f607,0x76777f2f623f6769,0xf0f722f61f32f71f,0xe07be95b99751f77,0xe91e01e71e91e2b1,0x2b72b9992b991e01,0x35532e16b117991e,0xe19119199148b8b4,0xf53f1014fc1f4923,0xb0b03b9b0301f742,0x77403b002c06b0b6,0xf6b1f70003b51154,0x7467744112f11462,0x4293e290fb1f1b47,0x2cb1e11e0224780f,0x22cb2290f33f43f,0x8b8b7242f4724272,0x43b29b33b2330747,0x297433b4a0f611df,0x1e20226332229b22,0xf412121126472724,0xfbaf4263b33b0212,0x1f47244f41744a1,0x1174f8778744762f,0xc1f477447741b914,0x2009922184f90f1b,0x603b033063303b32,0x2cc1df9295e25000,0x2c2f774261e11e02,0x4f212052f72f226,0xe01b000b00b90f21,0x1154774300323321,0xbbb1e050061b0065,0x44866745b5b2929b,0x3f24117078047774,0x8484002c02929271,0x200251150cb0008,0xcb4a42929441e0cb,0x8044e4f1e4844cb4,0xf34f2713f2411408,0x4cb4447bcb4cb433,0x8cb043fcb4466cb,0x280f72411cb1444,0x4cb4540dfcb000cb,0x1550cb1e0cb00068,0x27674a7f62200251,0xcb47b745b5b74746,0x1714478070747774,0x634fcb3e280f7271,0x222cb22213f4742,0x992221e9cb21e11e,0xe4f664332df73e92,0x711f290f621e11e0,0x7121121e02002cb7,0x909222bb9bb92e14,0x46647797792b9190,0x86022241e140440,0x7707050101e76114,0xe25e92221e971717,0xe03e21e11e01ebb1,0xb0b5e21e01e21e11,0x662bbbb5b5bbb0bb,0x27772280f33b3b32,0x73b3b6671b774114,0x25e92221e9780f77,0xe01e21e11e01e11e,0xb7e21e01e21ebb1,0x77430031e26b0b6b,0x2140022111e21e14,0xe502fe15e2b4e11e,0x1e97e11e71e11e71,0x11e01e41e25e9222,0xe01e21e11e03e21e,0x2fe15e2b4e15e21,0xbee11e71e11e71e5,0xe11e71e502fe15e2,0x2dfae94e27e11e71,0xf1e11e042219e227,0x54f17e085f7d7d95,0x71e504fe15e2b8e1,0x7e11e71e11e]) (by decide +kernel)
def n41_d7_1 := decStates xRoots6 wBank 10 48 [0x3014df0007e014d3,0x3e0b816029b60181,0x2c0537c1d02c053,0x26f8440580a6d840,0x7ca60149f0240b01,0x47a26029364d00a4,0x40000c0537c92014,0x180a6e8000180a6d,0x1f00017014db0240,0x80980a6e8c6029,0x30380527c280149f,0x76029b60001c029b,0x14db3500526c000,0x600020029b600048,0x7c540149f1fc0527,0xa00a6d8400a00a6,0x526cd50149f000,0x29b605030029ae8a,0x171c40527c000600,0x13e5a00a4f8d6029,0x536c020149f06c05,0x365280a4f8000100,0x27c6c0149723c052,0x26d88e0293e0780a,0x22014db0000401,0x4200a4dc0e0292e0,0x3580526c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_1 : LevelN true n41_T 7 n41_d7_1 := n41_g7 (decHints n41_P 1369 [0x172e2b1e11e2b4e1,0x71e11e71e11e57de,0xbb4733b43377111e,0x777f3347475b5bbb,0x270af2421f447766,0x2c5f274248b4733b,0x474744bbbb5b5b47,0x4488b4667e5f1717,0x8b44463f75f4778b,0x26b0b6b0b47073b0,0x1e21e1477430031e,0x7b46b0b6b0b1e244,0xb271171771388344,0x1e2b494f1e42a1fe,0x7e15e75e11e2b111,0xe29e94e202fe11e5,0x15e01e11e41e000f,0xf9b773b47741b31e,0x2c029295881bd9,0x251150600ea2df0,0x4f00605af7782f20,0x3380567f0500a5fd,0x62203b2551e32c3,0x909331e0603b022,0x115071af664705b0,0x5337411df0020025,0xb5bbb0bbb0b70770,0x43773773663bbbb5,0xb77786623b9b2411,0x90df3b34b3338783,0x81e3151185558339,0x20b20b001e515185,0x54774063223002c0,0xb1e01b0063003511,0x3b663b005b000b00,0x35115302220307,0xb009093e07078063,0x50797f6682f70005,0x711df06002002511,0xe5b7077050070007,0xc2f2411606801e72,0x21e9747744767626,0xe11e01e41e25e922,0x1e01e21e11e03e21,0x501162b12b2e15e2,0x762211caf1621605,0xe72e5b61162e1667,0x6c2f24116069af01,0xf777652f6a5f6762,0xb6b0b7cb7785fd5,0x1e1477430032e26b,0xb0b6b0b3e2003223,0x37733773447b7b46,0xf44882a0f3b24114,0x292964726247241a,0x460771b7bb775b5b,0x4876776246261140,0x6b0b6b0b74774744,0x1e21e11e730031e2,0xe25e92221e91e277,0x1e03e21e11e01e61,0xe1995e21e01e21e1,0x61142200111b12b1,0x929111411b2f1451,0x11143df2b2b1112,0x211e21df14216055,0xf1151611187f7742,0x6b0b6b0b411411b2,0xe21e1477430032e2,0x1e91e218b0022111,0x11e01e11e25e9222,0xe01e21e61e01e21e,0x31e16b0b6b0b7e21,0x4421121e14774355,0x1e4a46b0b6b0b3e1,0x411422477cb23883,0x8b1fa7f44cb42772,0xb6b0b70b4e4f444,0x377bb75b5b6b5b6b,0x26114762227733b6,0x7c1f66777d9f6246,0x97911f773af411df,0xf7bb775b5b25b292,0x6114082f6077963d,0x7772f6d4f6762462,0x4f95fb7f711df767,0xb10b711f77aaf7f,0x35531e16b16b0b6b,0x23e1211212214774,0xe11e01e41e29e922,0x1e03e21e11e01e21,0x41e01e11e29e98e2,0xe01e21e11e01e21e,0xb00b004b09e21,0x503b03b032323b,0x5b00300351154774,0x43b8bb0bbb0b885b,0x437733b8881e7343,0x6087202f3b2411,0x600060060960df60,0x6200251156050606,0xb92b911605605677,0xf14694f6472b12b2,0x6f1421715505073a,0xe5b72e173e122110,0xbbb2bbb2b52b52b0,0x46458651e2b72b72,0x5452b1b62b1e7476,0xe2b772b552b1e74,0x92222b47772b2b44,0xe21e11e41e01e29e,0x6e24221e11e25e01,0x1e55e12b15e2b111,0x4fe11e55e1411e6]) (by decide +kernel)
def n41_d7_2 := decStates xRoots6 wBank 10 48 [0x3014970015e014db,0xe0292e1b80a4b8b,0x680527c120149f0,0x61d00a4f84a0293e,0x7c3f0149f1080527,0x4f8100293e1600a4,0x4970200523d5b014,0x292e3a00a4b92202,0x526cd70149b8200,0xa4da2a02936540,0x534c0001c0536cb2,0x366c00a4d8000380,0xf00536c00030053,0x29970480a4d800,0x149d2d4052740a00,0x293a1f00a4e8ec0,0x49b1240657cdb828,0x793e0089e4f80caf,0x1b0100613cdb0444,0x13e0589e4f80c279,0x30101313cdd1e84f,0x2793e00008279b,0x51627c0013c9b0,0x60d27c4f80c8b136,0x948927]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_2 : LevelN true n41_T 7 n41_d7_2 := n41_g7 (decHints n41_P 1709 [0x270b0b90b99795b9,0x22b112b1e07bb727,0xe5b792b792b99299,0xbb4bb41e7bb4bb40,0x41e7476868bb4bb4,0x1e41e761b635f646,0x50e5b1e4745e71e8,0x862e5bb5bb51e71e,0x574f6564641e7475,0x5745e71e545451e7,0xb72b52b52b111544,0x12b2b1bb2bbb2b72,0xf6164641e7475865,0x77155145451e7184,0xb414441147771e17,0xfcb720b20bcb75b5,0x3b377f7242442fc5,0x772713f1e7e5f3b3,0xb2c07714147213f2,0x239b022c20b20b00,0x1574740003030023,0xb00b00b7b03b015,0x62af21f41b2d3df0,0x4040003031e06a0f,0x5151445052032023,0xb5b0bbbbb7b4401,0x383887272661b4bb,0x2442c2f21e4c2f48,0x12b12b1166141444,0x151212161410b10b,0x1747411caf165353,0xb0ebb66bb6121211,0x7271e62620b20b60,0x626441e648363462,0xb11641614442662,0x12112f12120b20b1,0x7411e21df1453532,0x112b114121211174,0xb0b2b0b2b0b12b2b,0x4feb11475f41bab2,0x1551156a1f635f14,0x141406f141115353,0x27418b3e12112121,0xb990b3e97b941121,0x72729bb1b471b90,0xb2920b4949903039,0x1bb912b12b92b290,0x2b42b42b52b52b11,0x3df42b442b2b4114,0x144463f1e45885ad,0x535f64feb35f48b1,0x14858558b1145454,0x1414411106f4441e,0x8b1e01e29e92228b,0xe11e25e01e21e11e,0x1e61e01e29e9ae21,0x21e11e25e01e21e1,0x12e91e24e9099ae,0x21e01e11e21ebb1e,0xe94e21e13e21e01e,0x1e21e11e71e01e29,0xe9ae21e1711e25e0,0x1e21e11e71e01e29,0x29e9ae21e11e25e0,0xe01e21e11e71e01e,0xe976e9ae21e11e25,0x1e21e11e71e01e21,0x117e21e1711e25e0,0x472b2b112b2b92b9,0x507f4f6114607f6,0x21106f1421751155,0x71154f1116af2e12,0xb2b52b52b11171e1,0xb772b12b2b1bb2bb,0x1665f64567f65772,0x45851e7aaf7104f6,0xa21df35f11e71551,0xe922274711154f14,0x1e21e71e11e01e29,0xe21221e1711e25e0,0x662226226922299,0x7766262161e1211e,0xe92b92b909095b96,0x7bb727299799972,0x922b712b12b92b1e,0x91e25e9222997992,0x1e71e21e11e072e,0xe21e11e21e01e21e,0x2b2b919919909096,0x50119119f04df2b9,0xccccb7f1e1b2f105,0x50501001001e1d5f,0xf12221e16af11010,0xb1e55e15e2b4e106,0x2204fe11e55e11e8,0xe11e8b1e01e29e92,0xae21e11e25e01e21,0x21e11e61e01e29e9,0xe21e11e25e021b1e,0xe21e11ebbde32337,0x1e03e21e11e021b1,0x2cb4cb41e31e01e2,0xacb4466cb4cb444,0x42b2bcb2b44408cb,0x49e9299923e9acb9,0xb1e09491e2b1e01e,0xb90b5e91e01e91e2,0xb466430031e92290,0xb99909969961e2,0x393391e01b000b,0x1b00652b2b546643,0x42cb000cb2e05006,0xcb1e0cb000684cb,0x9923e900952b2b55,0x91e2b1e01e49e929,0x91e01e91e2b1e094,0x6bb65b760bbb0b5e,0xdf942b2b66636836,0xb0b466442e696231,0x836336bb65b760bb,0x9616f942b2b66636,0x4b34b33386688666,0xe32b52b2b8555833,0x60001e52b52b8581,0x660006006026000,0x6900952b2b560506,0x90b1e9226056051e,0x31e05e61b690b90b,0xb999496991e2b030,0x9929692e2b462b92,0xe2b1e0ff3dfee929,0x1e01e91e01e61e91,0x1e2bdaf2b9992b99,0x3992290b90b499,0x9969961e2b47743,0xe01e49e9299925e9,0x91e2b1e09791e2b1,0x6b2c09b05e91e01e,0x40003030093939b0,0x9b02b52b5d7f49b,0xfaf46b7b000c83df,0xbf731df26fa31df,0x90934040003031e0,0x2b52b52b44505903,0x40]) (by decide +kernel)
def n41_d7_3 := decStates xRoots6 wBank 10 48 [0x70b0fe27c3f82c9f,0x18030826f8022093,0x184136c061049b0,0x2093e058824f818,0x4127c281049f27,0x2093600018209b60,0x2a23c080a89f000,0x8946d8022513e04,0x4a32c061289b0000,0x18946d800068,0x128db00024128db,0x3e00008251b60003,0xc128db0304a2,0x41597e0500025196,0x42b3ec8b0acbf05,0x7782e008567d80c0,0x4010acfb074010ac,0x59f611002159f61d,0x90042b3bc460042,0x1e1597e2d0565f8,0x7004312fc460acbb,0x7e040625f9341897,0x504bf020312bc311,0x20b1f61b02c5f822,0x3c5a004163f40600,0x82c7d8340082c7,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_3 : LevelN true n41_T 7 n41_d7_3 := n41_g7 (decHints n41_P 1207 [0x9692e66b61ebb666,0x9696441e64836346,0x1e1642b62b444966,0x1453539191e7f16b,0x419191111e411f7f,0x300322292220b20b,0xe202262261e14664,0xcb46256f66459f61,0x1e25e93e21e936f4,0x11e02421e11e01e4,0x2bfcbae21e01e21e,0x22cb22208f4cb426,0x20b20bcb21e11e02,0x1666368366bb65b7,0x466442e62656f241,0x6226bb65b720b20b,0x656f2411666363b3,0x20b36f66eb3b6662,0x64063223002c020b,0x1b0063003511546,0x90b90b90b1e9221e,0x1e103031e05e67b6,0x2e14612122242622,0x2262269222922262,0x262161e1211e0662,0xb2e91e25e93e22e6,0x1e01e61e21e11e07,0x46f12221221e01e2,0xb11683df2b4221e1,0x1df46b1112b2b112,0xab14bfa41df11474,0x155115ab18f941df,0x141415f141115353,0x94418b3e19119191,0x83df42b442b41191,0x2b111442b52b52b7,0x1e458851112b4114,0xfab48b11444841df,0x54545ab541dfb41d,0x41e14ab58558b114,0xb8b1414411115f44,0x31e2370df990b90,0x2262261e1477430,0xe01e20c1df2e9222,0xb2262fb774261e11,0x3e2fb21fb2120fbf,0x229225e9622df2e9,0x1e02721e11e01e42,0xf2e99e21e01e21e1,0xe04221ce25e9b62d,0xe020f7d7d20f1e11,0x2df009091e120f17,0x2511506002c0aa,0x1c1c00601c771c2,0xb95b62b98051c050,0x5502e12b62b2b92,0x762211051df16216,0x2b92b961162e1667,0x1605501e1f33df2b,0x15c774221138f142,0x4114117bf1151611,0x605b60909090060,0x1156050606600060,0x9605605677620025,0x25b690b90b90b226,0x1767622030322262,0x1e25b64e9269621e,0x161e1211e0662226,0x2b92b2b967766262,0x21991990909583df,0x7bf1055011911922,0x1e1ecccccec1e1,0x1ec1101050501001,0xf43071e1ec12221e,0xc34c72c00c504bc6,0x4c7c0f38534af374,0x91df3c45b48f5cac,0x6672992f891df10b,0x6f4ca6f25f0d3f4a,0x90c103b3c3cfbbf8,0x3c4acb96faa1df42,0x1df5cac5c73f4cf1,0x7c1df8c1dfb4f435,0x62003b0c103bb9f7,0xf38530a3df1a3df,0x4b373dfbbf64c7c,0xdfb4c786f4b00c58,0xefb2c3df4c0efb2,0x1df01ffd77fbfb1d,0xdfab46fb5c5c4cb5,0xeb0dac29ebfb0ec1,0xebeb7b448b80cab2,0x2b6eb41ec15414df,0xde1fac4c58fabab1,0x461df3abab18fac0,0x33d51df4b514df4b,0xbeb770d11ac71771,0x6bac0e0bf51df6be,0xc0c0ca1facebeb6b,0xf0c561df5ababaca,0x1ac85e51df0c614d,0x1f41eccc251dfcc1,0xcbf1ebeb440d111e,0xc51df4c11fd2b42b,0xffdabebebabe1f0d,0xfacac0c0ce1f0d64,0xffd0dfde1f0dac58,0xc02df102df04541d,0x71b0702df502df50,0xf0004b4fb37043bf,0xb4c1df030c61df79,0x9b4b24d1df04b9,0xc7fdc1df0]) (by decide +kernel)
def n41_d7_4 := decStates xRoots6 wBank 10 48 [0x7058fd03c01058fd,0x2c7d8220b17e0183,0x2ec06058bf00c060,0x47d8160b17e0302c,0x7c14058bf0000305,0x5f8b40b17a2202c5,0xbf364162bc7b058,0x317f0602c5f88c0b,0x162fc52058bf8341,0x2c5f8340b17e408,0x58bb068162bc00,0x26397e0782c5e80,0x2fcc71fc3331cbf0,0x3f9626417e00990,0x7cbf0000e580fb32,0x9167e9fe3f8527,0x48b2f45222cbf03c,0x209a5f8022697e07,0x6f1347f0944d2fc5,0x21b1de0e8021b1,0x63bc0c004363bc1e,0x240086c7d8120086,0xd8fb098010d8fb1,0x6000021b1f617002,0x8363e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_4 : LevelN true n41_T 7 n41_d7_4 := n41_g7 (decHints n41_P 470 [0x1df021b04d1df200,0x512df024b9b030d6,0x4c3f477447740b3f,0xf51150c61df0047a,0x702c0c3f29920b3,0x40b5f4b2df024704,0x2c4b153df0247070,0x883a3df0271df000,0xb0f4e0ebf3309b55,0xb3df04b04b004b4a,0x47b0f3c3df2e02c0,0xf05c3df788474b4b,0x77402cb3fb5f914d,0x50cc3f3bc6f47744,0xb4b6b004b4b0002c,0xf51150c7f009b4b3,0xf57f29927b7740b5,0x3f0547f0502ce61d,0xc4bb0f4b6b2e02cc,0x7f3b4b00914df4b0,0x20eaf9b003c61dfc,0xf300000f09b030c0,0xb5115477433000ea,0xf6b0b0b6b09,0x1d2df02017f9b003,0x43300017f30009b3,0xb0b6b09b5115477,0xb380040a22e0fd6b,0xaa06606d6da2faa9,0xb6b9b4b41140770,0x2f6d3b4b3b3b6b0b,0x1df4c1df4b1df4ba,0xd3c3df31d1df3b0d,0x153df05b4c3df5c8,0xb0f03a3df2a3df0,0xb14df1e0814df500,0xfb76f4000c71df00,0x2d2e9fc9f293b0d1,0xdfd3b3b7b448b83b,0x88f7b063b454d004,0xfde1f27f93f4cf9f,0x7778f32d88f731df,0x111e1f437733e9f7,0x1df6b3b3b44281df,0xffd6b6bfd0e0b38,0xa7a1df4c93f3b3ba,0xb81dfd81dfaea1df,0x603ba4f43cfbd2f,0xc1dfa7468c1dfa78,0x98f8fb6a7fbf2d69,0xfa26bf7af4cb66a7,0x8bf647bcb66863d]) (by decide +kernel)
def n41_d7_5 := decStates xRoots6 wBank 10 48 [0x7148362ec0f0d8bf,0x7e6d22e5f8028b97,0x4fd0060e2fd171,0x60783e009fa0183e,0x2406004fb044012f,0x9f60580c009f61,0x1b018013ec03018,0x30027d836030027d,0x7b03c06004fb1240,0xc009f62e00c009,0x13bc0c018013bc04,0x24030027d8120300,0x4fb09806004fb1,0x60600c009d61700c,0x18013ac09018013a,0x5f892030027d0000,0x4fb460012fc29004,0x6816009de0b81600,0x13ec2202c013ec1,0x12058027788c058,0x5584012fc9a004bf,0x6009f62d006009f,0x3f40f00c013f4000,0x2018027681201802,0x44012fc33004bf02,0x9f62d02e009fa5,0x40f05c013f40005c,0x41e00976800025f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_5 : LevelN true n41_T 7 n41_d7_5 := n41_g7 (decHints n41_P 525 [0xaa4fbb0f1a3df4b0,0xffd44662c3dffb4c,0x34ccb44c81dffb62,0x7743003000602060,0x6b0b0b6b0651154,0x331b6a72e0aa0df0,0xf4b1df34b023b1b2,0x620632d1df3bfc1d,0x767cb2afbacb474c,0x12df2020292fa242,0xca2474ab6f279f05,0xca433faa8af292f4,0xc4c1ea8af2424244,0x64a491df2aa2aaaa,0xdf43facbcb6a4c8c,0xc61df0922cb1291,0x1dfa87a8a42cb37f,0x2cb02fb11cfa8f5c,0x3bcbfbd2f6262692,0x47fbfb003ba4f06d,0x1691dfcba8c74cba,0x791dfa87787492cb,0xcb8afcb3e26cbfb1,0xcb20cfcbcb22292f,0xcb00037f0226dc8f,0xb0a8f491df2cf000,0x2100200cb0b6f00f,0x5cf02266777fb41e,0x444c77cb41e10c3f,0x114c5c1dfa66a1e2,0xfb90f2fbcbcbfb22,0x8c4a44cfb21fb28f,0xaa2cbcb23eacbcba,0x78fb22a674c6a2cf,0x872df47fb2aa7867,0x3b28a1df25f83b4,0x9f4cf48b4d72df47,0x67c1df9c1df74fba,0x32eb48b242ac03b,0xdf20201b9b4b3026,0x4b1bf2dc1df04b2,0x222362364d1df23,0xb63002332b6f1bf0,0x9221b620c3b00331,0x30c23303b3b06609,0xd2df23300c9229b0,0xbbbf84be9f829b31,0x6d2df493f8d2df4f,0xf3c9f4bd3f4c740,0x2df4b434c0fb86fb,0x44c4c47c81df7d,0x1e033009b1e53003,0xfd009b]) (by decide +kernel)
def n41_d7_6 := decStates xRoots6 wBank 10 48 [0x518c012fc9b004bf,0x26009fa07826009f,0x3bc0904c013b4040,0x40e802778280e802,0x4bf1481d004ef11,0x97e14002578500,0x4af0000e004fb038,0x9f6b10025fc2000,0x6f58c012fc000ec0,0x20009f62303c009,0x4fa040012f800,0x27e93a0095e0002,0x2427004ed03c270,0x20a002778a80097e,0x4fb14814004fb02,0x28009f6170280,0x519004bf368012fc,0x78360097c0d8025f,0x3f110012f844004b,0x10027d804009,0x8013e802004be,0x1a0096eb20025d80,0x4bf03ca7004fd2,0x27e81e0a8027eaca,0x2415004ed0101500,0x2d00276a020097e0,0x145004bd024]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_6 : LevelN true n41_T 7 n41_d7_6 := n41_g7 (decHints n41_P 603 [0x884b4b3800a6f4c4,0x8503b10c5354b3b7,0x3b30c1003b5553b1,0x13b99220053b335,0xb3320261e051053b,0x220cf5bf3b09b204,0x41b1b1e6229b3b00,0x8f3b227804b84c9b,0xf6e2df93fc03df42,0x1df05f4c2780503d,0xb6223b3b1e228f6a,0x9674afc262639b21,0x23df226a4c796f62,0x6629627cba8d1df7,0x3baacb52f8cfbb8f,0x21b1b667fb77af3b,0x323dfaa8c8c1b1b2,0x267fb77af66e61df,0x9f8cca1df3cb8f26,0xb8cfb8c8cfb0e8c9,0x6d81df03b3b01e2f,0x3b3b5e21e1723df6,0x360c0df3b34b01b2,0x503b03306300322,0x290df03b0060990,0x66fd23b83b2424c0,0x687746aa1df47fb0,0x66f1b26472724c4f,0xdf2627282602330,0x2f4ca2fb24a2473b,0x4ca4246b42b1faad,0x4f4ca2aa2aaad2f4,0x3153df230aaaacaa,0x36b3202c09b9229b,0xb209b88304b1df32,0x622d72742e02c209,0x4c1fdd6696ffb922,0xfb669226863df727,0xb725b1df72fddb8f,0xf77fbc6f373df276,0xfdd266296f3c66b4,0x722e3cb9fd3ffb70,0x7fb6657f473df272,0xd8cb8f26629b1df7,0x5ffb3cab1dff2fd,0xb0e3c8b1dffb0e3c,0x53003466400fbddf,0xe01b00600330061e,0x3006466430031e54,0xe0db0df01b006003,0xaf02635d1df317f4,0xf09b3d1df6d1df3e,0xb303c1df009b9d1d,0x1001009b00c03309,0x10c09ad1df9000,0x23303b003c1df263,0x990051e0390df002,0x61e58778300300,0x4e0bb1df0060033]) (by decide +kernel)
def n41_d7_7 := decStates xRoots6 wBank 10 48 [0x7844012fc59004bf,0x78027dc240097,0x11c012fc5c004bf0,0x6418025f8c80097e,0x7cb6004bf0f8012b,0x8009f6518025,0x46004ef2b8012fc,0x9f60488c009de06,0x9148013bc001180,0x2cc0097e2d8025b8,0x71bc012fc37004b7,0x6ea00025fc260097,0x2dcca004b7140012,0x25f98a0096e03802,0x4bf048012fe1400,0x97e128025f8340,0x40127c3f004bf0e8,0x28024f9320093f0a,0x1a0049f1f00127c4,0x320093e470024fa,0x759c012bc12004af,0x5e16802578340095,0x2bc3f004af46c012,0x2040095e16002]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_7 : LevelN true n41_T 7 n41_d7_7 := n41_g7 (decHints n41_P 839 [0x404c0a3df4b4b4af,0x63b37084b820e3b3,0x23b3b4531014b52,0x487a8267d1df0c7f,0x84b5c1df210d23ba,0xa384b23b3b0404c,0x23b101354b3b1c48,0x601b6003b03b3b02,0xe210103b06022020,0x23b4501012607081,0x261eb73f4c492260,0xbab66b4ffb47848c,0x7fb744fbf83b3b8a,0x5b445b6648b7c447,0x3b1b1bab66ab1b1b,0xb2d0d0d691dffb3b,0x98f54b4b5552267f,0x6640d0d4477fb744,0xf5665fbc4f5b555b,0x1dffb3b3b74f1b0d,0x84b4b8d8f40d0d79,0x484b07fb823bfb45,0xc1df3008073b51df,0x5c5c43300714df0f,0x9b0033009b1e54,0x814df00d1df34e01,0x9b1e545c5c43300,0x12e089f009b00330,0x7fb7446bf50c0c51,0xb66f2e1640d0d447,0xd2e10c84f11161f,0x4477480c0c8abab1,0x6ab5b445b6640dac,0xb0c0c53fdb1dfab6,0x1d7101354b891dff,0x4df292ffb2aaa427,0xfdc1df2000320091,0xc644d40a14df9279,0x49210d24c1b76f44,0xc7244624c1b276fb,0x3999224c623c63,0xb0b9961e2b47743,0x32e909370df99699,0x43300b14df01d1df,0x99b1e2b448f4c3df,0x880df999b990b0b9,0xdf02d1df32299909,0x1460f60f43300c14,0x229b290b0b929b1e,0x30039922209880df,0x90b0b9961e2b4664,0x30032e9092929969,0x90b0b9961e2b4774,0x6430032e90229969,0x96990b0b9961e146,0x3d1df32e9092929,0x145c5c43300d14df,0x9d1df90b0b999b1e,0xc1df91c1df999b90,0xd99ad1df9000992,0x77c1df77fbaa1e91,0xdfa22acbcb6b722,0xcf3b3b25ffb42fbb,0x6377330092fcbfb4,0x20009a0df0060330,0xb9b4b4b4d1df1e02,0x69b9b0229b6b0224,0x86683003009b9b1b,0x601b00330061e5,0x3303b33e0225001b,0x3c2203b02206b322,0x6b62268b8b64c666,0xb64c1e622666bbbb,0xd115c5c112e64c3,0xb12f112216b12211,0x5d1df300e7f13b3,0xd00601e306355443,0x22000f]) (by decide +kernel)
def n41_d7_8 := decStates xRoots6 wBank 10 48 [0x24013bc62004af,0x5000976040025780,0x1c013cd46004bb5,0x2758001d0027d800,0x9004eb0000c00,0x78027e8b20097a0,0x4ad0240f004ed024,0x97c5b8025f07c00,0x2d40cab8587f1240,0x17e0942e5f9303f8,0x700c0607cf90a618,0x65103e7e8520f97,0x7cfd00c0b07cfd0,0x2000060f9f200006,0x742807cbd18c1f2f,0x1c0f9f20703e5,0x1f2fc000401f3ec,0x797e000040f9f601,0x3d0000707cf30481,0xfe238805f81e0f9,0x78647f045482fc40,0x227dc363f8230d17,0x2ec06044bf010060,0x25f8160897e03022,0x1c8112fc7a04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_8 : LevelN true n41_T 7 n41_d7_8 := n41_g7 (decHints n41_P 990 [0x115c5c306d1df300,0x8082201006033063,0x1102010c4c3b0b9f,0x51dfcc444c50c0c5,0xeb6410d2e14eccc3,0xda9f4c1e1441b4c,0x3b10d44f1ab66ab1,0x3004bf1e10d1e13b,0x330061e58778300,0x77830034e01b0060,0xdf00600330061e58,0x11005fb00fb00eb1,0x3e3df4547f5a3df5,0x77fb7446bf164dbf,0xffb5b1df1162e1fb,0xc1df04f1fbfb8b1d,0x6fb1fb1e1bc1df1a,0x24c69b1df8c2fb47,0x662661e266222112,0x2262626616115bf,0xf80006011007d1df,0xb1df00601bf0226c,0x6a1df022100299fa,0xa024c01ac1df0122,0x7fb0a3df4b4b78fa,0xb660c50f50f0cfb7,0xfa66a5b41f314df5,0x1dffb3b3b14ffb1d,0x7d1df222004b03b9,0xc3b3b00223e037f,0xf03b3b022299223b,0xe21e18d1df66b81d,0xb1e21e11e601b601,0xe11e210103b06021,0x21b0068833005e21,0xa44ca8c1e05001b2,0x333021ea221ea664,0x651154774300320,0xe01b00606b0b0b6b,0x801e51e08cbcb82,0xdf2e01e50bd1df6e,0x266204fe056e0cd1,0x4079bf7004c34ba3,0xb1b6b0b0b6b66411,0xd1df63b3b1b1b661,0xc3dfac1d764ce8fe,0x4da35bdc3df4b6dc,0x32df3ba32df8d4b0,0xcb112df04d03a5bb,0xc9922550008aa4e0,0x3b932df8d4b37302,0x72df4d23a5bc32df,0xf9b7cf3182df8586,0x2df032c5889b3e1d,0xf1e1df22556e0639,0x2c2e1dff8f99ae1d,0xaa02c8055e1df050,0xbab33884b8887766,0xb084d89b9b83322a,0xe02c1e355334e069,0xe1df7cf5e07006a1,0xe0d1f4d81e355007,0xf1e1df1e073e06a1,0xcf99002820558e1d,0x1f8054d050d1f4d8,0x813df660923df00d,0xdf5bc13dfb13df8c,0x2d3632e1df290be1,0x953df3c2d7e43df6,0xdf3227cf35ba53df,0x43df6b43df0603e1,0xdf763df7f53df3cf,0xf8f921e1df05ba63,0x3dfac1d79e1df8cf,0xa35bec3df734b3bc,0x85511053df56524d,0xd775156c4552f3df,0x1df51e19e3df1514,0x51ab5514d9e1df5e,0xf05181e18114d511,0xb0f0f93df0153d,0xc14df1e0714df50,0x2a7001e3550fc220,0x2d334c0e4b5b88bc,0x1df437733a7774d3,0x4b4b442f1df1115f,0x3f1df0e0b4f1df6b,0xdfde1dffe1df6b6b,0xee1df1f1df02f0f1,0x31df6f1dfa4b4ba,0x248f1df67ce1df4d,0x6511547743003233,0x2e01b066b0b0b6b0,0x3003233245902df1,0xb0b6b0651154774,0xcb9cf22e01b066b,0xa4acf477467740fc,0xcb51152002200247,0xcb9cf00acf29920,0xdf4728071e0500fc,0x702df8724070602,0x7478b8b7]) (by decide +kernel)
def n41_d7_9 := decStates xRoots6 wBank 10 48 [0x700c112f403044bf,0x8098227e82e0897,0x74112bc13044bd0,0x60a0225f84e0897a,0x1015044fd060112f,0x78225f82a0897a0,0x485044bf0bc112fc,0x10225f800020227d,0x49044bf508112fc2,0x4380897e170225fa,0x3024112bc00044bf,0x761480c5d8000897,0x2c063ec03288063,0x47d8080580c7d806,0x240b018fb0300b01,0x31f6020f4031f60,0x403470063ec0c270,0x6806031f68e00c5d,0x63ec3500c063e51,0x920180c7d836018,0x3018fb01003018fb,0x7613006031f64080,0xc063ec1a00c063,0x4758000180c7d818,0x1003018fd0000301,0x31fa02006031f20,0x900c063e40900c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_9 : LevelN true n41_T 7 n41_d7_9 := n41_g7 (decHints n41_P 572 [0x1e34b009b4b32330,0x9b9bd0fd0f0066,0xa49cfbf1df1b1b66,0xd0f5d0f85744b44d,0xf111533115fc4b5,0xb5d0f1e05d0f54bd,0x32209b1e0555fc53,0xb006330004b4e063,0x6040001b061e0501,0xd0f0412501064762,0xdfdf1dfd0f0802df,0x9b1100330fc9bd02,0x500fc09bcf1df00,0x2e05d0f00e02df1e,0x506462704064b34b,0x2dfd0fd0f045210,0xdf40fc06bf1df209,0xd0f41744761df1c3,0x8f1df3bf470a02df,0x415302df87787447,0x2df47744774d0f5,0x2dfacfef1df01b1,0x3063304b32201b54,0xe05004b00604b06b,0x4065115200220021,0x6bf1df029927b77,0x500fc002df202df,0xb02df0500ff1df00,0x777a4c770fcacf05,0x7741140a2fa02442,0xac8f80facbcb2992,0x74a85612df848a,0x67645b8660612df4,0x9f06d47a45ba3c6,0x5ba4667685b46607,0xea85712df848a36f,0x27a244a111a48a82,0xf06004a8aa8a2992,0x5500122df0312d,0xcb1e0912df1e0cb0,0x8880712df040a4a0,0xc5884a802c2e02c5,0xc0cb812df2b3f002,0xf2a4a402c0cb0002,0x2df77bcf2c3f432d,0x8ccf212df412dfc2,0x661e055a4a402c58,0x6029921c771c4114,0x81c1c88dcf1c1c06,0xecb1e08821e06662,0xaaccf2aacbcb9cf0,0x20812df255000ccf,0xcb0b6f099220cb2,0x2c0]) (by decide +kernel)
def n41_d7_10 := decStates xRoots6 wBank 10 48 [0x18bb124a0018fb,0x3a031770e80c5d94,0x18c062ec33018bb4,0x317e02026031f2,0x18bb03028018fb0a,0x31760700c5d8500,0xbb01027018f9040,0x18926480c799b403,0x1f06c063ecc9018b,0xc7d8080d80c7d9,0x20241b018fb0301b,0x80317606036031f,0x2dc062ec02018bb1,0x20317604892031f6,0x54063e48d018b35a,0x317e4b80c598080,0x63ec0f018bb03c,0x31762380c5d8182e,0x3b010db018fb4780,0x1770f00c5d9b6031,0x300004018fb27c06,0x3e0317600008031d,0x1f4062fc1a018bf8,0x21300c7d8b603166,0x38063ec37018b302,0x2800c598181]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_10 : LevelN true n41_T 7 n41_d7_10 := n41_g7 (decHints n41_P 1232 [0xdcfbc8cbcb03c2df,0xdf8aa3c2df8a0a08,0x24114cbcb04404c2,0xbcb29922a2f132df,0xaa4a48b12df8dcfc,0x2200251154e0800a,0xa8aa000dcf1e0299,0x11408cb00440aa8a,0x2e4aa8a29922a724,0x1152e0c12df1e045,0x299092200f20025,0xa5e000f5500c12df,0x44077aaad2df8a0,0x2a2f132df2411477,0x12df8dcfcbcb2992,0x15118555858858e,0x5fc5515185fc583e,0xecf4774a4a41e0,0xecfa4a402c0cf0cb,0x200251150cb02200,0x1e02c0cf00cb2992,0xa01f2df8200202,0x7222dfcbcbbcf07,0xf299220040825115,0x42e0d1f28f00022d,0x7cbacbcb2cb42cb2,0x241140cbd22df01e,0xcb999cb22cb444cb,0xb8c0ecb212dfcb22,0x122dfcb0cb006cbc,0x4a40cb000cb1e050,0x251154e0700aaa,0xb4440dcf1e029922,0x41cb466243dfcb4c,0xbabcb8cb84cbacb4,0x3dfbe431f4cbcbac,0x8cb802fe46c3e424,0x1f4cb291dfcbabcb,0xcba5e4ab88ab1e43,0xb6cbcb4a84cb0aa4,0x4a34fa8afa3c624c,0x9f06d2a04a843dfa,0xc1dacbcb491df070,0xa2a22acb4cb4aaaa,0x88a4a42bfa8afa3c,0x2002511520020008,0x2c1e029909222c,0x53dfa66a26426240,0xf22df01e79c9c2d5,0xd264446241140bcf,0xf422df29951f9222,0xd63c522df3c6412d,0xb4cb83c322df11f2,0xcb000cb2e06a4c,0xb2002511520cb022,0x2cf00502990922c,0xa2f70c8f218b12df,0xb4e07a4cb4acb920,0x22cb200251152e0c,0x42e01e51e429909,0xfe0b40df6e01e52e,0xfc00c12df008580a,0x532df0050d12df00,0xdf2e4000fc001100,0x46c4454455544443,0xf922df558852e455,0x55445445531f451c,0x85a22df554554544,0x74b0f0a6a44b06e5,0x5cfa4a4b0f05cf47,0xf00fc0202512df00,0x251151e050c61d,0x81922df0a4a29922,0xf877a0a0aa0aacb7,0x778150df0404612d,0xdf09f2411488aa88,0x52e061e429922ce1,0xcb200251152e0cb5,0xcb8a4cbcb2990922,0x404aaa8cbcb8acb,0x9227a24114a0808a,0xcb4e06a4cb4acb29,0x922cb200251152e0,0xb3df8a0cb0aa2990,0x150df0404712df86,0x9f2411488aa88aa8,0xfa66429922ce1df0,0xcf62022df0cb422d,0xb5892cb77e22df2a,0x6060055a6640c,0x114bbbb6688681e6,0x1e62496922667766,0xcb81ecb66cbacbcb,0xcb2a72411cb144cb,0x32df7474299cb922,0x7474676749274744,0x7775e4543df2e492,0xb1e4cb8cb85b445b,0x431f5bcb691dfcba,0x45bab88ab1e45b44,0x445b5b445b1e45b4,0x70c8f218e12df05b,0x45643df2e4920a2f,0x55b555b777554454,0x91df032df51e4588,0x45455b45531f5b57,0xa1e55b555b5446e5,0x5b7cb781032df074,0x56e0401e51e01e40,0xafe012e01e]) (by decide +kernel)
def n41_d7_11 := decStates xRoots6 wBank 10 48 [0x4048063ec07018b3,0x34031760900c5d81,0x1140626c7d018bb0,0x64700c4d8f803136,0x2c2d018ab0640626,0x480c758000600c7,0xfa0245c018f9000,0x58067817e0609203,0x212fc12880bf52c7,0x61497e600fe14c,0x7074292bc130a4bf,0x7e0a0525d84e1497,0x2fc150a4bf060292,0x5f8121495e04852,0x28b734a222fc0c46,0x99007ac463f960b,0x41c3cc83200b7010,0x117e000385d80003,0x750000717cf302cd,0x1fa948fe02026349,0x50cc342dc0400c34,0x321a12e0202a1a1e,0x10ab2ec032acbb0,0x4483f8068916e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_11 : LevelN true n41_T 7 n41_d7_11 := n41_g7 (decHints n41_P 1174 [0x74e15445743df2e4,0x5145e11e458852e1,0xcb76cb8e147e1454,0xcbcb08fa492f62aa,0x42492fa2e7aac1da,0x71414a009f013fa2,0xa4740432df29927,0x2020002c202079f,0x9222c00b3f01515,0xcb0cb0a47406299,0x151500cb0500cb0,0xe01e42990922cbcb,0x1e11e01e92421e11,0x21e01e9722df91e2,0x2b1e01e41e21e99e,0xe91e2b1e02e9491e,0xe402fe91e0929922,0x11e02e9491e11e01,0xfe91e0929922e91e,0x9491e1411e01e402,0x91e1000532df002e,0xfe93e01e9822df2e,0x1e51e08cbcb806,0x2e01e50912dfae07,0x6604fe056e0a40df,0x663e27676764116a,0x1ecf0606266522df,0x261e26767466161e,0x1100a0843df86224,0x60ccf01e20004700,0x210026d322df0c3f,0x180110226d0002,0xa00a802e240070,0x2df5a0aa8f0a8040,0x99242202a2055a2,0x221ecb4cb466cba0,0xecbacbcb242242cb,0xca9b7632df024a00,0x701e51e0acbcb81,0xfe0732df2e01e56e,0xec1a445c1ec7ac0a,0x4b4b326625c4a5c4,0x6411417abf7118d3,0xb661e1b6b0b0b6b6,0x1b1b8d8d3b3b1b1,0x45541c3ba9b028a,0x66aa3322aa5c3b41,0x3baa3baaa777a3ba,0x3b2d0dfa3b033ba3,0x6668f6a71df64c5d,0xf042df61e7443b3b,0xb3b1b1b6664c142d,0xae32df14128b8b13,0x2df1403971dfa35c,0x3a5c0c5bd32dfaf3,0x322c8f6daa34b732,0xe3b337736dc8f3aa,0xf3baa3b0c3b3b661,0x86076782a677690d,0x5eb474100c4405b7,0xe545da3df85ad558,0x7404b005581e54b1,0xb0b6b2002511547,0x88585550002c6b,0x53b5553b55115533,0x66551b11563e541e,0xd42df5441e544555,0xf242dfe14df6a3df,0x3df166e93df5742d,0x77f1f711ac1dbf5e,0x442df466412b2b11,0xdff1ff1f542dff1f,0xf6c6c942df65f642,0x4ac0e6cb42dfa42d,0xfe42df044f1ff1f4,0xdf342dff14df7a3d,0xac2776c116700842,0xf4664299217712ac,0x6c6cac07facf1ff1,0xfac44ac0e6cfcfac,0xf565eb41472427f1,0x177115518555343d,0x52dff42df512b2b1,0x541e5152dfc50df0,0xe5252df5855c50df,0x3008581e5c50df42,0x554b5554b5511553,0x1154774300323325,0xeb06b0b0b6b20025,0xb1e05800ad51e0eb,0x2df11e544e5814b9,0xb52b00f117711555,0xe500f55552df52b2,0x55fc55552df55585,0xc1e5852df55652df,0x57e142e153e1555f,0xb1e11e4555852df5,0xde11e51e2b752df2,0xeb1e0a4a41e11e2b,0xeb02992200251150,0xeb1e0a4a40002c00,0x1150050eb00eb000,0x512990922eb20025,0xb115514774565551,0x6622e51b556512b2,0xa14427a722438a32,0x46b0b0b6b2772411,0x4a4a44484aa]) (by decide +kernel)
def n41_d7_12 := decStates xRoots6 wBank 10 48 [0x3010d32dc0334cb7,0x6069fa00006069d,0x3d40004c0d38c040,0x701a758080981a,0x34eb00010034eb00,0x8069d6000040,0x47e2dc0001c0d38c,0x716e000063f1e601,0x3b000041f8f30107,0x17e0d1445f8f6511,0x31fca65acbf33625,0x7ea68fe19c4c5fad,0x3f4448a0bf1fe272,0x6668165f81201816,0x1702cfb0cc0b2f,0x59fa02026059fa1,0x4fd0a00b2fc0904c,0x68fe0597e0484e05,0x6f1ac0b2dd6c02cb,0x880597e04840059,0x72340b2dd1f02cbf,0x80a8167eada0595,0x2cb70241502cfd0,0x5976078165f8d8,0x780b2fc6402cbb17,0x1b80597e1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_12 : LevelN true n41_T 7 n41_d7_12 := n41_g7 (decHints n41_P 950 [0x1551477456555151,0x14e54b556512b2b1,0x6556556555655515,0xb2b52b1161551677,0xf008051e02025512,0x7d7da52df5115019,0xf0019f02992d62df,0xdf0002cb52dfc52d,0xb2df64b9b02c5d52,0x13df50019f229f65,0xc50101e51e049e01,0xf000262df3e01e56,0x10062df5c5c162d,0x2df0213df52e01ae,0x2e2df1e2df000ed,0xc000fc001155331e,0x20200262df0bc0f,0xfc62dfa52df8051e,0x52df07d862df952d,0xf299200511516c5f,0xd1f20f362df0462d,0x20d1f520f007d1e0,0xd20f8cec2e8c428c,0x40952dfe62df07d7,0x662df23c562df411,0x52df762df228c999,0xf8c7d20f7d562dfb,0x8c8c20f062df8c85,0x3cec2e3c423c220f,0x2df072df07d7d20f,0xdd8c562df41140a5,0xdfa62df29961f922,0xd562df7d7d20fc52,0xdf20f162df3c95fd,0xc9c962df20f9c362,0x805002020020fdd3,0x2dfa62df00019f00,0x2df500019f00fc76,0xdf511500462df026,0x22fc952df7d7df62,0xe10fc5172df29909,0xf172df51e1411ec9,0xdf20f46c6c45d52d,0x1e120f20f7d7d962,0x56c45372df85154f,0x151120fce120f57d,0x2b115514774562e5,0x1512e500f556512b,0x71c155156551c1e5,0xc1c556512b2b11c7,0x155500f1c1e500f1,0x655655655562e515,0xb2b52b1161551677,0x565561e51511e512,0x1551556565566655,0x512b2b52b1166776,0xba3df84b84b88566,0x2df84b4baa3df84b,0x85b87ac3dfeb5857,0x4b03878135c2df84,0x25115477404b000,0x40002c6b0b0b6b20,0x88eb45b4784530c4,0x2778114b7177184b,0x84b6b0b0b6b24beb,0xa3b703b3c48772df,0xf4337604b85b8784,0x4530c43374735c2d,0x2d2df74eb45b478b,0x78b04b8b84c72df,0x590df03b4704b4b3,0xe63683a4703b4227,0x686233226a2ab112,0x680664116a6683e,0x645e64299226a266,0x4045b478433703b4,0x3455666190df4707,0x33606793df066368,0x6a2664646643e6bb,0x2332ab1166636832,0xf72df8586886a4e6,0x40c082df00cab1eb,0xaad93df8a041144,0xa44a429922aa24a0,0x820704b4aaa4a444,0xa00aa00aa044473b,0x4ae3f4aaa448a66a,0xcca3df83b83b4477,0x3b8b8b6687b77661,0x74b3064b083b448,0x470780473b6]) (by decide +kernel)
def n41_d7_13 := decStates xRoots6 wBank 10 48 [0x70680b2fc5002cb7,0x7e210165f85a0597,0x2fc2c02cbf46c0b2,0x64f88a0593e31016,0x2c9f2380b27c7c02,0x595e0c8164fadc0,0x40b2ec6f02cbb0b4,0x40165d8740597612,0x3e02cbd0200b2ac0,0x2de5317e0194c5f8,0x22ed4e1fc04298bf,0x423f81f1497e0013,0x1e8fd010131e8fd5,0x43f8088317e0202a,0x7c0344cbb53c7f41,0x5f8504e17e0d27e5,0xaf00c922bd70270,0x24565dc543f80849,0x2f2ec00038af3ec0,0x17e00006509f6001,0x12ec1a284bf364a1,0x623f9aab897e4094,0x3e8b0bd5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_13 : LevelN true n41_T 7 n41_d7_13 := n41_g7 (decHints n41_P 1036 [0xdf0455449b388344,0xf449b4133105cbc3,0xf30745c44484b80d,0x67d3df045b47c60d,0x3df4786073d3df20,0x73b0746178b218d,0x5b475cab1175c147,0x475c075d3df05c04,0xdf2411449b388344,0x9b440b0b4260fec3,0x460f44484a72df44,0xf942b2b666368366,0x1e6bb0b0b696fc3d,0x836646644667bb5b,0x960d3df941166636,0x644675b1e610b0b1,0x116663683666bb46,0x5b1e620b0b226a24,0x4df85c3444664467,0x41118b449b338802,0xb0b495c1d3df944,0x72df449b48f72df4,0xf448082df48b484b,0x36836648b45c44e3,0x36069d3df0855666,0x668bbbb8886e6bb3,0x8f0e3df83b83b448,0x484487b3b8663b8d,0x8bc883b787784448,0x4df4f3df4d00448,0x4d4d9f3df9b4d4d5,0xb8b773b3b21f7b66,0xb447c4e3fe72df48,0x4df6f3dffb44faf7,0xcf3dfaf3df0efb60,0x1e3b1b7b7766fbfb,0xeccc114466448b8b,0xc8d1eeccc704dfac,0xba9febacace3fece,0xc8ace3f75f7b66e,0xca8b48ba43b3b0c8,0x4cd447b7ba77ec77,0xccc444741df7bcd4,0xeccc41cc18b48cc0,0xd44ccececcce04df,0xc8b8be3f48ebeb8c,0xebc51dfeb972df47,0xbe3f4cd63f447bcd,0x44cd0c80c847c8b8,0x7b447c8b48bec4cd,0xd841df447bcd47b4,0x2ab11666064b066c,0x66eb3b6e6299226a,0x492034b034b2330a,0x2411437733773433,0xdf86b0b0b6b24d4b,0x8aa888c80df88182,0x72df8a3df04484d8,0x17712acac2711707,0x4f7bf1ff1f442992,0xf1f7b44ac6c8b8b9,0x323324b74b404b,0xb6b3003511547743,0xfb00ba0df006b0b0,0x82df382df85a3f00,0x23320fc582df2eb4,0x2002511547743003,0xfc582df06b0b0b6b,0x71388343341e0500,0xb2761dfeb2711717,0xf2e8ebeb86b0b0b6,0x5561e5478b78682d,0x56512b2b11551511,0x7d7f5b9b745551b5,0x3b373b39b704b430,0x7d40eb4e02023b73,0xeb02992511547d,0xeb000eb2e020202c,0x1547d7d40050eb00,0x342242990922eb51,0x2eb7117177134b4b,0x6b0b0b6b2acebeb2,0x1e0a4cb4acac1eeb,0x50050cb00cb000cb,0x2990922cb2002511,0x2df65b0ff2df1c1c,0x267b241161c66678,0x2df1e62269996266,0xf7666cb66952df88,0x4bac3df9b9b6e92d,0x8663b847b49ba41c,0x84b8dd3dfba3df9b,0x406000603632df9b,0xb0b6b20025115477,0x63b664b0002c6b0,0x3b29922002511500,0x1e06004b3b03b]) (by decide +kernel)
def n41_d7_14 := decStates xRoots6 wBank 10 48 [0xd203ec038b4bb,0x626597eb92405b80,0x1fc7632cbd32c7f1,0x49095e3da425fc5c,0x30e4fb4707f06,0x1c97e0001c1c9f60,0x47f000020e4fb008,0x6c5e3f8001c9761c,0x5c033ecc600cb,0x67c800070067d8,0x30803b00cfe00035,0x280197600076019f,0xcfe0002400cfb3,0x400020019f60a03c,0x1000cfa040032f,0x3f8065f13c0197a0,0x1400cfe150032f8,0x19fa00028019f610,0x3b354032fc090500,0x140c0067ba28019,0x100cbf0001800cfb,0x680197e358065b8e,0xcbf0242000ced2,0x4019f6010065f836,0xcfa008032f80000,0x40]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_14 : LevelN true n41_T 7 n41_d7_14 := n41_g7 (decHints n41_P 760 [0x2511509b1e0a4a4,0x2c009b0299220,0x53d0fa2df6b2df51,0xda3df588b8b58554,0x4b035554b2b2b55,0x25115477404b002c,0x2c04b6b0b0b6b200,0x51158baa8b04b4e0,0x2c004b029922002,0x11155477454b552e,0x4b6b0b0b6b255258,0x8b41c5c3df2e54b5,0x2c0b3df9b4e03b04,0x422a77a28a8a02c0,0xb0b6b277244a111a,0x66d92df71ea8a6b0,0xdfef2df66f82df1c,0x662d75d3b82df292,0x753df5d06e0f4b1c,0xd82df603fc82df66,0x444b2224b4663b4b,0x66b0b0b6b2442411,0xfbcf1c7cf4b3b4b6,0x47b24114665db82d,0xdf6629921cf82df2,0x1e1df192df82fe82,0xcf1c1ca52df092df,0x5547745ab550e1cb,0xb0b6b25525ab222,0x1e81e32e5ab54b6b,0x39b1b61e3d61df9b,0xb76774112df392df,0x492dfe92df0c2df9,0xc2dfef2df766771c,0xb92df592dfd92df1,0x6000665500e23df0,0x605063e0eb2df1e0,0xc05d3b1c9b806605,0x50cb004aa4692df2,0xcb00029922002511,0xc000b2df50002c00,0x792df62c05d1c802,0x77661b3ba5fb60df,0x1c9b3b1e1b333b9b,0xdf665dc92df212df,0x92df0077e61df523,0x2dfb60df892df1c7,0x52df992df2e1dfa9,0xe30e1c212df1c1cb,0x303b9b0855886681,0xdfb92df31b3b9b5e,0x4b204b326b23312,0x46b431e0304b3222,0x384b388484b484b3,0xc33df808e92df84b,0x69b70704f92df1c,0x63230f92df06681b,0x25115060046643,0x2e02c00600029922,0xf4101050a2df0ab1,0xa2df01b2df06b2d,0x60051152c34b3230,0x602992200246640,0x234b4131352e02c0,0xb099220625500233,0xc00603bf92df1e03,0x734b034b4a343a02,0x2df1c632c0362d73,0x70701cd9fe60df69,0x2df1c602c06753df,0x31a2dfd4fe60df79,0xf2a2df771c663737,0x2df1c3663c6f973d,0x92df1c24fe60df69,0x4a2df3e1df8a2df4,0x6607070412df1c1c,0xa2df771c57fe73df,0x60df1c792df06603,0xdf1cf8f9a2df23fe,0x2dfc52df7a2df592,0x2df1c1c6a2df1c5a,0xe1c41]) (by decide +kernel)
def n41_d7_15 := decStates xRoots6 wBank 10 48 [0x723c032eca500cbf,0x3d8067d8d80196,0x2c0033de3000cbb0,0x65b800580067d814,0x6c00138033ee3100,0x110067d800020067,0x32ec8400cbb000,0x38065b8b60196e6b,0x700cb78c8032dc3,0x240197e7c8065f8,0x7540032fcf100cbf,0x7e1d0065f84a0197,0x2fc3f00cbf108032,0x65f9f40197e16006,0xcaf020032fd5100,0x196f198065b8100,0x32dc9100cb78d0,0x28065d9ae019763a,0x1500cbb2a0032ee3,0x46c01976590065da,0x700cf30000700cfb,0x67d9b0019760000,0xc00cfb0001a0,0x60197a05000019d6,0xb500cbd03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_15 : LevelN true n41_T 7 n41_d7_15 := n41_g7 (decHints n41_P 1044 [0x40032c34bab13135,0x922002511504b4aa,0x51154e02c004b029,0x299220024aa404b,0xdf4b4b72e02c004b,0x51154aa404b002a2,0x2c004b029922002,0xd8ba2df05ab1ad2e,0x2df2c002b2df5413,0x24aa4511504b00ba,0xe02c004b02992200,0x2df1c01cf82df762,0xdfcd3df402c1e03a,0x9b2df4a2df414772,0xa4029f00503b2df0,0xf02992200251154a,0x65500080002c0029,0x2b11551511546645,0x4e5651b58556512b,0xbab48b8447746688,0x886685b445bab3b9,0x65581c83b8881b1b,0xb54beb5488447746,0x884b3b856655b555,0x44774668881c84b8,0xb445bab4bebab488,0x5581c84b84b86685,0x10ceb14884477466,0x8ebeb8566512b2b1,0x3df78881c5880c88,0x1c34b4b240a4baaa,0xdf01c34b040a1d70,0x8364b2700e4b4dd3,0xb4b21054b54532c0,0xb4b44d32cfa2df34,0x9b32c580834b9b79,0x9b083b1b9b09b29b,0x4b460b2df3b10521,0x54132c08361c070,0xdf432c1b2df34b01,0x81b09b0729b9b572,0x1412b2df501259b0,0x80cab4b9bab10ceb,0x32c8bc083b2df34b,0x11eb44cccc48eb55,0xb2b1ab0cebab4481,0x8ebeb8eb858eb512,0xbc853b2df5580c88,0x8b778b56558dcf88,0x6512b2b115515115,0xaa8b04b002e54b55,0xb02992200251158b,0xbaa8b04b4e02c004,0x4b02992200251158,0x58b668b064e02c00,0xc006029922002511,0x51158b778b064e02,0x2c006029922002,0x51c774b061e051c0,0xc006029922002511,0x51151c774b064e02,0xe02c006029922002,0x251159b773b064,0x2c1b1c006029922,0x251151c771c064e,0x2c1c1c0060299220,0xc060002c0051c000,0x992200251159b771,0xeb0002c9b1c00602,0x44342df3f3df4005,0xdf0cb2df5a2df411,0x55d52dfda2df03b2,0x14242df4e3df4665,0x11c771c147f6e3df,0x1c1a2df566512b2b,0x7f260df1c1c6a2df,0xbb2dff42dfab2df6,0x5d52dfca2df5e1df,0x4511506001c1c885,0xc006029922002477,0xdf2b5f1e05580002,0x2c06002c06db2,0xc5ba2df111555e6f,0x51b3dfcccc092df6,0x2df05e6f02992511,0xf992df7a2df50a,0xb2df1e05da2df005,0xb0334b0055500f53,0x14df4b0c4bb0f4b6,0x3b4b0334b004b4b9,0x155512df4b2df1b6,0x58b4beb8b6b13553,0xb2b11551ad54b115,0x2e54b533512]) (by decide +kernel)
def n41_d7_16 := decStates xRoots6 wBank 10 48 [0x511c032f47600cbd,0x123d8067e9700197,0xcbd024d900ced0,0x60197a5b0065e87c,0x10033f4dc00cbd28,0x7c814020067e8ba0,0x48100cfd0000400c,0x18065e8de0197a04,0x1a00cfd5d0032f57,0x67e85a0197a048,0x50241a00ced00009,0x48067c85a0195,0x1a8032f8cc00cbe0,0x23f9403f800a9176,0x4cbf8e07f8dc7f47,0x19976050665b8001,0x4332f4040ccbd000,0x7c723f8083c17a04,0x2c4bb8ec7f8e87,0x1f60102e5dc783f8,0x3068172fc0001017,0x602e7d8240b97,0xf8172f40f05cbd0,0x4d8fe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_16 : LevelN true n41_T 7 n41_d7_16 := n41_g7 (decHints n41_P 1176 [0x58baa8b220006200,0xc006029922002511,0x4b6b733788003302,0xb8334b88aa884b77,0x12df1cde1df4b3b4,0x9922557722062006,0xb009b003302c0060,0xb064e02c00332204,0x992200251159b664,0x8003302c1b000602,0xbbb4468666b63366,0x5334558681e6336b,0x84b533855484b46b,0xb23320086b2df84b,0x2c033099204b2556,0xd2cb582df6200330,0xd21e03bbe6f9b4ba,0xbf1df2e61e0663d3,0x51e6cb6619fe6f66,0x855484b444864445,0xb2df84b3b886683b,0x440088bc884b8889,0xc006099225522062,0x1e20625500330002,0x200330002c006099,0x32c36812dfdb2df0,0x3309b03b9b05533,0xb2df06031b0601b6,0xe30551e0912df08e,0x3b8a2df424df4b23,0x9b4b0032c50cccf,0x9b4b333b4b00333e,0x9b08855888668333,0xb6065581e63e303b,0xdf6065581e31b301,0x5501e30bd1df8fb2,0x20db2df255005e30,0x9524df192df22062,0xdf9a2df00601bf09,0x5bb2df0502ca92,0xb44668802c00ccf0,0xdf81b1b81b833bbb,0x1b0331e2060080c2,0x251152e063e02c,0xc006029921c771c2,0x51c052e02c2df1c1,0x4077066366301c80,0xb0b0b6b24b9b2411,0xdf84b6681b1b8666,0x722a3863366384c2,0xb0b6b2772411427a,0x31131ea8a8aa86b0,0x6b25525115477456,0xe5651b58566b0b0b,0x2511547740632234,0x2c066b0b0b6b200,0x29b777c2df47743e,0x54bc456c9bac2df9,0x2000dc2df000300f,0xdc2df0990900f552,0x2df0bc2e000f5500,0xc2df1e05505400cc,0xc2df200251152e0e,0x9092200fea3df778,0xc2df5500ec2df029,0xdf052e000f9c2dfb,0xe3000f4056c00cc2,0xf9b39b883e39b882,0xdf552dfeb39bcf1d,0x3ebdc2dfc12dfec2,0x1e30c0009b022553,0x50c30c009b00c055,0x39b3e39b883e33e0,0xdf1df9b88382df9b,0xf0d2df652dfeb39b,0x33113ebfc2dfd12d,0xb255251154774355,0xe59b5859b6b0b0b6,0x774330009b332234,0xb6b6b2c200251154,0x2e02c09b6b0b0b00,0x47740632231e05eb,0x6b0b0b6b20025115,0xc200251158e02c06,0xb1c1c0029921c771,0x2307b4051c050007,0x251154774300332,0x61e02c6b0b0b6b20,0xf9c9c772d662d060,0x1f2d4433772d763d,0x4d2df492df3d2df9,0xa33df6411df2dd3f,0x75d2df33d2df7674,0xbcb35b47a69b405b,0x4df4f3df0e1d77c,0x1d1d5f3df9b1d1d5,0x377f1d4425f2d2df,0x4d2df9a3df664773,0x74b774b3b4b05b74,0xb004ba14df0c4b00,0x2df74b74b3b4b3b3,0x723b664bb0f6d,0x2992200251150022,0x21e07004b3b03b3b,0x7a6f7334c3773266,0xb0b6b21b6241143,0x611dffd872df4c6b,0x4c8d2df3b3b]) (by decide +kernel)
def n41_d7_17 := decStates xRoots6 wBank 10 48 [0x418cbb8f47f3d07f,0x123197a100c65f82,0x530fb8fc7f8f87f0,0x600020099f60001c,0x6c0204cbf1c4132d,0x5b8265e800010267,0x40f04cbd048132fc,0x8099fa238265e,0x132f400010133e40,0x4803f85a0995a3e8,0x7011762f4185d4b7,0x5e1b83a5b8b60e96,0x2bc25074af0681d2,0x23f88e0e97a1d03a,0x7d081fc3a420bf90,0x48fe1fa125fc843,0xaf050282fe431fd,0x417ebb8505f84014,0x3b0000c0a0fb0002,0xfe048505e800141,0x5038bd021782bd78,0x1c7d8001a81c7c86,0x240]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_17 : LevelN true n41_T 7 n41_d7_17 := n41_g7 (decHints n41_P 1199 [0xb241145775663663,0xb8666b0b0b6b24b9,0x89d2df84b81b1b81,0x5115477406322388,0x2c066b0b0b6b2002,0x773b9b44771e62e0,0x83b81b668bd2df66,0xab333b8784b34b82,0xb332277224b4b2ab,0xe12df6d3b4b661e3,0x733a377336638877,0xb0b6b2772411437a,0x336632ea88aa86b0,0x24119b1443773377,0xb6b6b9b2971df9b,0x49b9b489b6b0b0b4,0x8f14bc45c4480c48,0x6f52df4550203dfd,0xdf10418ce13df545,0x58b011e5062dfcd2,0xf330030dd2df31e0,0x6543e0101000ed2d,0xd2df3114034b79c5,0xf79c3cc63df5654f,0xdf0e2df011403e2d,0xe31511855589c162,0x55151833b5558883,0x545471d33005533b,0x5114b54b1405c34b,0xb53b3300550054b1,0x3b81e01e51514b54,0x83388aa887717117,0xe1df4b14b1884b3b,0xd2df58188bc885ce,0x5553d34b58bc83bf,0x1e053d550015113d,0x5fccd2df0e2df53d,0xdf05505fc551513d,0x54b5fc850053d262,0x3b553b0015114b00,0x5114b005554b00,0x503335e58554b4b5,0x5501e5851e83e305,0xe501e51e3a90df30,0x228e30055001e301,0xb200251154774063,0x852e02c066b0b0b6,0x15611581e1541165,0x1e31511655561e15,0xab55565511775655,0x4ab777ab48ab3b66,0x4abab8c3dfabab44,0xbaba85b445babab4,0x5650eab8abab8ab3,0xfab554457771e53b,0x3b5a83e54455bd3d,0xc339b4e03b04e5ab,0x8b50443e02c3302,0x330004b0e3b8800,0x483b483b6604b580,0x3b223b1e80e8b3b4,0x7a77aa73ba88c338,0xa3b2ead93df81ea7,0x24ba8221ea4baa3b,0x7344a111a422a77a,0x3ba3ba6b0b0b6b37,0xf884b3b36848c1ea,0x24b484b266286e2d,0xb6b364341144822,0x2df84b84b3b86b0b,0x5547745ab255286e,0xb0b6b35535ab222,0x8663464e5ab5ab6b,0x663b224b84b7e2df,0x34434114482224b4,0x4b3b3b666b0b0b6b,0xab522587e2df84b8,0x5535ab2225547745,0xb3b554b6b0b0b6b3,0xe2df064736042e5a,0xf061e01b00622009,0x646370402c1b9e2d,0x1bae2df877847740,0xc5bf06002c5ebecf,0x2002511506022002,0xf00629928777e2df,0x2c8e2dfbe2df5b,0xc00ecf05ce2df050,0xb3063304b3553302,0xb2e02c00603b0336,0x1e5222555ab3b66a,0x6b35545ab35ab222,0x55ab3b854b6b0b0b,0xb0cabebabae5ab3b,0x11ab4555111ab48a,0x80c12b2b15544ab1,0xab8ab0cab0cab0c8,0x3eab5ab55ab5ab58,0x770603355006603b,0x6661e0803df3e0,0xf1e062e0556605d0,0x6661e077000a03d,0xdff23df606605605,0xbf2df70303df66c2,0x5b0]) (by decide +kernel)
def n41_d7_18 := decStates xRoots6 wBank 10 48 [0x4038bb0003d038fb,0x1c5d8000c01c7d82,0x3ec001c00e3ec020,0x201c7d800a981c,0x140e3ec25038bf00,0x758000601c7d8001,0x404038bd02800038,0x481c5e8000201c7c,0x222dc000240e3e40,0x2463f8089117a0c2,0x61dc00198bb1987f,0x6a5fc883f9f63f8d,0x1fc0001c353cc120,0x65dc8c3fc8a3dac4,0x6cfb0483b2ec020e,0x3f8086a176000121,0x41e2dc12090bf58c,0x448e5784a6117e1b,0x103ec0009c103ec0,0xc0207d801240,0x2040bb00154040fb,0x207d8000a8207d80,0x3a040fb000530,0x81b600012081f6,0xa000103ac7900]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_18 : LevelN true n41_T 7 n41_d7_18 := n41_g7 (decHints n41_P 1239 [0xf7007782dfb82df6,0x60ee2dfde2dffe2d,0x660771e47766060,0xf483b83b668103df,0x3df144982df893d,0x600f2df0403df06,0x77de2df666f2df06,0x660772d763df9c9c,0x671f2f2df8103df0,0x6592df9f2df7f2df,0x1df3f2df05f8f2df,0xf4f2df8cf5f2df71,0x2df65d6292df362d,0x5cf2df07af2df6f,0xbc54105b70dd1df,0x1c933df6df2df5b0,0xff2df07f2df00767,0x8008074b341e05b7,0xf07903df024005b5,0x67e2df05b085003d,0x3df068f2df4a3df6,0xa93df092df05b710,0x1555cc733df882df,0x5115006c5df2df11,0x50f2df5703df2992,0xcc0005d1fec4f2df,0x555ec5ec1e05ec50,0x3388067677664b66,0x66ef1df67672e600,0x766fe2df66022df6,0xf2df663e03d3d767,0xf667676ff1df2e69,0x22df66462df703d,0x304b355003b4b666,0x63b03b3b336b3073,0xf192df1e071e04b0,0x7220903df255833d,0xf066a1df09900220,0x56d050d1f6d5f2d,0x500d1f0070006d00,0xab01e15411650ab0,0x554b1e15153b3e05,0xb0033305315114b5,0x554b551514b54b53,0x330009b332231e05,0x6b9b300351154774,0xb009b6b0b0b00b6b,0xc2df1e05eb2e09b9,0x302220330035c667,0xb6b5c30035115154,0xf03df6b0b0b00b6,0x556c544e0d1f5c4,0x6c1e05c668c2df1e,0x24040220511515,0xf0013df29909225c,0xdf054e0d1f5cd03d,0x5c40556c6c500e03,0x2e01e50001001e50,0xcbc4000213df3e01,0xdf0bc02fe012e04b,0x23a4b342249e0113,0x6b3773411422a77a,0xa8a1dfa3ba6b0b0b,0x33223aaa0c3ba0af,0xb300351154774300,0x72e09b9b06b0b0b6,0x3a7d3df793dfac1d,0xdf5bfc3dfa33d3df,0x14df81e56506ac0,0x155be3df5516c455,0xb51993df65777551,0x656551152bae3df2,0x5661e58556585566,0x5115477430032332,0x6b0b0b6b3300063,0xbcb83e05001b061b,0xe5ae08001e51e0ac,0x370afe0c40df2e01,0x1163367763377373,0xb0b0b6b263d3df24,0x78668bbbb8884e66,0x3df9c66653df7727,0x92df666467766686,0xcbca3df776696f66,0x604df6f3dfcb1dcb,0xcbcf3df7f3df0ecb,0x124df77cbcb443e,0xb42906ef3df026cf,0xb00cb000cb1e0a4c,0x2cb200251150050c,0xa34ba32772299092,0x6b2772411427a722,0x3b1ba66a1b6b0b0b,0x18b2a8d3df7cbaaa,0x55565165b0d3df8b,0x65777558555224df,0xe544559c3dfab554,0x5565655665b55542,0xf67b02d400724df5,0xbc60dfeb6c60dff9,0x4dfebab5ebab0bfb,0xab111ab485abab62,0xabab44ab111ab444,0xebeb11ab2b42bab1,0x5fababebababebab,0x60df01c7eabebab3,0x61c7c0f0601c61c3,0xdf8cf13df12b168d,0xc60dfab49c661613,0x53df77277713df8c,0x677666863df9c668,0x66b8f6792df666cb,0xfa3df0562df913df,0xf223df9c2df61006,0x3df5bd13df8c023d,0xf2b3df853df066a1,0x863df2661c76493d,0xfcbcb8c767bbf3df,0x6ef3df026cf0824d,0x61df699fa92df290,0x2b2b6062b3df077e,0x25b5b7696bf3df94,0x7776ca1df6892df6,0xb77662df123df75b,0xdf3b3df0cccc777c,0x4713df1118c40882,0x2ab11abec913df6c,0x3df228c92b9123df,0xdf8c613df992df42,0xdfd5f8ccceccc913,0xeec1e8cecec8ca13,0x8c8c1]) (by decide +kernel)
def n41_d7_19 := decStates xRoots6 wBank 10 48 [0x4040fa00004040fa,0x7f248ee4e8de0001,0x42c7b000872ec871,0x7258fe4f0fb250fe,0x7e4e1fe4d1fe4c1f,0x2797e001a05d9a03,0x10c3ec02430bf1fe,0x39f60104e5f80001,0x73048272fc000082,0x1e1397a0000e139,0x10273e44709cbd,0x7e0007a5d87a3f80,0x2f4041fcbe0507f2,0x5f8a92817e022f2,0x50be000542ec2015,0x7d81210028778082,0x20050fe0b820050,0x217e060400a1dc02,0x142fc0f050bf47c1,0x285f9b80a17e1f0,0x7050b316c142cc1a,0x120a1f6038285986,0xf8142f4000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_19 : LevelN true n41_T 7 n41_d7_19 := n41_g7 (decHints n41_P 1222 [0xf61c1e6007700660,0x6bbbb66cd2df223d,0x423df667676002df,0x2662666cb66762df,0xc8c8e2df2e622772,0x676bbbb6cb68c668,0x3df03b3b01e21e67,0x1e21e1623df6641,0x21b1e21e11e601b6,0x21e11e210103b060,0x1466453b3b51e15e,0x11b5e11e651b655e,0x388317705fe14565,0x4115c166442226c4,0x65c46b0b0b6b2442,0xc46c446c444848c6,0x60982df5c0177148,0x4447b226c4115c16,0x5ca23df662992442,0x3df8c6c6c8c87f8c,0x445c46c6c46c6cb2,0x8b6863b666775c5c,0x8f6cf3dfd23df646,0xb685b6bb5bc23df6,0xb5b61b61b68b6461,0xb848b8b45b1bbb67,0x8b48b45b445b3b83,0x72275b445b5b445b,0x41162267762364b3,0xb4e66b0b0b6b2772,0x55886681e3a66eb3,0x5581e61e303b9b08,0x65581e31b301b606,0xe30122df8e23df60,0x337733776e305501,0xb6b23b9b24114377,0x83b81b1b8666b0b0,0x223b43883277285d,0xb0b6b36434114482,0x488c83b83b3b86b0,0x222033300063466,0xb0b0b6b200251153,0x332231e06000e3b6,0x351154774330006,0xc1b0066b0b0b6b30,0x330033b774b2e02,0xb6b3003511530222,0xe03b3b800066b0b0,0x251151e05d771c4,0x33df000629920020,0x55d052e0133df5d0,0x1c4bdd43ba705d80,0xf1c1c63c0f0362d7,0x233df60c0f06033d,0x31b0362d71c4b373,0x6033df71c1c0706,0x31d7333df60360df,0x505d33bdc0dfa33b,0xd77515514585551c,0x333df555612b2b15,0x1e5855585360df5d,0x503b03b04b055d8,0x77664b82e03b331e,0xec0df83b3388aa88,0x606085dfe1df3b88,0x6661e06050e23df,0x4b4b066056050600,0x41143773367773b3,0xb66b0b0b6b34c3b3,0xd3b533df9d3b64b4,0xf222df5d7e1df3b9,0x14067775d01cb82d,0x770293fdf3df241,0x6d92df933df62992,0x633df9d433df5d5d,0xf8e1df833df9d97f,0x2df5d5d862df733d,0x33dd4727240e5d22,0x50020224b224b000,0xdf53b1e51e38858,0x5d4c4c5553b1e5c9,0x5d23b24c422d23b4,0xdf241140770442d4,0xf29920770293fdf3,0xd7b5d5de92dfa33d,0x5d5d8b8b9d1af7b9,0xb444b888335d7b44,0xdf068a33df887b84,0x6b33df6876476f92,0x63b663c3c2e63c66,0x4704702e6eb9e2df,0x4b60473b62044b0,0x4470460473b60463,0x7745b478c33df630,0xed3df64646464647,0x6468685bbb65b644,0x4bb61b5b61b61b64,0xe45b445b1e81e45b,0x7775b445b5b445b1,0x4fd3df6464646464,0x46468685bbb65b64,0x31f5b6c4f6b33df6,0x445b1e81e45b4bb6,0xb445b5b445b1e45b,0x6461416464647775,0x85bbb65b6447e3df,0x5b666f63c6464686,0xb1e81e45b4bb631f,0x5b5b445b3e45b445,0x664783b046085b44,0x3c62611ab6604b60,0x3c66eb3b6e629922]) (by decide +kernel)
def n41_d7_20 := decStates xRoots6 wBank 10 48 [0x30090d2fc20464bf,0x40c17e00004869f,0x60f700002060fb0,0x6000080c1f605008,0xc12060bf358182c,0x38e25f814000307,0x57a2d0bf010712fd,0x788e1017e021685f,0x372d8202fc64080b,0x15e1b8405b8b6101,0x2bc1a080af04820,0x120d977288fe1f84,0x27c1b2fc5c06cbb1,0x6060365f8080d97e,0x6c2606cbb0241b2f,0x5f0000d976170365,0x7f094582fc0c06c,0x58002217f290fe2c,0x7f030442f800110b,0x45f8106195e618,0x22ec00054023ec15,0x45d8120117e1100,0x8fb01c022cc070,0x12]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_20 : LevelN true n41_T 7 n41_d7_20 := n41_g7 (decHints n41_P 1068 [0x2d7f1f1687262872,0x1f19c4ab66ab3c2d,0xb66a23df3cd63dff,0x2d717149cd33df4a,0x49c2b16113cc53df,0xa23df73ce63df171,0x3b509ce33df2b161,0xdf53d0043df2b161,0x43df2b1613d0eb3,0x657e146645445111,0xe14565145e11e658,0x15cd6f14141d704f,0x6c6c405480511141,0x191116c1b23df6c4,0xdf50a2df043df519,0xf5e1613df5c5ce33,0xc6e10f2df55c51b2,0xfc34b04e17bf5e16,0xed2dffc04b3dd2df,0x2aa2b154b334b592,0x84b23ba87313df28,0x4682623b41c824b3,0xab48ab3bab1bab26,0xb6648bab444ab777,0xab6abab6a1b5b445,0x73e5fb52eab3b35f,0x3df3e545ab544577,0xa5ab2e5ab5556ab3,0x2acbcba66a777afb,0xa3b2d2dfac5fa2aa,0xdf3b2e09b0acbaac,0xc02c0002c229bc33,0xb63c8b8b463c6663,0xc3b62d6662266bbb,0x2a77a23a838a2e63,0xb0b0b6b277241142,0x6cb21e4aaa882ea6,0xcb3c2df0ecbacb44,0xcbcbacb4cb243df4,0xbaaa00acb00aa044,0x3df4aaa4481eacbc,0xcb084cb831ea4a44,0xfad2fcbcb3c224a4,0x74b022a34a4cb6a7,0x7722e4a843dfa4f0,0xcbad2df0ecbacb44,0xcbcbacb4cb543df4,0xbcba7700acb03344,0x4a643df4a4481eac,0x41140a6b3df044aa,0x222a77cb226777a2,0x4faacbcba6aa6299,0xb8b1f2dfaa843dfe,0xcbaa44a4743dfa48,0xb4aaaac1da3ca22a,0xb64059fad2facb4c,0x43df2d88fd43df07,0x1df2dc70df943dfb,0x3df434b634c88fa3,0x2442411442d222a4,0xb0b0b55f0b6b6b2d,0x3b2af2d76fc43df6,0x43553552db43df3b,0xb6bab25525225477,0xe5ab556b0b0b50b6,0xf88929b772d47742,0x20032c5889be43d,0x7b43df2002511520,0x29909222c823df7,0x2c813dff43df1e,0x2202c805053df050,0x2c9b088003302c00,0x22ab43ab4b3acab0,0xab444ab262244ab2,0xb0b0bab0b6b6bab2,0x1eab0c35f1eabeb6,0xab111ab45ab0c54c,0xeab411ab144ab44,0x72df2d142bab2b11,0x5f1eabebc70dfab9,0x638eab0cc70dfab3,0x2df631030c37c2df,0xcd53df2d7173dfac,0xc2df609c5bb53df3,0xbc2df6010b93df08,0x3df73cf63df273df,0x9c453df5bb63dfd0,0x44113c19c6111677,0x64a2df573df81f2d,0xe3c9c69ca73df9c,0x3c9c9ce53df3af2d,0xc0e9c073df3c9c77,0x320460224b39c3c3,0x22dfc6f6b9f8a2df,0xc169c61116772d73,0x673df22fdd446113,0x69cd73df9c65a2df,0xff4fdd3c3c63c69c,0x779c3c3c9c9c663d,0xc3c1e9c073df3c9c,0x9c3c5b962df3c9c9,0xd82df6233df7775b,0xe3df63c613c169c6,0xbb6253df5b648bf7,0x773df6333df5bf0f,0xdf69c66a2df1a2df,0x3c6542df442dfb73,0x8b1df5b1dfc73df6,0x5baafbb6353df5b6,0x3c9c052df063df9c,0xdf5b3c9e1df163df,0x63df9c5b131df363,0xb962df3c9c563df2,0x3cdd5b5b9c463df5,0x92046082192df05b,0xdf57f6ab1df9a2df,0x2d7322df163df5f2]) (by decide +kernel)
def n41_d7_21 := decStates xRoots6 wBank 10 48 [0x4008be02800008eb,0x45f000020047d00,0x2fc00030023e80c0,0x62f8085297ebd94a,0x7c6817c0019c9b19,0x249760016e5d8642,0x400428bb4287f000,0x1985d9883fca63f,0x234b30008d2dc0,0xf6001665d9663f8,0x729cbd000702ecb3,0x76b28fe07ca85f81,0x54bf9547f0108f2,0x25e8140002a71824,0x54fd11c152f40f05,0x50080a9ea000080,0x4152f400010153e4,0x38083616e808fe3e,0x3f11cdd2f4261b0b,0x22f87c8a42d1,0x71480f2fc4603cbf,0x760001e5d8000797,0x5c2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_21 : LevelN true n41_T 7 n41_d7_21 := n41_g7 (decHints n41_P 1617 [0x92dfbb3df0cccc,0xdf4113c16c4d33df,0x922ddab11abec913,0xa2df873df22b932f,0xdfccccec3ce33df7,0xc3c453dfb7fdd913,0xe3c0eec9c4f2dfe,0xc1eec073df3cecdd,0xdf661c3e636363c3,0xbbbfd2df173df3d2,0x3df66102df66776b,0x3e60606422df6657,0xf660e2df273df61c,0xf6bbbb9f2df67f2d,0xf873df666776202d,0x6773df6673dfa62d,0xf2e62623e6422df6,0xc1e63cae2df64d2d,0xb60e3c7667522df3,0xe2df4e6262666bbb,0x73df60e3c8f2df6b,0xbb522df63c63c66c,0x154b3ab52e6776bb,0xe0b2b13bb54b32b,0xb5b2b2e5b3335b33,0x5b3e395b5b95b5b2,0x9370df6962b2b41e,0xe5b95b2b2b5b9e3,0xb01e92b2b99622df,0x5b2b5b2b5b5b00e5,0xe5b25b5b90e5b95b,0x33df00aa2df60020,0x5b90c1df6962b2bf,0xb05b09009502b03e,0x62df92b583df2b95,0xf5b5b2b5b2b5b5bb,0x80df330e0b5b622d,0xb44c0f883df43338,0xf9513df42ba83df2,0x72df9b41e39c0fc0,0x880df9b942b2b44a,0x983df942b2b49e39,0xb2b99722df4b83df,0x333f90df330e0b92,0x90df2b44abd83df4,0x39abab90a0df42bf,0x72df9b4333193df3,0x393df9b942b2b44b,0xdf9e392c1df1c1df,0x2b2b0a0df4333293,0x93dfe83df94752df,0xf83df2b99822df40,0x600061e090a0df2b,0x251152060220066,0x5029909226677620,0xa2e6066056050060,0x16c4604c2df603e6,0x6722627767266116,0x668b8b2996922627,0x33e6171766bbbb64,0x1161466622266386,0xb0b60b6b6b624626,0x717bbbb4664466b0,0x614606c2df603e61,0x2266624466226611,0x46c6cbf2df629969,0x7276664bbbb666c6,0x4662226638633e62,0x66b0b0b6b3463611,0x2df2d64c62d86688,0x2220330030d1fc7,0x25115145593df3,0xb0b0b00b6b6bd1f2,0xb2e60c2df6663e06,0x1616c460770667bb,0x62e8fed1df662661,0x8b29969226076700,0x46502e509e64668b,0x4060003031e02e5,0x1e5033031b0665e,0x57e0170df01e65e,0xe0400fe01e56c500,0x60067671e0170df2,0x20220330300302e,0x3060330511514563,0xe06b0b0b00b6b6b6,0x7052e08060001e51,0x16c562e02e600676,0x2600240602205115,0x3df65051e0299092,0xf60df068602e599,0xdf2e01e53e01e62e,0x1e5693df55e0f60,0xfe0f60df00082e,0xb2e61c2df6668e05,0x6c46077066483dfb,0xfed1df6622661161,0x96922607670062e8,0xcb66c62dfa93df29,0xb70df1d2df0666,0x771e0504b0282df,0xfd323244b4b74b00,0x35115477430030,0x4b1e06b0b0b6b3,0x504b000a4a404b0,0x909224b200251150,0x4ba33baa3b626229,0x411a144a27a722a3,0x71ea6b0b0b6b3773,0xb1d3dfa35d3df31d,0xf1e04105cd6f30c5,0xf000c93df000cc2d,0x1e1a13df5c5c453d,0x3df100e03df9e010,0x5e090214df900011,0x12e0101e16c14e01,0xf00c000c330c2e0,0x1100d14df1e050b,0x880c330c81e050c0,0x8024df88aa88770c,0xc881f1df0c8114b8,0x3df39b173df8bc85,0xc58bc853d924dff0,0xdf00fc00dc2df03f,0x24df00213df50fc2,0x93df0bc0fc111e0a,0xec2df005505800c,0xf00fc223df273df0,0x13df000500d2d,0x50fc001100b24df,0xfc8053d00c93df,0x9b05009b009b09b,0x111e05eb00c24df0,0x30fc323209b9b0,0xb6b3003511547743,0x4b3e050d1e06b0b0,0x4b015155004b000,0x224b20024aa41e08,0xe4a444a440029909,0x4aa4aa80a01a1411,0x2dfa2994922a2aa2,0xea8aa777a4da8a5c,0x7d2df364c3734c75,0x6050600666000600,0xb0660560506771e0,0x74c4b0fb4407304,0x6d2df03b373df437,0xc5cf877847744b0,0xdf02024b2df004b5,0xc7f00fc323df473,0x2511500503df0005,0x529926e2df778200,0x680fc5cf055a3df0,0xaa553df5c1df06a,0x511516c5aa4e040,0x9922000220270a02,0xa00405a052]) (by decide +kernel)
def n41_d7_22 := decStates xRoots6 wBank 10 48 [0x79607f95c7f9587f,0x5e3fcb43f88f2c97,0x190bb5587f5547f5,0x6270fe001065d800,0x4cbb14c7f0004e2e,0x5fcb83fcb63f8002,0x732ee5d1fc550bc,0x3cbc3f8005b17600,0x4214fb02804214f,0xea3f8083a97e000,0x62ed7d1fc045f4bf,0xe3f800519760023,0x1fc0436cbf5e87f4,0x65d8ae3f93e3f9b6,0x7f0025f2ec0015,0x22fc5f800301763,0x43ed7b1fd7e1fc,0x216e420085d80011,0x42fc07010b70dc0,0x1f80217e090]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_22 : LevelN true n41_T 7 n41_d7_22 := n41_g7 (decHints n41_P 1434 [0x23ea4b3baa3b6262,0x773411a144a27a72,0x324b0aa6b0b0b6b3,0x41e050804b004b32,0xb0b6b20025115477,0x343a0df3434006b0,0xd3df241143773737,0x5c446b0b0b6b25c5,0xa343424b874da7a4,0x33a77a38a73738a8,0x6b0b0b6b27724114,0xb004b32324b0aaa8,0x25115477400504,0x344b8006b0b0b6b2,0x5884b2e84b884b34,0x27f1df4b24114577,0x2488a3df6b0b0b6b,0x14377373733b3b24,0x6b0b0b6b24c3b241,0x3df7070661d9a3df,0x4df8b8b6687b1c65,0xef3df241141c8812,0x88b8b29921c00828,0xf5810105687b441c,0x525005561e565500,0x5529926c2df77825,0xb737366500f41e58,0x24df9b9b631b31e9,0x411449b2229b49b4,0xdf1c6b0b0b6b2442,0x1c753df707066c22,0x4df601c05aff73df,0x14ef2df1cae1df52,0x921cf82df247b241,0x1c1cd62df1b3df29,0xb7373660e1cc22df,0xb4b9b4b4b9b661e1,0xb6b2882411440049,0x7066d22df1c6b0b0,0xaf083df1c853df70,0x4df220df220df669,0x241141c1cbe1df82,0x9921c001c28ef3df,0xf1c1ce62df3b3df2,0xb131359b0e1cd22d,0x547745553535ab5a,0x56b0b0b6b2552522,0x6551b51b1313561e,0x2552500547742e56,0x624621e56b0b0b6b,0x30306323260462,0xb200251156776005,0x2e06663e06b0b0b6,0x9226677620025115,0x766066056052990,0x14bbbb6644646607,0x8b29926006286261,0x63232606664668b,0x5115677600506060,0xb0006b0b0b6b2002,0xd3d04b3df5ab6514,0x3df5ab650fb3df13,0x21e2df5b2df4b34b,0xfc32325b2df00fc,0xf5000a82df030303,0x251154774002e2d,0x1e05bc6b0b0b6b20,0x535fc31315fc14b3,0x6b25525115477453,0x66551e01e56b0b0b,0x6776200251152e06,0x660560529909226,0x5455fc01016b2df5,0x552500555603df55,0x8552992982df7782,0x4b32324b05fc455,0x25115477400504b0,0x4b5006b0b0b6b200,0x7741e54b554b3131,0xb0b0b6b255251154,0xb34348acbcb04556,0x77cb28aa3838acbc,0xb0b6b2772411422a,0x4b34344b8aaa86b0,0x114077088aa88aa8,0xf6b0b0b6b24d4b24,0xb3631e6373786b3d,0x1466222665d2df64,0xb60b6b6b6246261,0xe22df667b3df6b0b,0x2df61c0601e60707,0x92266624626114ff,0xdff62dfab3df2996,0xe22df669b3df68b3,0x51152e06661e0666,0x2990922667762002,0x6637376606605605,0x46006bbbb4b0c64b,0xb60b6b6b62862611,0x70766f22df66b0b0,0x3e2dfb93df61c660,0x628626114bbbb66,0xfbb3df2996922660,0xb3666f22df66072d,0x35ab31315ab3bb14,0xb255252254774535,0x556b0b0b50b6b6ba,0x1e5ab554b31314b5,0x6b4b255250054774,0x3df556b0b0b50b6b,0xdf146682df643d57,0x500c3df2b177b3,0x5029f00fc00029f,0x2fc200251154aa40,0x5556560008299092,0x466bbbb8866681e6,0x302df65686467767,0x56865b45655b5b65,0x6bbbb88681e65556,0x2df6168646776746,0x656142b62b116140,0x280a602dfacb7888,0x2dfacb706231df5b,0x616f5b240a70]) (by decide +kernel)
def n41_d7_23 := decStates xRoots6 wBank 10 48 [0x70b0042fc25010bf,0x5e040085fa080217,0x2ec91010b7020042,0x5d950021766b808,0x10fb980042ecb201,0xe021e60000e0,0x10eb360042ec,0x795c3f8241117605,0x621fcf71fc1a984b,0xb65bcc83fcc63fc,0x62dd661fe651fc09,0x4c5f8581317e2804,0x989f1142627c620,0x21b96e0606e5b832,0x148a2dc1a0b8bf02,0xa05b8182816e1,0x40901cb7030072dc,0x40ff338fe04ccc5b,0x9048bf030122fe6,0x17e7c0fe828245f8,0x79a87f9a47f0001a,0x181297]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_23 : LevelN true n41_T 7 n41_d7_23 := n41_g7 (decHints n41_P 1463 [0x7b64d75b3df4d46,0x802df14b33bb5808,0x33bbeb3df2b12501,0xf5ab2105902df54b,0x4ec44b3ad3bbfb3d,0x1df6ab1a02dfeb11,0x6bc080c3df2b1676,0xeb8eb8555eb583bb,0x80c888ad88eb88eb,0x4484ecccebcc4488,0xb861dfebab411eb1,0xdf55142b82b11eba,0x8150df88bc850c3,0x504b004b0004b0,0x4b200251158baa8b,0x600061e02990922,0x251156776005060,0x61e0562990922620,0x7760050606006000,0x9909226200251156,0x6060066600061e02,0x2002511567760050,0x6005629909226,0x50606006660006,0x9226200251156776,0x673df0600562990,0x61146452df640e3d,0xf00c3df2b178b3df,0x5556565172dfdb3d,0xd3d61c1e6773df66,0x16352df64bbbb663,0x679b3df661b02df6,0xf1daf2b62b116677,0x666855172dfcb3d,0x5006050600600060,0x922620026776511,0xe6f05000556299,0x23df873df5043df0,0xc93df50e6f55fc4,0x54b3df1e5703df55,0xccccab3df511516c,0x95922fc5115882df,0xc3df1e05db3df22b,0xacd6fcbcb555fc50,0xe3dfe5fac444cfac,0xdfac1d77acd6f1d0,0xac8f3df8dacac704,0x6277acaca11aaaac,0xbeb8d0dd72df4c62,0xc4b34b3baf650dfe,0x1171773f7118d0c0,0xb0b6b228d1b6eb27,0x49b7650df0e8d6b0,0x89b9b863639b847b,0x178cd3df71718363,0x6b0b0b6b20c9b271,0x474030302c232388,0xb0b6b20025115007,0x30006060023236b0,0x35115007676030,0x62727666b0b0b6b3,0x26626264b3633b2e,0x6b246261143c66eb,0xb61e3b83b86b0b0b,0xeab8ab8abab83b63,0x888484747486d880,0xb636389b885b445b,0x884d737388737389,0x9b24b9b24119b144,0xb1b6b0b0b80b6b6b,0xb34b31b1b6672721,0x8c22d428c243b3b4,0xb0b6b264241148c,0x838349b4449b446b,0xb04559b51e45c9b4,0x13343119b0932df9,0x128b71e32df1145c,0xf32df0145c45b2b,0x4449b44310971df7,0x1e460f9b4838349b,0xb2c32df9b24118b1,0xb40b0b40b6c3df49,0x838349b4449b4489,0x1e45c449b480c48b,0xb9d32df9b94118b1,0xb40b0b40b7c3df49,0xb565665556566648,0x476767466032df64,0x45655b5b66fbeb66,0x54b653b53b84b55b,0x857478e5ab58554b,0x35b78785eb474e54,0x27feb943dfe72df4,0x5485858855431feb,0x6c1e3df2e41e3df4,0x1f431f4415544555,0x3010009b00445453,0xb01e55c49b400030,0xf45c5c4033031019,0x32e019b5c9b953d,0x5054e0404001e503,0x603303101402e544,0x1e1eb56561e16116,0xeb6641eb76767466,0x10c80c514161e161,0x1511ab55150c650c,0xe15154851874756e,0xb54b653b53b84b51,0xe54857478e5ab554,0x4a3834a4a24244a4,0x7214144a7242a724,0x2c23236b0b0b6b27,0x5007474580303000,0xb0b0b6b200200151,0x6f5b4fbcb7262aa6,0xaa374b31d726da35,0x4ebeb34d1d709f6d,0xcac4b34b3ebeb242,0xb6bebac14147171a,0x32df9b973df6b0b0,0x2c9247745eb74744,0x30309b23239b00,0x6b9b9b0151574740,0x239b06b0b0b00b6b,0x4740003030009b23,0xb6b6b9b9b015157,0x21d6c43df6b0b0b0,0x7b924c6641eb4d4]) (by decide +kernel)
def n41_d7_24 := decStates xRoots6 wBank 10 48 [0x22fd4a1fcfd094bf,0x563fa1e1d17e0487,0x1b0422fd10108bf9,0x23f8121f97ead0ff,0x7d110b0bf9b87f9b,0x4f88a0613f378585,0x50f1fd051fc19030,0x7a223fce03fa203f,0x5f290082fc5e020b,0x4f88a0013e1e0,0x10009f2380027c7c,0x3457ce22f9483f83,0xb4af024252bc090,0x21d15e4605a57800,0x422bc09108af02,0x4018578001615e0,0x408024af000622bc,0x39480415e2f01057,0x3b0010e2ec190289,0x176000de5d87e131,0x140b30fc2e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_24 : LevelN true n41_T 7 n41_d7_24 := n41_g7 (decHints n41_P 1583 [0x1deb4d061d6d43df,0x9b07b26fbb4c4c54,0x734b4b9b9b63639b,0x9b47373132df4d73,0xb6b9b4b4b19b1414,0xb33b86b0b0b9b0b6,0xdf84b83683286cf4,0xb7272661b8388ef3,0x4888fb883838881,0x6b661414880840fb,0x38a04dfab56b0b0b,0x243b3b2b14414746,0xdf3dfa34b33b3b24,0x6b3b4c141470701d,0x46346284b36b0b0b,0x602323030600323,0x1515767600030300,0x6b0b0b00b6b6b660,0x686836366272766,0x60b6b6b668161406,0x38b04dfab56b0b0b,0x5b4414746c2b154b,0x399b2229b222b14,0xb21e160f49b42203,0xb0b90b880df99b9,0xdf99b9999b9909b9,0x4df9b03990099393,0xc49b4991eb0303c2,0xd3df99b9b91e1995,0xb3b4b3b90b0b90b4,0x1ea4b0c3b4b04043,0x414707009f6d4b4b,0x3b86b0b0b6b4b4d1,0x8ef3df4b884b7070,0xb0b6b8814140404,0x5ab1e54b1010586b,0xb6b8555050574745,0x886607071e66b0b0,0x1614060686bbbb68,0x6b0b0b60b6b6b668,0xb1e54b01013b54b5,0x4b85050574741e5a,0x6ab6b0b0b50b6b6b,0x1461dec161dc04df,0xab2b1941dfbbac4c,0x1458bc58d04dfab5,0x1b701b602b154b38,0x5b91b6962b2b41e7,0x502b0707076b776b,0x72b2b7bb01b09009,0x1e97779332df7779,0x91b92b42bbb92b2b,0xba53df460f60f4bb,0x22e09983df9b60f9,0x9222424221e10303,0xb97b422e1441211e,0xe0225e690b0b90b7,0xe9496991e2b03031,0x96692e2b462b92b4,0x225e690b0b90b1b,0xe9496991e103031e,0xb1b96692e1461914,0x5c40924df90b0b90,0xdf9b5c9bb53df45c,0xc140303993e09e83,0x8b914e9494992e16,0x3df95c492e144199,0x3b84b590b0b90b6d,0x5e54b64b63b3b558,0x707875501011e5ab,0xb50b6b6b4b81e50,0x11b11ebb05506b0b,0x5016b116b191191e,0x2b02b09009101050,0x91191e2b91e191e1,0x334b01911e9111,0x2e04b3035004b04b,0xe3b84b004b34b6b3,0x45e04b30351e04b0,0x6004b346b3005580,0x3df603030353e07e,0x4e04060001e50080,0x660303032e586501,0x53e07e60033031b0,0xe500803df6030303,0xe5865054e0806001,0x83b8033031b06602,0x3b3838883b66223b,0x48b8b4486cf883b8,0x1515622183b53633,0x351e1561e1ab3531,0x64565616612e6363,0x223e164466461e18,0xc5c461664641e161,0x14585415cc53df45,0x223e1ab4446c441e,0x10eeb41412e41141,0x1ebeb1abebabeb11,0xc4cc4eb411eb5eb5,0xeb2e14eb111ecebc,0xe144cebeb44eb111,0xc5c4a41df1141eb1,0x1332e015cd53df45,0x141224e04040001e,0x180c80c501433031,0x5f15510c0c50ceb5,0x4cc51e1ab3531e14,0x35311182e1451115,0xebab2eeb52e14538,0xeeb5eb51eeb0eab,0xcc1cc1eb18dc04df,0xb1414eb41debeceb,0x41df1deb4ceb1d1e,0xc8142beb2b11ebb,0xceb0ceb1e0c80c8,0xab5ab5ab845fab88,0x1cc15d04df55880e,0x58810c141484bc85,0x2b82b110c8870df5,0xb8b4000a24df0014,0xe9f83df91e11e948,0x98b3e93e03e91e01,0x3e91e1411e9214df,0xf1e646661e912e91,0x69d2df0601e6a73d,0x6711628d62716177,0x668b8b2996922617,0x2df666774e64bbbb,0x42df2e6ed3df46bd,0x8b6668f1e6142df0,0x9b2df566bbbb648b,0xfe53df586772df68,0x855d8f2e54557bd8,0x9210012552705077,0x1e657b41e581e529,0x6fd3df4633646677,0xbbb648b8b1e6882e,0x53df1e01e51e066b,0x4fe010b13df5c5cf,0x43e01e56c500050,0x1e012e]) (by decide +kernel)
def n41_d7_25 := decStates xRoots6 wBank 10 42 [0x401cf3000d101cf3,0x6600018039e60009,0x20073cc00024073,0x6718000400e71800,0x6c009c8ab0280001,0x5d80026176001a25,0xbb000252ec00068,0x40f60007e5d8001d,0xf09b0007d2ed5,0xf800136228004d8,0x32380026d1a0009b,0x560c8004d8f20013,0x2ac000b4ab000ce2,0x55800211564605a,0x20ab000622ac000b,0x2e17a0481e5e8000,0x17f2f4042d4bd024,0x18ec5e8083b17a02,0x920cbd024642f67,0x4e81f17a1707c5e8,0x6409274190109d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_25 : LevelN true n41_T 7 n41_d7_25 := n41_g7 (decHints n41_P 1731 [0x5651e6b73df3e646,0xbbb60e6c66c4e2df,0x77671161832df61b,0x41531df2b62b1161,0x8942df8ab2df8666,0xfd8f063df6242df6,0x4d8f84445458183d,0x11e5372df5885554,0x2b2b11771188e3df,0xf661116118d8f441,0xce2df5656166c73d,0x11472df6641ce3df,0x7677e3df66116161,0xdf561146f161e167,0xf547f65ac1df1bb2,0x11511ab5516d163d,0x3df51de3df116d51,0x477511815111548e,0xe3df1a42dfab52e1,0xdf6dbf6ab1bc1dfc,0xe3df15535f1ec263,0x1411ab58e3df518d,0x41df1ab8e144148e,0xa2dfcb3df835f11c,0xfab4b42df0e6c48c,0x3dfecab261dffe3d,0x283df1ececcccc56,0x2df886c41a21df44,0xcc8ab80f3dfab425,0x114df46e1441eccc,0x1df44ee3df2e16c4,0xb3df51ec44ec11d4,0x4fcf0e6c45da2dfd,0x516af5e1ecccccec,0x6c9e1ec5cc540580,0x1ec5e1ec11919111,0xd20f1e11e408804e,0x4040241e220f7d7,0x1411e2807d041011,0x6245e24e1414e23e,0xf0601e6d73df3e64,0x66c6c61717675e2d,0x76711628d62bbbb6,0xdf56664299692261,0x3df6342df6858cb2,0xf543e5610dfd8f66,0x2df2e507078755d8,0x9210012552555837,0xdc1df05610df4529,0x2c523dfe73df2020,0x3df1515050202000,0xb00432df0b5f056e,0x2c29909222c4777,0xd763df693f6b43df,0xf5050002020007b4,0x4054d151516c1e3d,0x7b29909227b00440,0x7bfb863df7272660,0xf0ef3df08c6cfc2f,0x8cfb14148b8b6e2d,0x766fb7b29922e466,0xf67e2df0601e6272,0xdf6416148b8b103d,0x66bbbb46464667e3,0x1e51e06629969226,0x504fe07b01e61e0,0x43e01e52e3df500,0x666006062e07b2e,0x5615150500606050,0x9092266776006060,0x43df0ea2df600629,0x5b9cc1df6962b2b1,0xb01e7963df772772,0xbb0304df09009502,0xf92bf04df2b97070,0x72b961df2bbb272d,0xbb9204df972b72b7,0x1e11e09997332df7,0xdf60f60fa63df1e2,0x21e01e9b83df9c13,0x122213e21e022202,0xe24221e91e19e3df,0xe91e2b1e01e97b91,0x1e91e09299291e61,0x3df2b9992b3e91e0,0x4df2e943e91e2bae,0x71e91e2b1e01e900,0xe01e91e09299291e,0x1e2b72b9992b3e91,0xe11e01e972e973e9,0x1e09299291e61e91,0x6c199913e91e01e9,0x9104df2e943e91e1,0x91e71e91e2b1e01e,0xe91e01e91e092992,0x3e91e2b72b9992b3,0xb24df001e972e97,0xc5cb63df1e91e100,0x1e9093df9d13df5,0x4df913e91e03e93e,0x943e91e16c11e921,0xc105501e9404df2e,0x5c5cc63df1e51e16,0x100150011e13df,0x21511e0505010101,0xb511e02e16c10200,0x1500111500111e57,0x61e01e50eb2df1e0,0xf6e056e0070df01e,0xe3df500015e0a03d,0x70df2e048e01e5b,0x61e01e50fb2df5e0,0xf6e056e0383df01e,0xf3df500055e0b03d,0x804df2e083e01e51,0xe16c150b2df651e0,0xdf52e1caf1e11e65,0xe1303df565ab5a04,0x67bab7e16c121123,0x3df51051df5e1446,0xe63df5e151b2dfeb,0x21df1e1f13df5c5c,0x5c5ab5b04df52e1e,0x6c121123e1403df5,0xf1e14446c7bab5e1,0x1e11e0138f2e1f7,0x23df5c5cf63df1e,0xe16c1200204fe010,0x3df51e012e046e01,0xab1e16c153b2df0c,0x73dfecab58fc04df,0x106f1e1ececcccc0,0x5ab5d04df51e16c1,0x121121ec2e1ec5cc,0xec2e115f02fe1ec1,0x5504b04b003b0221,0x3334b6b3034b30,0xa3b0a8a81e0504b0,0x303a305545f5a000,0x85500041e033346b,0xf4b8b1e38554b555,0x114b155151158ba3,0x5554b1e512b2b52b,0x335354b115154b58,0x4e54b551518443,0x4b02020204b0004b,0x251158baa8b1e3,0x4b1e029909224b2,0xaa8b00504b004b00,0x9224b200251158b,0x4b660e3b83300299,0x33262242828abab8,0x33888b8b448124df,0x52821e54b563b558,0x3e64e5655332622,0x1e0602020261e066,0x200251151224df56,0x6061e06603e62992,0x251151324df561e0,0x2df9b83332992200,0x9d1df9b085588f7,0x82df9b81e3193df3,0xdfc24df9b0855884,0x32a0df30e02dfd02,0xdf08852df55ad81e,0x30532df8b24df924,0x5e30ad5a24df501e,0xf1e91e18082df0c8,0x3000c24df009ad1d,0x91e145f11e3293df,0xe33e03e91e31e03e,0xc]) (by decide +kernel)
def n41_d7 : List (List Nat) := ((((n41_d7_0 ++ (n41_d7_1 ++ n41_d7_2)) ++ (n41_d7_3 ++ (n41_d7_4 ++ n41_d7_5))) ++ ((n41_d7_6 ++ (n41_d7_7 ++ n41_d7_8)) ++ ((n41_d7_9 ++ n41_d7_10) ++ (n41_d7_11 ++ n41_d7_12)))) ++ (((n41_d7_13 ++ (n41_d7_14 ++ n41_d7_15)) ++ (n41_d7_16 ++ (n41_d7_17 ++ n41_d7_18))) ++ ((n41_d7_19 ++ (n41_d7_20 ++ n41_d7_21)) ++ ((n41_d7_22 ++ n41_d7_23) ++ (n41_d7_24 ++ n41_d7_25)))))
theorem n41_l7 : LevelN true n41_T 7 n41_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n41_l7_0 (LevelN_append n41_l7_1 n41_l7_2)) (LevelN_append n41_l7_3 (LevelN_append n41_l7_4 n41_l7_5))) (LevelN_append (LevelN_append n41_l7_6 (LevelN_append n41_l7_7 n41_l7_8)) (LevelN_append (LevelN_append n41_l7_9 n41_l7_10) (LevelN_append n41_l7_11 n41_l7_12)))) (LevelN_append (LevelN_append (LevelN_append n41_l7_13 (LevelN_append n41_l7_14 n41_l7_15)) (LevelN_append n41_l7_16 (LevelN_append n41_l7_17 n41_l7_18))) (LevelN_append (LevelN_append n41_l7_19 (LevelN_append n41_l7_20 n41_l7_21)) (LevelN_append (LevelN_append n41_l7_22 n41_l7_23) (LevelN_append n41_l7_24 n41_l7_25)))))
def n41_x7 := toC16 n41_d7
set_option maxHeartbeats 0 in
theorem n41_len7 : 1242 = n41_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n41_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1242) (nx := n41_x7) hs n41_cfg n41_l7 n41_len7 rfl
def n41_d8_0 := decStates xRoots6 wBank 10 48 [0x30180527c010149f,0x3e2580a4f80c0293,0x27c340149f200052,0x24f8160293e0680a,0x149f2080527c7201,0x293e0b80a4f8060,0x40527c1d0149f04c,0x700a4f8480293e1d,0x180149f0500527c1,0x80293e1000a4f8,0x71740527c220149f,0x3f3a80a4fabc0293,0x27c2e0149f098052,0x24fcec0293e1180a,0x149f1580527e7701,0x293e6f00a4f8da0,0x527e790149f9e0,0xa4f8120293e06,0x149b0280527c0,0xbe278be0209e4f8,0x127c4117e7a17d16,0x25136250be0608,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_0 : LevelN true n41_T 8 n41_d8_0 := n41_g8 (decHints n41_P 3474 [0x2226b20b26b1b0b9,0x22b9191b91b90909,0xf64f302221b291b9,0x3f403f30e0f61fd7,0xe1424f462f751f73,0x22f1b00e1b443f1,0xb11a1f1b71f1b01f,0x90f021b21b1b221,0x2f20b1f025010f0f,0xc1f52f281f11a0f3,0x440b92112291f23f,0x47990909222440b9,0x44429922b9194499,0x448430031df4441b,0x777441e14422230,0x44474f704f744088,0x8700223f44f2411,0x1e14420025010440,0x227280f02f772247,0x1909092224949211,0x53f442f429922b9,0x30f80f02f4114048,0x14f24114084f12f0,0x211220025010291f,0x92222b10b9110b9,0x921991992b92b909,0x5111301141114129,0x1112221171114130,0x21121e1411e40550,0xe120021001005050,0xb1212112221e121,0x5e2b1116b10b16b1,0x3f5113143e12b2e1,0xe141117111331e17,0x148b8b41e522e121,0xe152e11e52e11b2e,0xe10b12b10bee18b2,0x1111b8e12b15e2b2,0xe14113111513106f,0x14147741e522e121,0x2ae17ae15157755e,0x4e29e92e20b2920b,0x48f02232caf2221b,0x41e215f71e2331e2,0xb8b41e022212226f,0xb11e27e01e21e148,0x16e221f28b221e18,0xe5b6b70b76b70b72,0x4bb41b2e7bb4bb40,0xdf737477bb4bb4bb,0x7471713e73777731,0x7694f68277759f72,0x1f6d9f68b6471b2e,0xf848b8b482f2e767,0x74f5e7d4f7a5f867,0xb2b470b2b8b48b47,0xb72b52b52b111770,0x7712b2b12b112b72,0x7778b7378b7778b7,0x21778b7214771113,0xf6161141e7475865,0x77155151151e7181,0xb22e14777117111,0x1b4e29e92e20b292,0x2232220232baf222,0x2221222122230f7,0xe25e01e21e11e71e,0x3222122272e21e11,0x10f336b30b36b30b,0x73b79b4831b04fe3,0x6f9b204815154848,0x3331b33320e0f3b5,0x2f1b08558894f1b8,0x855833387f7e302,0x30550084f8d5f0af,0x4de37b1e30b3330b,0x41e3735af4441b44,0x4446f4204415154,0x4554482f77441e32,0x748e373330f0f3b0,0xb3055004497f7075,0x502fe311e30b3330,0x7575453135545554,0x2f33201e52033355,0x5505511451e4333b,0x511533352e314e30,0x330b300110001e50,0x21b222de321e30b3,0x27bf71e2323b7f22,0x2b41df11e2daf41e,0x5f3b84e3531df11e,0x28e3232f1e21e18a,0xf6f44bb7e21e1333,0xb77bbbb4bb47b4bb,0x777bb4bb4bb4bb4b,0x6144644634468436,0x868244618f426441,0x61b646471b777466,0x74741e82e477461b,0x2b4e11e47442af74,0x1142bbb2b62b52b5,0x684351e12b2b12b4,0x4211e46767646354,0x1e658652146541df,0x56511b6111b11144,0xf616114155151154,0x25b0df2922e144f4,0xf022321b3e29e922,0x1df71e2331e2b51d,0xf11e2a21df41e205,0x222e21df11e2c41d,0x21b2e21e11e61e0,0x60bbb7e21e11e25e,0xb47b4bb6bbb0b76b,0x4bb44bb747bbbb4b,0x48634777bb4bb4bb,0x6244614161e46364,0x771b7686826444bf,0x4601f69af6464467,0x44747441e83e4787,0xb40b2b1e4744e5f7,0x52b52b1116b10b16,0xb142b1412b42b42b,0x44354484351e12b2,0x4741df4212e47474,0x1111b11e45885214,0x81545451a1f1b144,0xf414411441551451,0xb21416af11144c2,0x29e92226b20b26b2,0x32220232f3f2e292,0x223af41e238f71e2,0xb9af1e0222122212,0x2e21b21e11bd9f1,0x337e21e12220225e,0xbde39b0df1b5e31b,0x1b6065581e62e31,0x6461e3b2f6e31b33,0x6204615154846767,0xf6065582072f1b1b,0x2b1110550012f8fa,0x440b2b440b2b52b5,0xb12b41142b42b72b,0x7f41b444588512b2,0x8b11444d4f771e47,0x443584351a0feb14,0xe155158b11454775,0x1df841df44217771,0x1171711df24144a4,0x111411440bf71771,0xb2920b21e92228b,0x1b2221e01e25e922,0x21e1477422411df2,0xd3e25e022320232e,0xe122212221222ede,0x3e0b7b0b0b6e2721,0xb1e31b9e0b70e0b7,0x74bb4bb6bbb776bb,0xbbb9bb2b2b4bb1b7,0x2b4bb0e0b02fe391,0xbb941df4294412b1,0x44f7f7972b2b4294,0xe0b5b0b0b92b2b99,0x471e35e0b70b0b77,0xb2b4476b7776b2e7,0xe0b02fe391b6962,0xf47794777972b2b7,0x7707f172b12ba31d,0x5b92b2b929477729,0x7b77b2e7bb4bb40e,0x1b68bb4bb4bb4bb4,0x1b68b64743e71b76,0x1af7377732e761b6,0xf8e73b83b848b8b4,0x5f1771736f477704,0x8b42711f77727779,0xb3330b6e35b338b4,0x5482e782e787be30,0x373373e3090f6065,0xbf4770877701e78e,0x777207754f177172,0xb25e92220550208,0x1e01e21e9220b292,0xe12265f21b2221e4,0x223202321e01e21,0x85f2429bf274e23e,0x211e215e21e14122,0xe0b17e0b10b0b2e,0x6b11ebb1e315e0b1,0x2b1142b42b6b2b11,0x42b02fe392b2b92b,0x1e2b92b112b72e2b,0x119291e2b290e0b9,0x1ae0b30b0b10b0b9,0x1ebb1e31e0b10b0b,0x19416b1116b2e141,0x972e142e102fe391,0xe12991190e0b91e1,0x2e12b15e2b111291,0xe61e51e17b0df12b,0xe11e52e143e11b11,0xe7f146e151311132,0xe12be1611df172e1,0x30b3330bce313322,0xe182e18148b8b47e,0x1e313317e3011082,0x33301e1072e142e1,0x111201e120001100,0xb10b1110b2e15e2b,0xe142e11e71e51e12,0x311132e11e71e142,0xe12ce173e172e151,0x5e0b30b0b20b0b22,0xe0b20b0b12e0b1b,0x21e11ebb1e30e0b2,0xe321b3e26b21b26b,0x2221e17e3c51df29,0x218e234f24286f27,0xb3e213f212d41df,0x320b0b200fe0b22e,0x99922b112b1ebb1e,0xe3226b21b96b921b,0x9921e922b112b02f,0xb919992992994979,0x6909092220e0b992,0x602e29922b919bb9,0xb21b26111b1e601b,0x250103b0602e21b1,0xbc5f1b301b630200,0x214f44fabf62611e,0x141b211276467646,0x32331bf3f1b11461,0x7f3e30b3330b01fe,0x25115867f3b838,0xe0f01b0002b1f0,0x2511523323e356e3,0x20020040700021e0,0x922233300501000,0xb919f7f799779909,0xb9770b70b929922,0x700af60375df71b7,0xf6261142af2e7e5f,0x1b2e7131df7252,0x2002501097f70077,0xe10bf7e4f7307730,0xe280f02f77272771,0x1108f7478b218b13,0x92227ed775f71177,0x21991992b92b9090,0xb10b9110b10b9299,0x8b8b40550975df12,0x16f121121e16af14,0x210010050501b2e1,0x121e151301130200,0x72e1411211a6f18b,0x92221112e211212,0x770f929922b91909,0xd5ffaf0d95dfbbf9,0xc1fabf2f4f11c2f0,0x25010aaf77231df2,0x21a6f12a7f070200,0x171351df251df21f,0x1b2e380fed02f63f,0x62e31bde36b1b5e3,0x31b3301b6065581e,0x61b6461e3561df6e,0x62b52b54846461df,0x55890cbf1b1b6904,0xb05500dbf83bf606,0x1e3de0b6b0e0b6b0,0x1b942b2b4458f1b4,0x942b2b49e39f51df,0x261df4861df761df,0xb0e0b6b0b92b2b99,0xb2b447741e3de0b6,0xb49e39961df1b942,0x2b99b3f4db7972b2,0xe0b6b0e0b6b0b92b,0x1191e147c1b41e3d,0x911991e191e19e39,0xe3de0b6b0e0b6b0b,0xf1b24114447f1b41,0x2feaf241149e32c6,0x2261b921122ebf4a,0x22b919bb96909092,0xb1e601b606b1e299,0x2e21b1b21b26111,0xb630200250103b06,0xf62611ebc7f1b301,0x1b6462271df57f17,0x61141b2112b5f646,0xdf2e0b1bc6f1b114,0x47741e300fe0b4d4,0xe3268f381df24114,0x224af430f7271149,0xd4df5b95b70f9211,0x1e29922b91909095,0xf1127f088f281df0,0x77db2c71df93f2e9,0x2db07020025010db,0x171dbdbf9f2178f1,0xdb4afdbdb]) (by decide +kernel)
def n41_d8_1 := decStates xRoots6 wBank 10 48 [0x62fc010acbf9ec5f,0x2c5f8060b17e0082,0x25602fc161fc090,0x60086c5f8024597e,0x7c1f004bf0055c2f,0x5f80c00976030025,0x4bf37c012fc0b004,0x97e018025f8e400,0x12bc13004bf05c0,0x25f86a0097e0e8,0x6004af090012fc3b,0x280097e138025f83,0x29c012fc18004bf0,0x62d0025f82a0097e,0x7c04004bf03c012f,0x5f88c0097e110025,0x4bf098012fc52004,0x97eae8025f85c00,0x12fc09004bf0300,0x2578180095e000,0x607cbb000012ec09,0x60f97a0583e5f80,0x1307cbd0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_1 : LevelN true n41_T 8 n41_d8_1 := n41_g8 (decHints n41_P 3207 [0xc7c41e3de0b12e0b,0x21e19e321121e147,0xffb44cfb211221e1,0xfd22dffb0122dfec,0xfbc22df0fbfb662d,0xfb742df0dfb1111e,0xdf9fb2552df942df,0xcf7afaa22fb9e42,0x81df77fbfbb6fc9f,0x665cacac5c28ffbd,0xfb5b370df370df5b,0x1f370dfa66ab81df,0x81df6bf8bf98ffb5,0x8f000300fbffbfbc,0x110d4cfbfb4ce2fa,0x52dfa42dfb91df0d,0x76f4ba8f00029927,0x9f891df7a1df079f,0xb0c550caa1dfc9f9,0xf03b3b02c002c3b3,0x92f37f3b3b61f39,0xc8bd3df4b4b00020,0x332c9b4b855884b1,0xf4bea1df0e4b002c,0xc4f4b00c554b8a1d,0x2c002c96f04bd2f,0xbf2cf4b3b4b03b4b,0xd8ba5df04b001bf5,0xa75df04b511584b6,0x3b04b023321b04b,0xb8e05004b0004b00,0xf76f4b7e055004b4,0x8f74b7ca1df44be2,0xfc4f40c151544b4b,0xb00b06b2c980dfd2,0x3b05f04b4b06b2c0,0x9f3b03b550c3b3cf,0xb02ce0f0040f2c03,0xc550c5e050504b04,0xc025fd3fa4f66f00,0x1e0500505502c002,0x500ca5df083b83b8,0x332708b75df08511,0x4b4b03b03b84b02,0x551e08ae051e04b,0xdfd12df040f39f5e,0x11004c0fb000e12,0x2952df00542df50,0xb1df002209f42df9,0xb1df83300fb1df0d,0x33009b1e587afe,0xfbfb2e0880df009b,0xdf0c12dfb12df4c7,0x4c0d110e4c04ce22,0x3c2992a52dfd42df,0xdf8891dfdc1df83c,0x444cfbec1dffb8c1,0xb447b1d4cf48b8b4,0x1df4cf3c4c9c1df7,0x4cac1df03ffd3c5c,0xfe1f4c4c1df7c1df,0xdf22df03e14cbc1d,0x10d10d4cfbfb4c00,0xc0c5112992b52df,0xeb410d1e145c5c45,0x1110c24f111eb3e1,0x9f680df05d1df330,0x4d1df32233040f03,0x84d4d83300082df0,0xdf1b00233229b1e1,0x2e12dfd12df00a62,0xdf10011004c0fb02,0x2df202080df20442,0x229b23d1df01e205,0x1df444c3e2021002,0x22441b77fbdba8e,0x1df444c0d3fad2df,0x1444cdb7fbfdb71e,0x2df1ba4c2e2e8f1e,0xc12dfb12dfa1bb6,0x2fb1e12204c132df,0x4c7d1df2e1df4c2e,0x3e1df023f222e8f2,0xcf2fb21e127cf4c0,0xa2df6d1df44c3e28,0xdf0022244cdbfbf4,0x25f92fbd2dfcd1,0xd1df4c6e2f8f25e1,0x1df9d1df4c7e1dfb,0xf21e104cdd1df0ad,0x8d1dfed1df02e28c,0x91f4e2f8f2221e10,0x1fe25e1df2210102,0x272444c27b277fb0,0x7fb483cf843df8aa,0x48b8b47b4de1df77,0x9f04cfb5b445b66,0xfb20d11fb1b1b0fb,0x22fbfb552df942df,0xa66afb1b1bfb2992,0xfae1dffb71fab0df,0xfbce1dfbe1dfee1d,0xf1df3307d1dffb,0x1d1df0fc1df663df,0x1e54774300300330,0x912df01b0033006,0x652df0025010fb00,0xa0df006029922200,0xe1f77fb1e0fb1e08,0x177fb8b8be1f8b8b,0x7fb744e1f50c0c51,0xf1b1bfb2e161e147,0x121fb110fbe1f0e1,0x11161fbe1f299221,0x4b39f2e1fb10c81f,0xf30020233033240f,0x1df4bbd3df4b3f1d,0x1b855881c1c8331f,0x4c1b1b002c332c1b,0xf9b20d110d4cfbfb,0x229b39f752dfa42d,0x1b1b001b1b02992,0xf4f1df3b22feb0df,0x2f1df3b3d1df5f1d,0x4cdf1df444c8d1df,0xc1df4c0c1dfc04df,0x4df4bacf300444c3,0x7444c338f1df4ba0,0xb3b3b45544db798f,0x412df1b1b4c5b335,0x2df20d114c00fbfb,0xae1df4c299224cb4,0xb0fb0f0ffd03b3b0,0xe5450d4c9cf3b3bf,0xdf5ff1df300450d3,0x2e145c5c43355b14,0x1b50d133113b410d,0x22112005fb54c115,0x13b010d5002df299,0xe1102df151010510,0xb301e2902df21e01,0xf402df4c1df303b3,0x21b3e21e1302df6b,0x3b3b0de2080df2e,0xe13bbe1df3b202df,0x103b03b0232f1e21,0xa02df5e21e11e210,0x8668300300654df0,0xb1e01b00330061e5,0x322df4c00062dff,0xdf002422df500110,0x9152df9022200852,0xf01b006001b00220,0xc02df3e05000cb0d,0x3b3b81b8cd54df1b,0x44db7b81df7444c8,0xb1b5b445b6648b8b,0x1b4c1b01b332df01,0xf91b221bfcf20d11,0xcfb0e1b221b9252d,0xb02df3b3b0e1b668,0x1466453b3b52e14c,0xb01b432df04e161e,0xb2211211b4c1bfb1,0x1e11b2219352df91,0x2df22e13b11b2e16,0x3b3b0222f64df211,0x1e1d02df665c1df0,0x2df532df2221b3e2,0x11e601b6004fe296,0x103b06021b1e21e,0x2023305e21e11e21,0x2df30033240f039f,0xd5d83300384df021,0xdf0033001b1e585,0x250104c0fb000eb,0x1b29922200952df0,0xdf0fb0df001b1e0,0x44c1e0312df1e0fb,0x83c3c24277fb2624,0x7612df4805f494df,0xb6648b8b4444c7db,0xc632df0fbfb5b445,0xdf620d114c1b1b04,0x9922264ca52dfd42,0xd3c663c1bfbfb1b2,0x512df4c712df01ff,0xc812dfe1f4c202df,0x5112121112121114,0xd2e145c5c450c0c,0xd732df04e11b41,0xf10d211b4cfbfb4c,0xb11129922211b52d,0xc0d11a1f2e11b11,0x622df330002e10d1,0x9b1df0b9f7e4df0,0x5e4df0522df333,0x33009b1e5477433,0xfd009b007f1df1b0,0x52df00250104c1e0,0x36e0fb029922200c,0xb1df2f4df0a22df3,0xf0722df3330b4f04,0xe145c5c43300ce4d,0x6f1df1b0033009b1,0x1e01009b00822df0,0xd52df002104c0fb,0x2209452df902220,0xe010d00922df1e01,0x79f0330e2f0e2f3,0x58b6f6f4df87a1df,0xf0021b2033009b1e,0xe02c0df009b01f1d,0xf1df4c00162dffb2,0x200852df0025010c,0xf00508f1df029922,0xfb1df0db1df5e05c,0xc1df300076f4ba8f,0xc8f4df0cf9f4dfd,0xdf4b004b3b3b0c55,0x3b0021b23f1df212,0xfa8f39f64fe2f03b,0xf1df722dfacf522d,0x1df862df762df3bf,0xfbfb4ce2fe2f3b4d,0xf1b1b3b20d110d4c,0x32df2992223b5d1d,0x34b4b300cd1df0,0xb33bb66855886680,0x1b1b0661e01b01bb,0x2df822df1beb0df,0xbfb1b4c1b1b3b3b0,0x1df1b1b621b110d1,0x1df91b9221b2265d,0x511ed1df832df2f5,0x4c932df444c50c0c,0xc1cf4c291dfc35df,0xdb7c81df7444c444,0xb4c2e1eb410d2e14,0xdce1df4c1bfe1df1,0x42df0a0f111eb110,0x21fb1110c10d4c01,0x29922211f52df14c,0x4df88c8c3e1fb111,0x44c7fbfb8aa1df8f,0x8b428ffbd81dffb4,0x7b447b1da32df48b,0xf8cde1df4c1b21b2,0x62ffd8cd02dfa32d,0xdfb32df4c0342df0,0xbfcf20d110e4c302,0xfaa4cc32df299221,0xf4df99f9f4dfeb1d,0x7fbec1dffb8c1df6,0x5c8d8d5c4fb4cfb7,0x5b1c0df1c0df5b66,0x66a1b21b2fb612df,0x1df0fb033f1c0dfa,0xefb402dfd32dfbf,0xdf1b2fb110d1e1df,0x83b3b8aa299228e1,0xdf477fb77b49c1df,0x48b8b4445df1bf32,0x1e1bfb1b5b445b66,0xf1df01b01b1ba66a,0x2e1dffb1bfb3b3be,0x1b111b1e32df0d1b,0x1b9221b28e1df1b2,0xf34b4b3002961df9,0xd1df477fb784ac1d,0x242df77fb77fb882,0xdf5b335b66455488,0x601bfb1bccffb712,0xfb0fb090f2b0df06,0xe1dffb003b3bfb4c,0xb11fb1042df0dfb3,0x11299229e1dffb2f,0xd11145c5c450c0c5,0xd12122e1eb1e1410,0x42df043f111eb110,0x4cfb4c10c0d10d08,0x92211210d1110dfb,0x1d03b3b02221e129,0xb3b21bbe21e11d66,0xdf262502df01b029,0xb1b4c2f8f2e8f462,0x21b5e21e12112fb1,0x5df0762df3222c6f,0xb1e186d6d83300ba,0xf039f1b01b33023,0x224f1df023323304,0x39f1b000223b2,0xf219f5e202221002,0xb025e1df27cf562d,0xe2020110211204cf,0xbc1df066faf4df07,0xc32df77fb77fb7b4,0x771b444c261e17b4,0xdf1e27b7bfcf77fb,0x2262b02dffbfb812,0x1bfb1b122dffbecf,0x9cf0fb052f2c8ffb,0x1e1702df0fb0219f,0xfb1214e28cf2fb22,0xfb1e2fb22e1642df,0xf9b3b3b9b1e268f2,0x2eb11eba32df664c,0x61b61b21b1b26b22,0xbbb61b1e26111b2e,0x1b3b119b3b669b21,0x1b1b2602df1b61b6,0x11b2bb622e611eb2,0xe21bbb61b2211216,0x5cf03b862df3b301,0xdf8bfd32df7c1df3,0xb1b3b300c110cb32,0xdf0200233852df03,0x2df05f1df3b3b312,0xb110c3bee1df3b51,0xdf201b03b1b3b003,0x3b03b02b1f00080,0x1e2102df501922df,0x10c2080df0080df0,0x510200203b3b00c1,0x2df001e200220020,0x100a4f37fbf4df03,0x7bbc1df2462df25e,0x995df362df7fb7fb,0x102f1df832df05e2,0x2df222462df2221e,0xe02dffbfb222df02,0x2210102c1f1e2bcf,0x2df0fb0222562df,0xe1262df122213e28,0x2c71df5e28cf3e21,0x4d2df00040008000,0x111e02222d2df000,0x201e202ce2df11e0,0x8001e83e22f2df,0x72df1e02e2821e10,0x2212e0205e21e101,0x3df4d837303fe202,0x143df66877838336,0xc8b847b4877784aa,0x85b6d8d43df488b7,0x83885b5b84453df4,0xde72df2811889b38,0x89b8472df8233224,0x1e8a88a2e8a80df8,0xe31b33e83df3384d,0x72df9b86e3380dfc,0x2cf9b2088558883,0x5588472df9b83e32,0xd80df303d1df9b08,0x2df572df085581e3,0x5501e30172df867,0x117e3914df3317e3,0x3335e5853e313e3,0x1e1811e83e320112,0x1e101e11e3130110,0x7e30011001e30]) (by decide +kernel)
def n41_d8_2 := decStates xRoots6 wBank 10 48 [0x70301f2fc2607cbf,0x7e0003e5d8000f97,0x18bb0447f010112,0x60317e6f80c5d816,0x4c062ec03018bb00,0x1200c5d86a031760,0x418018bb09c062ec,0x5892031760d80c5d,0x3b9f0062ec15018b,0x1760200c5f8b8031,0x62fc0c018bf01006,0xc5d84c031760480,0x18bb030062ec2e0,0x31560000c5d812,0x2cbf4607f0a47f00,0x2597e018965f8162,0x56a2fc2612cbf010,0x19005b8064017e01,0x4200bf090802dc1,0x17e020d25f9a43f8,0x42dc180d0b700c34,0x563d8081a17e0a86,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_2 : LevelN true n41_T 8 n41_d8_2 := n41_g8 (decHints n41_P 3666 [0x783834774aa9b668,0x8b84345df9b83737,0x5b3b8545df488b7c,0x9b85b5b84845df48,0x83838389b8889b88,0x888a88a88772df9b,0x9b28119b11e84d9b,0x23383229b2272df,0x223c4df9b001b60,0xe45df10011001d06,0xf9b03031b6030320,0x1e2a65df202980d,0x22021001e29b229b,0x1e2872df9b030303,0x32229b21e14d89b8,0xe0221c4df0602330,0x10011007b41e0771,0x30377030320f45df,0x1e2475df2027b7b0,0x72df84d4d8572df0,0x220213e029b4d9bc,0x122972df4d030303,0x1881214e2828221e,0xf00023303222822e,0x2222c4df0008d4d,0x202c85df11e0111e,0x222895df0007000,0x72df1e03e2e95df2,0xd4dd72df1e21e106,0x212e0201e2b72df4,0xe2a72df2e0222022,0xe21e1f72df122215,0xb4b30331b205e283,0xb668558866820034,0xb660001b01bbb33b,0xfe82df1bd82df1b1,0xb1b4b4b092df692d,0xf1bb82df1b992df1,0x61b1b601b55a92d,0xcbf01b0680df0e1b,0xd1df782dfb92df1b,0x892df30203031b25,0x382df3040fa9fe2f,0x2df7791df7e92df4,0x2df15154582df4d9,0xb0b00b06b1e1b40a,0xd82df1b392df06b1,0x2df1b492df0e82df,0x1b01b55592df1ba8,0x80df1b1b05d1df1b,0xf0f92df01b72f006,0x2df505792df0f82d,0x292df002a2df0019,0xdf0680df0680df00,0x1a2df0c82df55c92,0x982df882df3a2df,0xe0500505501b001b,0xa4a7b41ba4db7ba1,0xc4447b4a7b4943df,0xb074445b445b7777,0x18b4708db7dd2dfd,0xadb7fe2dfa274417,0xa2df825b9795b272,0xdfa48b8b486a2df7,0xf447b5ba7d1df8a2,0x9a2dfa48b8b45b74,0x5b8b48b45b445ba8,0x4a40805b445b5b44,0xd2df5e0701e53e0a,0x13e0ac2df0006,0x2090902022e0205,0x40afe07b2e01e51e,0x4ba4847f3df9ba48,0x838a3df81b8683df,0x83381c885580038,0x73b2df44889b2df0,0x114448db75a2dfdb,0x29922d3f6e2df24,0x2df4b2df8089b2df,0xbb2df80808dcf86a,0x808e6f29f8085588,0x80c2dfea2df48800,0xb2df8da2dfca2df4,0xf855808800b2df81,0x8008e30dfe6f29,0x4849fab2df2b2df0,0x2df5b2df20481515,0x9022c2025f1bf0f,0xab2df2b2df0022c9,0xb2df085580fa2df0,0xd40df2c08d1df6,0xcb2df0050502c84f,0x50050553e0172df0,0x105502e42e5451e0,0x455545100114142e,0x21201e121e011155,0x5053c2df50219090,0x15001101101e141,0x114e010100100110,0x54df084e011e0100,0xe08cbcb8007b0407,0x14e049f4e0801e51,0xf000207d2df51e01,0xdf90020221e06f2d,0xa2df2e02200903f2,0x6e0540df2e01e50f,0x2e154459e404fe05,0x1141054484055e14,0x14f2df9412122e12,0x4ae14158cb522119,0x1e80040800009fe1,0xd40df4e0801e51e0,0x2022e020500013e0,0x52e09c2df0209090,0x40cfe0f40df2e01e,0x55e142e14154459e,0x22e1211410544840,0x43e1588521919121,0x7ba04fe143e145e1,0xb444b4dfa444b4df,0x47b4a7b45b4dfa47,0xa4e4cb4df7ba7c44,0xa2dfa2e2dfdc2df0,0xa2a4418b18b4408d,0x94942a2adbafe2df,0xb480b2dfec2df82a,0xf1d2dffc2dfa48b8,0xf447baaad1df9d1d,0x80d2dfa48b8b4a53,0x4a1e48b48b4a44aa,0xba4b4dfa447b44a4,0x7ba1e4a4a44b4df7,0x1b2dfcb84e49d4df,0xaf2dfcba48bcb4cb,0x7bcbcb7e1dfbd1df,0x5e2dfcb08cb42f44,0xdf40cbeb2dfdb2df,0x7c8b1cbcc2df4bc2,0x4a2dfadbcb2a4411,0x51df494227bcb2cb,0x48b8b42cbe51df9d,0xb4cb44cba85d2dfa,0x1e4cb44cb1e48b48,0x401e1413e0404000,0xe01c2df0ed2df5e0,0x12e01e10008d2df1,0xf9002022e02016e0,0xfe01002200905f2d,0x1e5043e080a4a40a,0xfb2df01e2df5e080,0x17e07b2e01e53e0,0x90902022e020500,0x5b4dfa4a8408fe02,0xdf8a45542e044040,0xdfa8808804004cf4,0x455488da2dfa5e2,0x7ba0dd1dfcd2df,0x9f2df005050444a8,0x5159d2df4842e080,0x2a208adba2044118,0xe0500505502a9090,0x48438837b4df6681,0x5dfc15dfa4641b6a,0xbb33bb66855800d1,0x2dfcb80009b2df08,0x809b2df8849fcb7a,0xaa2dfdb7cb443e80,0xe2df2411444cbdb7,0x49892249f2882df7,0xe2df3e2df6085582,0xdfcbcb8cb00cb064,0x5e2dfcb480880ec2,0x5580e2dffd2df4cb,0xf30df4e2df3e2df8,0x2df09c2df0cb00cb,0xcb5582e0ab2df2b,0xf0049fcb0ed1dfcb,0xdfd40df2b2dfcb12,0xc2df5058d2df0ab2,0x1548049f049f3e03,0xdf1f2dfcb204cb15,0x249fcb20982df782,0x2cb261df9dbf0902,0xb6a1d1e050050550,0x3b0db4df8b4dfa61,0x6741d4261e12203b,0xd1e2db555dfa4647,0xe8f222cb8a2dfcb1,0x1d0be2df044f1e2,0x621e14c2df07e2df,0xbcb741d4227f2df2,0x1e2dbba2df74cb4d,0x24257f1e2e8f21e1,0xa5df0a39b4df83b8,0x7330281e1223300c,0x2df0233233040470,0xf289a2df9e2df8bb,0x3e020d3f7e2df07c,0x2df2821e12e20221,0x404db07000228f,0x7b41e20201101e20,0x7baa4a4ab4dfa4cb,0xb85b445b7771e4db,0x48bcb1e4cb4b2dfc,0x447b5bcb2e1dfcba,0xdfdb07db7085b04f,0x89e2dfa48b8b42c2,0x8e2df4db45b445ba,0xadb72a4711db8b17,0xb97227b5b274a2df,0xb8b48b427b3f9db5,0xa4a845b445b5b445,0x54000304a30bb4df,0x808805b005b77745,0xdf0455488db7db78,0x8007b5b03e1dfbe2,0xf4845e050504445b,0xb72047118517ae2d,0x5027909025b208ad,0x2dfcb1d1e0500505,0xf01d2dffc2dfcbaf,0x7f2df21e101dcd2d,0xee2df4cbdbcb41d2,0x6b2dfcb01e2fe2df,0x14f6e2f8f2e21e10,0xf2dfcb001e210102,0x5e26c2df5c2df001,0x71df8e2f8f3e25e1,0xdf85d2df822ebf22,0x1e10009f2df000d2,0x40db00028f2df2,0x21e10cb2df1e01e2,0x1f2df00025e1df1e,0x212e0201e20025f0,0xe200101000ce201e,0xb49d4dfa7b49e203,0x4cf4dfa00cb4dfa7,0x3e2df05e25e1007b,0x27f2df2221e1029f,0x7db73d2dfdb228cf,0x202f1e28c2dfdbdb,0x22828f2df2221010,0xe27c2dfdb00db700,0x1de2dfdb11221214,0x4224af2db01fe25e,0xe241e1484847b47b,0x148e6f4e2df82441,0x80f447b2db77db41,0xb42442db77841142,0x5b77b22112db171d,0xa41b7ba28e1df2db,0x1dfdf4dfa3072df2,0x7224a2dfa3a89fbb,0xd1a4ef2df2a7db77,0xba0ba6b5b7774a18,0x3df1b303df6b5b0,0x1bdb77403dfdb1b0,0x1b1ba1b8d1b503df,0xb1d0df5b1ba8e1df,0xdfdb77db5b11f1b1,0x3dfa103df8d8d603,0x3dfa272df803df70,0x5b1d0df1d0df5b20,0xdfadbdb77a7db7db,0x8d8da75b75b774a2,0xaa5b5b650df8d5ba,0x3b4dfa881ba885b,0x30037228a30488a3,0xb5b7774a15154820,0x808806b5b0b00b06,0x903df085588db778,0x800fa0df5b09e1df,0x80050508007005b,0xdbdb77075781e080,0x505507005b708a,0x7144415c17741e05,0x477b448484ac6641,0x445b445b8b1e477,0x25cac241144eb088,0x84acac444eb42992,0x48544a1e45c44844,0x5535858151485151,0xb005335550058583,0x524581115548845e,0x5eb5805eb0299225,0x356580005501e500,0x8151465151485355,0xeb0553355500565,0x50ad50eb55eb5800,0x5251151458488455,0x505522b95922eb25,0x7748484eb6640005,0x4441eb17741711e4,0xb1e4eb445b445b8b,0x45ceb48480804ebe,0xeb28deb2411eb11e,0x8544a44422b94922,0x85eb5cd3df558854,0xb54b555335055055,0xdf54b11558b4beb8,0x4b512b2b11551b03,0x3313351512e54b55,0x355cd3df55385485,0x533505505585eb53,0x1115540ceb451b55,0x512b2b11551dc59b,0x5eb2e5eb51b1e51b,0x1332e1314115112e,0x1e5131311011102e,0x57e11e58b511151b,0x14bc3b4555d03df5,0xdf1b08fe11e5155e,0x3df8505fe1411074,0xe18b6668b651b6e0,0xe11e651b651111b5,0x38504fe1456511b5,0x658853355da5df55,0x1b55533505505585,0xdf1e51b551b562e5,0x11554f1f1b455d03,0x52b111b15511b561,0xb302222e5eb12b2b,0x430c03dfebef4dfe,0x25e1447a03df7eb4,0xeb06b20b20b26b6e,0x23e14113dfeb40eb,0xc101104080265f7e,0x506fe21e1dc15e2d,0x53355da5df553833,0x5335055055856548,0xe51b551b61e51b55,0x8bbc1b8b55313df1,0x111b15511b561155,0x1512e5eb12b2b52b,0xdf4b5151004df9b5,0x35536a3df51b5383,0xdf55533505505585,0x4581115547745513,0x513df512b2b11551,0x114e584e500f5855,0xae142e182e11b114,0x59e1474744554455,0x14545145e11e4588,0x57e142e151150afe,0x5713df555613df1e,0x57551e155e11e455,0x51e1813df155e157,0x3aa4df56506fe11e,0x651513355ea5df55,0x715df615df51511b,0xdf55533505505585,0x13df55fc58555513,0x847741e5713df555,0xb11fc15515115145,0x7b44e565512b2b52,0xdf07e21e104807b4,0xf5e21e10913dfa13,0x2fe21010285]) (by decide +kernel)
def n41_d8_3 := decStates xRoots6 wBank 10 48 [0x3034bf34c7744877,0x80697e0981a5b80,0x2cc7e1dc00034ab0,0x65f8065117e000fc,0x2cbf05c0b2ec0302,0x597e0e8165f8260,0xb2fc3b02cbb0d4,0x38165f83c0597e12,0x2002cbf0600b2fc2,0x1ba0597e0a8165f8,0x70880b2ec0402cbf,0x7e060165f8460597,0x2687f2987f0240b2,0x6020f45f8186f97e,0x7c041c8bf00c722f,0x3d8123917e060e45,0x822fc03208bf44c,0x7924378184e17e02,0x3f00d202fc03284b,0x17e0b8065f806909,0x32f41d00cbf04c03,0x760197e1a80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_3 : LevelN true n41_T 8 n41_d8_3 := n41_g8 (decHints n41_P 3150 [0x8b5b13df1b502fe1,0x8b775195f5e18b77,0xd13dfe13df518fe1,0x75154f5e18b778b5,0xdf9b020204fe18b7,0xb0183df4b0202104,0xdd3df0034a3df01,0xf800fc3df1c00330,0xdf00033000508b3d,0x200251154aa40023,0xe02c00023df02992,0x51e0f13df0bc5bc2,0x14df2e0154df5000,0x503038e0332e0306,0xdf9e01e58b50101e,0x12e04bcbc4000223,0xae0123df0bc02fe0,0xfa5df0038a4df06,0xdf02021b60202330,0x335df600515df415,0x3300050825df800,0xdf00fc000023df00,0xa400223df5000023,0x922fc200251154a,0xe0623df0bc5bc299,0xe2495df2219e2051,0x1e10f13df623df01,0x423df20f20f523df,0x23df10110221f1e2,0xf11e2323df020f01,0xe12f9f5e21e1723d,0xb5823dfa23df504f,0xb775175f5e18b778,0x23df51e1db14fe18,0xdb77db1e15923dfb,0xe1db7752e163f1e1,0xb8884881db5e1db3,0x54b89b4bed3df4b4,0xf0cb3df84b5bc3df,0x6882c332c04beb3d,0xc8c23df84b774b86,0x85ba4bd23dfa84b0,0x2df4b3b4b86685b8,0x37b74b75a2df1c37,0xdf4b1c3884843373,0x5581b1b331c4bed3,0x2c332c01cfb3df08,0x47b49b7779b46688,0xba3cfe43dfa48b8b,0xf81b1b886685b445,0x533df3b3b94fbc0d,0x6a2df1cebeb472df,0x3873b374447bdb7b,0xdb7804dfdb7478b7,0x7b41b7b45b75b7db,0x7b47c4447b47777b,0x5b445b7b7b4b53df,0x33df48b8b483b3b8,0x447b5b3bae1df3b8,0xb83b848b8b45b82f,0x45b8b48b45b445b3,0x555c7475b445b5b4,0x8c14df85c32e4757,0xa14df0411443b338,0x48b4bc664133105c,0x5ba4bc1e477477b4,0x4443b48933df5b44,0x33df484448431fbc,0xa22744bc445c448a,0xa38a22a7a7254dfa,0x1abaa33aa924df4b,0xdf66a23322aa2ab1,0x47b4a777a46dad33,0xaa743df4a8b7c8ba,0xe1dfaa3baa5b445b,0xaa0ca8aa3baa5fab,0x66368366854df66a,0xb33606454df08556,0x667b66777668666b,0xdf66343df4667c8b,0x443dfa66953dff43,0x5b5b66553dfbb65b,0x669c0dfbb2e68666,0xbdb68668bbbb8886,0xb7873b7446374df7,0xdbdb7a54dfdb7478,0xa43df867775b75b7,0xf7b67c4647b687b6,0x67bbb5b7b7b6c53d,0x1b68b6461b687b5b,0x45b1bbb67b5b61b6,0xb445b3b83b848b8b,0x45b5b445b8b48b45,0x6665685668b665b4,0x2b2b116e54df1411,0x677677b668686661,0xfbb65ba6053df646,0x6644e65b5b66653d,0x74df66bbbb466446,0x2ab11666063b0664,0xfb43df1e6299226a,0x7766e33df866f53d,0xdf4667c8b667b667,0x6753dfbb65ba6f33,0xeb3b666a4e65b5b6,0x347877b87b337a66,0x3388484df85d3883,0x5d184df0855881b,0x4877784661c88338,0xa8153dfa48b8b47b,0xf881b868865b445b,0x3df1e8cc0df8cc0d,0x7117b74785d888c3,0x15c441b58852e411,0xb115c5a4df144411,0x7774484848b412b2,0x5ba4253df4667b44,0x31f6446441b45b44,0xc45c44e3f4448484,0xa2247a77baa22747,0x11abaa0aba4df03c,0x9222aa0b4dfaa2ab,0x7a48ac43dfafba29,0x5b6648b8b47b4a77,0x9fa6aa6a1baa5b44,0xaaca043df833dfad,0x7ff4df45c33744aa,0x88de4df85c333474,0xf04441115c449b33,0x3df64133105cae4d,0x1f449b48543df673,0x447b44777448b443,0x53df445ba4353df4,0x3df4448485b5b448,0x4bc45c44e3f44864,0xa7a7105dfaa3378a,0xaa33aa5f4df8a333,0x6a23322aa2ab11ab,0xa48a8aa8aa6633df,0xbaa48b8b47b4a777,0x6aaa8aaa88a5b445,0x855666866364b36,0xe686bb33606b25df,0x33df543df3b661c7,0x647b6677766bbbb9,0x5b5b66a82df6a68b,0x2df66eb5b58fbb66,0x7bdb7b870c74447a,0x35dfdb7417718b77,0xbeb85b75b7dbdb7b,0xe3f47b47b1b7b48e,0xce1dfebac47c8b8b,0xf845bd4f447b5beb,0x8b8be3f47b48a53d,0x75b445b0c80c847c,0x53dfd53df7b7b477,0xe3f45b445b0e7b4e,0xb7b47b45b7c8b48b,0x74a0a80445b445b5,0x4224747355df4a22,0x429922aa2444111a,0x44a4a6113df6444a,0x4477b44747448488,0xb445b8b1e4a44e3f,0x1666063b06644a45,0x5df6626555df2eb1,0x83b4e6a2e6299214,0x8a2df66ebb33df66,0xfb8b66477b667676,0x85b47fbb665b5b66,0x281183b3b34b4b38,0xf4b6d00726d655df,0x2332006d74b7c65d,0x83b3b8533dfc33df,0x6243dfee1df043df,0x3b3b67f490df63cf,0xaaa8a8a33df643df,0x6d0c0c490df490df,0x77b3b473b749a2df,0x225b445b888b48b4,0x3df205df163df302,0x7b77b4430033dff2,0xb20b26b6e25e1447,0x63df263df06b20,0xdf7e21e1447b7b44,0x15e2101040802411,0xdfeb3844404fe21e,0x7b1438233dfeb305,0x4418b18b741477b7,0x1cf8af855dfeb2ac,0xb7b0b40b46b7b2eb,0x1e47b7b448ebeb86,0xbfe1dfebac448b8b,0x48847b77f447b7be,0x84480c80c848b8b4,0x47b7b4463df7b2e4,0x7b447b1e48b48b2e,0x2002501060006060,0x45df603031b60303,0x61e0600060029920,0x6601e57676000303,0x64b36336033035b0,0xc25df08556664663,0x661c5e686bb33606,0xbbbb763df863df4b,0xf6a6bc681b667766,0xdfbb665b5b66b82d,0x87aa2df66eb5b461,0x8b4b8b7878b9b8b7,0xc088553883eb81b8,0x447746655833808b,0x512b2b110ceb1411,0x585880c8ebeb8566,0xb6676736831e681c,0x6bc086558b667678,0x81e6555656bb3360,0x467767466bbbb886,0x2b1161c82df61611,0xb01e6865656142b6,0x6676721121611063,0x16629928b667678b,0x62e16eb56561e161,0x161e162e17676746,0x181135530c83b814,0x57578b58b0072112,0x50c10c80c5233200,0xe182e151e15150c6,0x78b71e152e174752,0x3df1b5be1578b78b,0x7fe1611df9e15c6,0xb0202404df9b0202,0x30a3df01b0b73df4,0xdf1c03300fd3df00,0x6000330005050e30,0x9922002511547740,0x6005082e02c00602,0x2021b60202300360,0x50f30df60e05df60,0x600060003300050,0x251156776005060,0x506002990922620,0xeb11666063b06226,0x6299246626555df2,0xf66f63df3b4e6a66,0x676ba2df66ebe63d,0xb66fbac665c1b667,0x4fe25bb5fbb665b5,0x7b40073df173df00,0x2711df1e21e147b,0x5e21e11e21010408,0xdf88c93df3b874b8,0x80c3df08558883e3,0x3df84b84b8883380,0xdf4b48b8b4448897,0xb88448773df4b873,0x58673df84b84b884,0x3e84e3df8855515,0x84b558338081c3df,0x85f73df54b4884ad,0xb5ab55ab54beb544,0x8e73df84b84b584,0xf00b93df3b040f4b,0x8000d3df1c005e3d,0x500cc3df5001b3df,0x4b000330004b3df,0x4b5115483dfaa4b,0x4b029922200583df,0xbdb84b4482e02c00,0xb74b434b33448774,0xb704df045544487d,0x883f3df1b881e304,0x85583338c93df3b,0xb8334b2e3082c3df,0xf83df34b338334b3,0xb334581151154588,0x458111554884ad34,0x31e5855581e30550,0x34b2e30550335858,0x5535335334b583,0x4b180df04b22033,0x58aa834b3322040f,0x2200624df04b2511,0x3b004f3df1b001e3,0x1c00380df30b93df,0x500ea3df8001d3df,0x4e3fa3df500dc3df,0x330332c3b0334b,0x8333574df3a93df3,0x303b9b0885588866,0xf3dfee3dfce31b5e,0x1b6065581e67e31,0x93df6065581e31b3,0x305501e30fa2df81,0x746688674df83b5e,0x9b3b9b3b48b8b447,0x88838831b85b445b,0x33388083c3df0855,0xdf81b88866810f88,0x393df83b81b1b293,8]) (by decide +kernel)
def n41_d8_4 := decStates xRoots6 wBank 10 48 [0x7078032fc2400cbf,0x7e0c0065f8280197,0x2fc7b00cbf080032,0x65f9b20197e58006,0xcbf088032fc0400,0x197e408065f8ba0,0x4032fc2e00cbf098,0x30065fae40197e11,0x5e00cbf1b4032fc5,0x180197e0d0065f9,0x7000032fc0900cbf,0x7a000065d8140197,0x1fc0900cbd010032,0x65f9623f8663f99a,0x5cbf078172fc1d05,0xb97e0202e5f8400,0x172ec0905cbf030,0x197a318ff3e8f600,0x132fc0404cbf0d41,0x265f8180997e130,0x404cbd000132ec00,0xba8fe048265e80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_4 : LevelN true n41_T 8 n41_d8_4 := n41_g8 (decHints n41_P 3637 [0x9b141144664662e5,0x838835512b2b113b,0x833388084c3df03e,0x81b51b58566510f8,0xdf03b888593df83b,0x1159b663b0600974,0xf0031b0299220025,0xd3df1c0033002e3d,0xc3df5001a3df8002,0x3331e05a3df500e,0x1b693df006010f0,0xb3634482e02c01b0,0xdb79b46688343774,0x94df3c48b8b44487,0x31c85b445b3c05f7,0x5588833683e3df86,0x6688338085c3df08,0x693dfd93df8881b8,0xdf888f93df888dcf,0x3531153134488e93,0x81119b4488481b55,0x5512b2b110ceb144,0x3e833884e3df883,0x581b58338086c3df,0xf8880c888eb8551b,0x322082a3df83a3d,0xd01b0032340f04b3,0x4df09b251152daa2,0xeb0df0299222001b,0x1c0033005e3df003,0x50493df8003d3df,0x93df001b00330005,0x2c0001b293dfd,0x89b89b881e07a3df,0x8b4c23df84b84487,0xb8a1df9b483df48b,0x8831b3889b884489,0xe3df88838389b9b,0x38087c3df08551e8,0x5ad89b5580b3df83,0x3df54b5448488415,0xb5ab55ab50c9b5b0,0x38389b9b88353589,0x88c3df04e80c888,0xb3df8810f8833388,0xb09b008882b3df83,0x9baa773df980df09,0x9296f04b02205115,0xc9b0031b3009b029,0x3032e3df00302,0x4d3df1c1e01e3df,0x330005050d73df80,0xb085588668333000,0x34b36331bae304b9,0xb81e34b34b34b34b,0xd82df1b0855881c1,0xf6b3df2e310f31b0,0xf89b4488eb552b2d,0x4448233df84be35d,0xceb1448111eb4477,0x1b858eb512b2b110,0xf8838ebeb8eb88eb,0x85580c888383ae3d,0x88ac3df9c3df808,0x3df85588338073df,0x6e3df0088bc887b,0xdf04bf35df09b220,0x251154774220033,0xb0006e3df0299220,0x3df00302c0063df1,0x50d40df81e0303be,0x6688000803300050,0x4888774b973df84b,0xbaea1df9ba8eb9b8,0x1b39b9b86685b885,0x4b31b34b4b9b9b83,0x2df1c4b4b9b9e3df,0xc0bf2df9b085583b,0x888477466882c332,0x445ba3b9ba48b8b4,0x1b8881b81b86685b,0x1b1c9b3b4b31b31b,0x5ab3df81b4b2df1c,0x3df1b08b13df51b,0x2c331b310f2c1b00,0x4488487774b43633,0x4554888774b771b,0xb83362e304bc45df,0x1e34b8884b1b8883,0xf8881c3334b38838,0x4b08d13df585bb3d,0x204aa40eb001e308,0x3df04b455df09b2,0x299220025115220c,0x302c0eb1b000eb0,0xdf083e0303ce3df0,0x580913df087d3,0x59b5500050330005,0xf73df54b8b0c9b8b,0x2b2b115514585115,0x59b835359b559b51,0xc5585eb55535355,0x45655533505505e5,0xb115518585115466,0xb585551b556512b2,0x59b3df5855535351,0x5503e5c63df51c5,0x434b335335310f55,0x1545885811155488,0x4b2e305508581151,0x834b858558585833,0x33558558355351e3,0x456551e305503300,0x1151154585115477,0x56512b2b11551458,0x8555353500f85585,0x533505502e58555,0x23df9b873df9b9b0,0x83df04b9b55eb9bd,0x2c2000d2fc4f4b5,0x1b39b9b09b9b02c0,0x3dfde3df4b9b9b03,0x9b31b9b1b34b9b0f,0x9b85b2df8d3df4b3,0xf2c9b4b4b58581c8,0x63b66002c339b310,0x23b9b29b113b9b6,0x1b01b0660299200,0x1b61b39b3b1b1b00,0x86b2df9d3df4b363,0x1beb0df58581c81b,0x332c331b310f2c1b,0x4b2511584b6d834b,0x1b2202200a75df0,0x4b4e322040f04b1b,0xb0004b1b0003b033,0x3e353534b34b334,0x550084b0001e303,0xc7b4673df66003e3,0x47b40b3df771c771,0xc4b266f955df2411,0x9b774b779bb83df1,0xf06602992705df1c,0x3df393df1c1ce93d,0xc1b1c1bba3df1c9a,0xc00afe30df893df1,0x72dffe3dff83df01,0x1c557b3df4b34b35,0x2c000e6f29f808,0x85db3df1c8bcbc2c,0xf2c1c88823df1c5,0x57e3df002c331c31,0x2b3df111554ecec4,0x5d83df54b2552dc5,0x992b05df59b11511,0xf52a3df057e3df02,0x5500500f1b55da3d,0x5855ad3df5bc5353,0x310f1e52e05051c5,0xe3df6b3df0005335,0x5156ce73dff30df8,0xf8d3df206c3b3df1,0x83df20a4f5bf795d,0xb3df71c71cc83df7,0x22c909022c805df5,0x3df08e3df6b3df00,0x593df553a3df019,0xaa3df02f1df9d3df,0xdf793df1c1cca3df,0xcd5f00e30df2c993,0x2df02f3df0050502,0x52e0093df01c0067,0xd3dff13df05ad3df,0x5923df51c56d3df5,0xe0e6fd40df29f500,0x32c88f00e30df2c1,0x9bad4b9b664b6b3e,0xbb9b4b9b4bad9b4b,0x1b61b1e6333bb1e3,0x61b331bbb61b61b6,0xf1b1b61b61b61b2e,0xeb61b331bbb6e82d,0x3df66e3df6513df6,0x3bb6ab2df9b2df8e,0x23dfeb7e3dfeb63,0xb333bb33bbbb33bb,0xf4b0e3df4b9e3df4,0xde3df2045f0c5545,0x2021e3df04b0f3df,0x2c222e3df04b1b4b,0x33df3bf93df2c1e3,0xb7a3df03b550c3b5,0x4b0005f1df4f1df3,0x3380df2c01b04b1b,0x3df00c550c2c87f3,0xb2dfbb2df2f3dffe,0x502c332c04b4b00c,0x3303335335055005,0x3df79b488e303300,0xb36b35e25e1487e2,0x3df9b83e36b30b30,0x32ce3233e21e1863,0xe31e21e33e21e15e,0xdf79b444e3df3dfb,0xb204415151e47133,0x20b4f5b1dfa55df9,0xb330b36b6b4a0df3,0xe3df3df3336b30b0,0x4455444733df9b41,0x34a0df306f1df9b0,0xf55dc44e3ef3dfde,0xcf3dfaf3df04613d,0xf3df501e301c2df4,0xb77b4401fe30dc5b,0xf9b204415151e477,0x209b1df8b1dfb55d,0x43e36b30b30b36b3,0xdf9b04554447b7b4,0x455404fe37b307f1,0x1e307b4304df7b0,0x404db082205e3055,0x115333a3b83b8220,0x1e32200724df0825,0x400db700303b03b0,0x34b3e345008b5004,0x30333a334b3b03b8,0x4874df03b220003,0x1500063b663b2204,0x33b02992200251,0xdb7003300b04df,0x331e045008b50044,0x3b03b003b3b7b003,0xdd4df02d222e0600,0x84df1b1b2d220404,0x99220025115000ac,0x400db70030034c02,0x3df2d03300050504,0x3e0a00d1f0003b83,0x36e84df3b861b688,0x33db4b8464767484,0xb3e308d25df08558,0x3634b334b3b83334,0xb74b7448334b3833,0xb0f82df4b045544d,0x63b8604df2e37b34,0xdf2eb113b00663b6,0x41b63b43b423bc55,0xb2992405df3b3b46,0x603b3b0003b00e3,0x43b41d6cf4b34b36,0xb3b4c5454db3b747,0x83b85b333b37b5b3,0x5df082511533383b,0x4047072202200b7,0x4b03b03b84b2e322,0x33353338334b04b,0x30551e0472e03303,0xb7b4ed4df7b7b43e,0x15157b4777d84df7,0x7b4895df7b206c4,0xf025b909025b0002,0xf045540f83df604d,0xb77504dfdb09cf6c,0x505b97f007b5bdbd,0xb52e0db30732e050,0x5db577db48b058,0x7db007b5b1e04445,0x33e21e11e37b47b4,0x1e2de3231e21e15e,0x7738487b1b34b5e3,0x14b19b48381e7387,0x9f4be55df9b24b48,0x5b0b80b86b5b29b8,0x4df81b84b1b1b86b,0x4df8eb1b88db77f0,0xdf5b1bef1df1b01,0x3e81e785b1af884d,0xb4b772df8114df4b,0xdf8db7878785b885,0xbc8bc875b75b72c2,0x53535b885b5b885b,0xad5e305503335e58,0xe3024df54e3116e3,0xdf305501e5851e87,0xe301e501e51e3990,0x5655587e30055001,0x815146515148531e,0xe34b3e3055033565,0x33383834b334b582,0x5848841e35353335,0xe3134b0550511514,0x48b43b6643300552,0x453b57747751e477,0x483b5b445ba4bc44,0x4838343b3b1e43b4,0xb11e45c3b483b484,0x13b0103df3b04113,0x5653b44bc4133431,0x3b52112005653b11,0x53b2992555461e54,0x1010510003b0113b,0x15353f14df3b5311,0x2e143b1005c43b41,0x654133531113b100,0x5557757757b45115,0x754452211bc15200,0xd14df29925557757,0x3b714df1445c5c45,0x1110105050513b5c,0x100041402e15353,0x2e1441bc011010,0x5556c51335311141,0xdf15121e0111556c,0x75756c52210114a5,0x14df502190902155,0xdf01101e16c1505e,0x11514df5c5c814,0x10100100110015,0x23df0101113e0505,0xe041111e02e16c11,0xf55855ad81500111,0xa5df15815ad8a84d,0x51e32e533358581d,0x5ad88933df3b8333,0x5002df3b58d03df5,0xb84bb2f33b90df4b,0x3df515ad88763df4,0x92dff14df4b58131,0x33b90df4b5192df0,0x14df585584b561df,0x33853c2df8e14dfd,0x1e35223df555ad58,0x3335e545f553355,0x2210111202101512,0xf18a33df3b811e31,0x102df11101e145,0xe153311505f14df5,0x1331055001e102,0x11e310101111e011,0x5553503300330333,0x3155757545111354,0xb16b122e12132e1,0xb8b5551b556b10b1,0x159e1224df18bbc1,0x1afe11e5]) (by decide +kernel)
def n41_d8_5 := decStates xRoots6 wBank 10 48 [0x52fc3b074bf5d87f,0x3a5f8080e97e0a03,0xa0bf0b81d2fc260,0x45d81c3f8503f818,0x352fd221fc0003,0x100765f8001a9760,0x4000ecbb0243b2fc,0x48485fcfc3f9a83d,0x90bb000242fc0,0x3c5fcfe3fa603f8,0x73a47f0b81e2fc14,0x623f80008176080f,0x30272fc2609cbf4,0x20004e5d8001397e,0x7c0909cbd010272f,0x3faf23fad83e8fe3,0x142fc20050bf150,0x48285f8180a17e02,0x2e050bb098142ec0,0xf66a8fe000285d8,0x114]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_5 : LevelN true n41_T 8 n41_d8_5 := n41_g8 (decHints n41_P 3654 [0x1e73511155455545,0xb122e12132e13135,0x24df556b10b10b16,0xe75159e147745553,0x4df83b26218fe151,0x3b3b663b46828277,0x8b3b44487db73b48,0x3aa5b445b884480e,0xf8c82ab11ab88388,0x228333822288824d,0xc883b880e3ba3ba8,0x262cd4df63c24288,0x483c884df663c448,0xe8b3c44487db73c,0x883aa5b445b88448,0x32283c2ab11ab883,0xdd202df3c8aa3b23,0x1b60083c1e83c1e8,0x6020230984df3b00,0xdf600e2f4b02021b,0xdf5008e4df800435,0x4b5e33f4df500235,0x34b34b334b3b0333,0x2051158aa81e3035,0x3234b2292df04b02,0x77a43ba3b66a002e,0xaa27277a2a27b4a7,0xf4a8b7c8ba49e4df,0xaa3b5b445baa4f4d,0xaa4b3a33ba3baa8a,0xb11a1424dfab3ea8,0x22a2203dfaaa22aa,0x7700303b060233a3,0x8a02027702028400,0xa8a83e38500bc500,0xe303a3a1e3a3b08a,0x51151524df5a001,0x60221b1e3280a022,0x9b29b113b9b663b6,0xb01b66299230023b,0x61b09b3b1b1b0001,0x5c2df534df1b601b,0xebe63df1b1b334df,0x602df1b502df51b5,0xc7f01b0180df2c1b,0xe1b302021b34b2c,0x544b49b74b79b44b,0xb980df9b3049b151,0xb00b06b2c3040f4,0xdf1b04b1b1b06b2c,0x55eb1bb33df1b134,0xf502df1b234df01b,0x5f00180df2c0602d,0xf0050504b04b02cc,0x5eb2e0872df0734d,0xdf634df434df0eb5,0x2c002c06c2df4c2,0x83df4b1e05005055,0x684df3b1b4b1b3bb,0x83002022db738777,0x7b444df304815154,0x5b0b00b06b5b3048,0x4df04b844df4b06b,0x5588db77e34df8a3,0x60df5b0702df3b08,0x870077005be4f006,0x72df0a44df005050,0x2df8db7075782e09,0x500505507005b07c,0x4dfc83df883df1e0,0x73df473df4e4df14,0xdf777784dfd34df5,0x6c244df15156c414,0xb1df895df544df20,0xb909025b000207ba,0x3df944df344df025,0xf55f34dfb34df009,0x802df644df0c34d,0xf5bdbdb77044dfdb,0x50505ba7f00660d,0x7000a72df0b44df0,0xf05744df52e07007,0x5db577dbdb323d,0xb5b1e0db7c2dfdb5,0xb555d83df57db00d,0x3155757545111551,0x301e130300202211,0xdf506b10b00b06b1,0xf18bbc3b8b505d44,0x5001101101e1c44d,0x1001100110050501,0x101e101e12e010,0x62e011e010011001,0x11007b61e0773e0,0xc75df002fd4df50,0xdf60303770303220,0x2209575df9021e4,0x3030353e06e6060,0x806001e500a34df6,0xf06602e5865054e0,0xf30df0003303960d,0x200e4df51e0114e0,0x1e0221e05a5df000,0x3e4df2e4df1e0db7,0x220090f95df90020,0x61e01e50193df2e0,0xf6e056e0960df01e,0x54df500055e0b34d,0x960df2e083e01e55,0xf0aa445df8c1b1e0,0xb11ab3c1b01bca4d,0x21b9991b221b8c2a,0xb78c483b3b81b8c2,0x5b6648b8b4448c7d,0x1ba1b293df1b5b44,0xb3b1b1b68c1b1b6a,0x1b5df8833b88c8c3,0x55df828118883388,0x4b80062288e75dff,0x33382008486d65df,0x60e3b83b883b8228,0xf883b83b3e83b63b,0x88b48b474748b54d,0x5df8067775b445b8,0xc416147b6087b650,0x27b7b6995df7b266,0x5df97bbb25bdb7b6,0x93df68227b5b960a,0x6b02df68c68b6463,0x67b5b6db77954df6,0xdf848b8b45b2afbb,0xb445bdb7788c8b54,0x77db48b8b48b8b45,0x45b4445b445bdb8b,0x7b47db5b77b5b5b4,0xdf07e21e104807b4,0xf5e21e10493dfc54,0x677702fe2101023a,0x6373387463846883,0x5df8264816184648,0xb0b8bb6b5b288616,0x888686b6b85b0b60,0x1b6868671b777866,0x785b8bb61b5b61b6,0x7878785b885b6e87,0x5b1e875b75b788db,0xf583115b885b5b88,0xf18212e833552b5d,0x5df580052211f75d,0x22133352005456e6,0x5153b653b1e183b5,0x154e154654e151e1,0x7767767b6606803e,0x11085df162167b66,0x4df6677677646622,0xe62219675df962ad,0x5654565611e61112,0x65e1467e14163e18,0x5df8051e14161e1,0x16c12116c1056c66,0x6766c6221e17a5df,0x5df96c121bd4df67,0x5593df652211911a,0x1f4f1e11e66e16c1,0x16c8e1c34df5656e,0x88351e1e9f5e149e,0x31e1467676463546,0x16b122e121181313,0x656b6b110b10b0b8,0x6518be1811e65888,0x354684351bfe18b5,0x122e126e1461e746,0xb6b110b10b0b416b,0x514be161e7658656,0x6145df6614fe1477,0x8866c94df594df1e,0x68b8b664667db766,0x5b664bb65b3c6446,0x611ab6603b60667b,0x6693df6299223c62,0x3c66eb3b6663c4e,0x70033003b5df0036,0x6020277020286007,0x3331e08500bc5008,0x61e0606003e65b00,0x1151f54df561e060,0x301b00299220025,0xe0db71e030020220,0xdc51e0111e07b41,0xb006b02003033002,0xb2e06b6b000b00b0,0x1b2e01e51e6001,0xfe01e57e05ae01b0,0xb6905df1b3677704,0x1b627221b74631b1,0xb1b2641b1611b464,0xb1bbb6b5b21b467,0x61b6b6b1b5b0b60b,0x7771b66893df1b1b,0xb1b61b61b61b671b,0x5b1bbb61b5b6c8f1,0x9b3b9b3b9b3b779b,0xeb5b1b1b5b3b9b3b,0x8c2dfdbdb7db7db7,0xb8ceb8ceb75b75b7,0x75b1b1b5b5b1b1b5,0xf6a05df864df0677,0x18c6c60364df573d,0x964df266c564df16,0x64df628c7b6995df,0xdf9b64dfbb25bdb6,0xdf22a60df5b962a5,0xdf793dfd64df6264,0x68c68c6464df6993,0xf66bcfe02dfe64df,0x60df5b7db777664d,0x8c764df5baafbb6a,0xdfa64df8c514df8c,0xdf5bdb77db8cb72,0x4df8c8c5ba60dfa6,0x7dbdb423df8c8cc6,0xfdb5b8c8c5bdbdb7,0x5b5b8c8c5bdb8c2d,0xf1b351117db5b7db,0x6767646351b6c05d,0xe12111b121221e14,0x10b10b0b1b16b122,0x1b11e651b656b6b1,0x16fe18b56511bde1,0x74df1b84774661b8,0x445ba83ba48b8b46,0x81b8881b8868865b,0xb883b8383885d0df,0xf1b08551b51e85d1,0x383270df81b0303d,0x50103b060001b083,0x2992974df1b02002,0xc0df01b0001b2e06,0x80003031b6031e04,0xdf01b1b01e55d81b,0x773e01c003303270,0x3200250107b41e0,0x2a74df5d03037703,0x4df85d5d80006299,0x4e0270df1b5d1bf7,0x54e0808001e50303,0x70df05d802e58850,0x3e0e30df00033032,0x700022e02050001,0x20909020b74df00,0xdf1e01e52e0584df,0xdf0264df5d5d084,0x84df5000506fe027,0x270df2e083e01e52,0x574df1b331b331e0,0x65581e6ae3ad6e3,0x5581e61e31b301b6,0x1b30392df1b1b606,0xf8584df6065581e3,0xf7e305501e309c2d,0x303324e356e3380d,0xe01e58c33df3b83e,0xf30001b000312df1,0x1e37e01e51e3790d,0xe2f3b30222ce35e0,0x73b4c74df3040f3b,0xe2325e143b7333df,0xb06b20b20b26b232,0xdf0b93df3b984df3,0x21e13bd33df3b884,0x103b03b022b7f9e,0x2fe304fe21e17e21,0x1e21e18e33df1b80,0xe21e33e21e11e323,0x5151155354555e31,0x1515354575755535,0xb50b56b522e52535,0xb42e5a84df556b50,0xefe5d90df8e54bc3,0x43873bdb3b384441,0x8b18b443477b77b3,0x465df3b2b84df441,0xb7b23b3c1df1c1df,0xdf3b86b7b0b40b46,0xb7b448c93df3be84,0x3bc84df48b8b4447,0x5af441e7b3b412df,0xb848b8b448847b7b,0x4df7b2e484483b83,0x48b48b2e47b7b4d8,0xdb3c62247b447b1e,0xdda4df0aa22743c4,0x3c62ab11ab1b1b02,0x3c29922263c2b4df,0xb73c483c694df84c,0x5b6648b8b4443c7d,0x1bd93df194df5b44,0xd63c294df3c61baa,0xf84df2d094df9af2,0x54df663863662e3c,0x633bb08606558668,0x668666194df5e686,0x46671b766bbbb888,0xb66492df63c68b64,0x6686685b4bb667b5,0x1d62611eb6603b60,0xc2e62992474df662,0xdf6683b4e6294df3,0x661b6761d66eb134,0x67b5b664c8b66474,0x88838836d85b4bb6,0xb600428565df2811,0x2332006484f65df4,0xf84df8883bf93df8,0xf605f6394df512df,0xf1e83c83c5e8870d,0x47484db3b748b94d,0x7775b445b888b48b,0x64374df1b7b66464,0x65b67b4985df6464,0x8b6444661b685bbb,0x1bbb67b5b61b61b6,0xb4f04df1b71b785b,0x5b445b3b83b848b8,0x471b8b7894df41b4,0xb5b7403df1b1b71b,0x45b8b48b471b5b77,0x46347775b445b5b4,0xb85df64646488636,0x7668685bbb65b684,0x6094df68b648671b,0x5b8bb67b5b6712df,0xb445b1e848b8b1e4,0x84788b7994df4845,0x48b475b75b788db7,0x775b445b5b445b8b,0xb4067b4015df6047,0xa95df6246c614167,0xb9625bdb7b6267b4,0xb646e93df6825b9b,0x71b766812df63c68,0x45be5fbb67b5b1b6,0x783c8b94df848b8b,0x5b445be34dfdb7db,0xdfdb448b8b48b8b4,0x5b445bdb8b477a94,0x5b77b5b5b445b444,0xdf115df6302227db,0x61e74630b73dfa73,0x20b20b26b6e25e14,0x161e7600a3df606b,0x10db0702baf7e21e,0x7b404fe21e15e210,0x1b07e21e104807b4,0x21df5e21e101a3df,0x2fe210102a]) (by decide +kernel)
def n41_d8_6 := decStates xRoots6 wBank 10 48 [0x4060bf4647f3687f,0x180c17e130305f80,0x182fc09060bf0,0x6368305b8ac0c16e,0x7c00060bb028182d,0x3f9683f8d63b8e23,0xbfa087fa047fa00,0x17e130405f80810,0x202bc0c080af0b82,0xfe220fe0d8fe048,0x7000022ec021fd1f,0x7e248fe5b8fe528f,0x1fc901fe841fe831,0x3fac83dd0a3fad2,0x346f3a07f2347733,0x5d8185397e350feb,0x152fc8f1ec0029c,0x2a5f8180a97e13,0x28152dc0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_6 : LevelN true n41_T 8 n41_d8_6 := n41_g8 (decHints n41_P 3282 [0x151548461e7468e3,0xf0d1df665df62046,0x30b30b36b3201d1d,0x655861e763e36b,0xe3da0df300912df6,0xc2df8db70757804f,0x87775e305501e30a,0x8463737463648863,0x8765df6284618164,0x5b0bbb0b66b5b268,0x86861e766888686b,0xdf5b6ccf6d94df6,0x5b6e87785b8bb64b,0xb788db7878785b88,0x5b5b885b1e875b75,0x53ad888338555b88,0x8e25df066866855,0x5565551b58bb33bb,0x8488ad1e81b881b6,0x2df1b14461116448,0x88142b82b111b159,0x48b482a4df83a4df,0xf4668b8b44774848,0x1b445b445ba4645d,0x48858541b6446444,0x4111b11e45c441b4,0x42b111b1503df1b1,0xb03b3b01147c142b,0x921112112161d66e,0x11b3e11b11611129,0xb4111ebeb51b53b1,0x1e11b11464e15c41,0x5f5ab5335111411b,0xf58005211212e834,0xc52332005454075d,0x5150c1b50c181110,0x1182e151145f1511,0x3e1511454e154851,0x447747747b440480,0x2211185df142167b,0x174df5c4774771e4,0xdf611145c5c42992,0x14585411b5c1b0a4,0x14144e16c1485854,0x1e143e1441117c6e,0xc1466454851e1414,0x651b657e1074df1d,0xe1456511b6e1411e,0x4a4df146e1224df2,0x811e435483510fe1,0x8851313110111011,0x85185e182e148845,0x8050dfe147e14145,0x1dc12111211e4054,0xa3df2a4df5191911,0x1e11b6e147c7c452,0xc44df6e1458516af,0x142e16a4df17c3e1,0x56c4915df80506fe,0x8a5df16c12116c10,0xf6c7476c6c4221e1,0x4df521919121274d,0x1e16c3e153a3df3a,0xe1464df5c5c1a4df,0x55c51e16c3e1c2f1,0x2e16a4df5e1f34df,0x222127f5e147e16c,0x83dfa15df7a4df30,0x7c77c48b30183df0,0x20b26b6e25e148b7,0x4a3df8a4df06b20b,0xf9e23e18b7c7c8b0,0xf101108b0bc022ca,0xfe21e17c15e2614d,0x5e21e101101e106,0xf33df1b405a3df1b,0xe240802e21df5e24,0x5df9a4df3511104f,0x77b4435383df5cb1,0x6b122e126e14477b,0xfaa4df56b10b10b1,0xbe1447b7b4456a3d,0x8e316fe14585106f,0x5e148b70c79b48b,0x30b30b36b3201e12,0x3e18b7c9b8b3e36b,0xe17c104fe3130110,0xe301e101e301e101,0x848b354888351115,0x211131311148b787,0x6b10b10b16b122e1,0x18be18b888b51e85,0x44863517fe18b585,0x2e126e1461e74635,0x8656b10b10b16b12,0x1477514be161e765,0x30031b00afe14ae,0x535df600654df1b,0x330005050c54df80,0x61b194df0001b000,0x2d1e0501b001b000,0x2001b06251151baa,0xa1ba0029909221b2,0xfaa7b4a777a48a3b,0x445b6648b8b4d54d,0xba6aa6a1baaa1b5b,0xab3ea3b014df0a01,0xa2aa2ab11a1ea4df,0x3003fb0299a922,0x202770202840077,0x94df03300050508a,0xa00061baad94dfa0,0xfa4df5a3e0a0a1e0,0xb222992200251151,0x601e2f64df1bde21,0xe11b666294df601b,0x10103b06021b4e21,0x11e2234df1b01b60,0x1b5e21e11e21e61e,0x231e2322080df222,0xf07a3df1e01e209e,0x1e13b043df3bf84d,0x16e0201e20001b00,0x21e01e21e01e16e2,0x15df6b4df3a4445e,0xb4dfa2438683dfae,0x8b18b44227b47a7a,0x46ba2a7adba2a441,0xdf7b4df86ba0b40b,0x7b4aab4dfa4488a3,0x4df8b4dfa48b8b44,0x7baac12dfb12dfdb,0xabb4dfa4a031df44,0x89b4dfa48b8b47b4,0xfa47c4447b4a44aa,0x8b48b2e4a7b4cb4d,0xf79b488e3a44a1e4,0x48151548487433d,0x40f6a1df980df9b2,0x30b36b6bf80df320,0xf9b883e36b30b0b3,0x4df9b0855888143d,0xdf30e12dfd12df3c,0x4df0855804fe3f80,0xe302d2df82c4df1c,0x3040f005e305501,0x4000700030202,0x6b02030302050001,0x94df3e06b00b00b0,0x4e01e53b243df3b3,0xfe01e502fe0090df,0x25df63d74df77704,0x74636b83df983df2,0x4df4954df62722db,0x7b623c4613c164e9,0x6b6bd60df5b2642d,0x6b5b0b0b41fbb0b6,0x9a3dfec4df6f74df,0xdf6777db766ba3df,0xf63c63c60a4df954,0xf5b6122dfecf0d4d,0xdb5b131dfbb6d60d,0x6c4df504dfdb7db7,0x9c4df3c714df3c3c,0xdfd60df5b3cc72df,0x7db78c4dfdb5bd60,0xb73d2dfdbdb7dbdb,0xbdd3c5b1e3c75b75,0x74df7775b3cdd5b5,0x3dfa83df325df60e,0x13c166cf94df06c8,0xc1dfa95df623c6c6,0xf5bdb664df6267bc,0xf955fbb9622d60d,0xffc4df6084df25b7,0x61a4df6ca3dfaa3d,0x22df1d4df63c63c,0x4df6777db76222df,0x31dfbb6d60df5b66,0x14df3c3c7c4df5b2,0xb3cd72dfcc4df3c8,0xdf5b044dfdb7db7d,0xdf3c3c5bd60dfd60,0xdfdb523df3c3cdc4,0xedb77bc4dfdbac4,0xb3d2dfdb5bdd3c5b,0x5b7db5b5b3cdd5bd,0x5df2d4df351117db,0x7c48b35d83dfab62,0x11121211148b7ab7,0xf10b16b6b1122e12,0xf3d4df56b10b0bf2,0xde18b7c7c8b5da3d,0x314fe18b5bc5116f,0x6558866686331b5e,0x31b30a62df1b1b60,0x8467676463331b8e,0xdf1b1b6204615154,0x30b36b6b1b320680,0x914df6e36b30b0b3,0xf88d4df6065587e3,0x65e305501e304d2d,0x61b6647b661b6844,0x62df1b1b6a68b644,0xb63861bbb67bbb6b,0x6227b6366f3df1b1,0xb16dc41b42671b67,0x26dba762a46111b8,0xb1bbb0b66b6b7bbb,0x48b8b446646b60b0,0x46464bb44bba83ba,0x6bb6bb67b49d4df6,0x44bbbb44bb8b48b4,0x301103e11e66e3bb,0x5e1467676469e31,0x30b36b6b13201e12,0x15e316e36b30b0b3,0xe301101e301e101e,0x146664651b651115,0xf1b1b63511bbe11b,0xb146767646358f3d,0x16b6b1122e127e11,0x45656b10b0b1b10b,0x1e601b6022216fe1,0xb1b630221b9e23e1,0x46767646309f3df1,0x1b20b26b6b7e25e1,0x10108b0606b20b0b,0x766e304fe21e15e2,0xb3001b600655861e,0x51548461e7469e31,0xc62df1b1b620461,0xb0b330b36b6b1b32,0x8db707578de36b30,0x5e305501e306d2df,0x1e161e7601b60222,0x4df1b1b63021b7e2,0xe25e1461e7463020,0x20b0b1b20b26b6b7,0xe15e210103b0706b,0x41e347b7b404fe21,0x37b30322df1b0455,0xb4b95df7b045545e,0x84465e30550de307,0x647b663f3df1b1b6,0x61b61b68b64461b6,0x387b61bbb60e7bbb,0x676337b636db1b76,0xb8b16dc41b43671b,0x2df1b1b621b46111,0xb0b66b6b7bbb26e6,0xb446646b60b0b1bb,0xbb44bb3b83b848b8,0xb67b4ed4df646464,0xb44bb8b48b46bb6b,0xb41e34554bb44bbb,0x422df1b04343df1,0x55054545e38d0df3,0x40e4dffd4df0de30,0xe64e5455e307d2df,0x51532e51b8e51b51,0x5db755757b455351,0x2e5253515515331e,0xb0b550b56b6b552,0xb81e31e21afe56b5,0x25e3231e18443df1,0x602225e31e1de37e,0x1e11e604f3df1b1b,0xb630221b5e21b2e2,0x76764630180df1b1,0x221b22233225e146,0xb0b1b20b26b6b223,0x5e210103b0606b20,0xb0009b6004fe21e1,0x250103b1e09b0009,0x9b03031b60303200,0x30300602992354df,0x9b9b01e57474000,0xf0f05df1e033037b,0x7db1e01e53e0304d,0x20500017e07b0db7,0x20909020db0022e0,0x5577db5000502fe0,0xb7b41e07b2e043e0,0xe10ea3df8e4df047,0x21e104802daf5e21,0x69b6402fe210107e,0x8b449b4449b4489b,0x9b43737743434774,0xba4745df444314df,0x835b5b44945df445,0x5c449b480c444883,0x3df9b04119b11e4,0x604bc13343119b06,0xe010009b0009b09b,0x603032002101d061,0x902e44df9b03031b,0x31e0102209b65df,0x1eb03031f4df9b,0x19b01e1005c49b4,0xdf0af3df60033031,0xb6c4df45c5c40ee4,0xb41e0774e019b5c9,0x32200385df002107,0xf44df5c030377030,0x12e02209775df902,0x2e16c1403031e0,0x144100bc014e0404,0xdf2e03303101402e,0xc4000fe4df000bf3,0x29e0101e11e04bcb,0x9000154df1002000,0xbc7e01ce090785df,0xe01e1411e0be4df0,0x1e012e013]) (by decide +kernel)
def n41_d8_7 := decStates xRoots6 wBank 10 48 [0x5010152f400054bb,0x583bd0c3e8120a97,0x2fc26374bfa1c7d1,0x63f800be176062e0,0x7c7f2d47f1707f03,0x5c0fe238fe3b0feb,0x43e1fc831fc641fc,0x30fe398fe0205e5f,0x7f4787f010852fcb,0x5103f8082a97e518,0x42fc22010bf3707f,0x85f85c0217e2e80,0x10bf1b4042fc230,0x217e048085f9bc,0x42ec0a010bf00,0x48445f8181117e0,0x7b2107b000222ec,0x78b63b818bb97e6b,0x23098bfa247f4387,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_7 : LevelN true n41_T 8 n41_d8_7 := n41_g8 (decHints n41_P 3565 [0xe0cf3df0815df000,0xf1e01e10000f4df1,0x10764df5c5c7c4d,0x1e09a5df0002016e,0x20054df000700022,0x2200903a5df900,0x1e0be4df0102fe01,0xe012e043e01e16c1,0xf9b81e3df3df1e31,0x22df9b085588543d,0xff3df3e32a0df308,0x1e35b5df5e3ad3e3,0x8151588863df9b8,0x92df692df1f4df9b,0x55ad81e32a0df307,0xf4dfee4df08713df,0x4df501e308d2df80,0x83ef3df9e30ad5fe,0xdf1e01e18643df0c,0x130001f4df000922,0xdf1e303322e317e3,0x7e01e145f11e36b5,0xb01fe32e015e01e3,0x3231e21e18b7c7c8,0x1e33e21e17c106fe,0xf3f4df01e15e33e2,0x743df4f4df40fa3d,0xe101102531df5e24,0x1e306fe240805e21,0x301101e18b7c7c8b,0x1e101e17c106fe31,0x9b6a5e301e101e30,0x777a48a8aa8aaa86,0xfaa37377a3a37b4a,0x445baa48b8b4214d,0x1a18ab5ea883a35b,0x233a322a2aa2ab1,0x1b0001b000621b2,0xb0200250103b061e,0x1b60002992180df1,0x5f63df81b8000303,0x3033c0df01b1b01e,0x5f3df0125df1e03,0x1e01e50007f4df1e,0x17e0860df0db77db,0x20db0022e0205000,0x57e079e0209090,0xb2e083e05577db50,0x3df4b4b384df2e0d,0x4df302034b23b0bd,0xb550c3b843df3b49,0xf00e2f4b0e2f3b03,0x4df076f40f4b4bd7,0x4df0a04df4b04b5e,0xa5df00b14df505ce,0x2f0e2f000082df0b,0x563df74b46e4df0e,0x3044b151540c44b7,0x30680df892df1b4b,0xc6b4b0b00b06b4b,0xfbf4dfaf4df00c55,0x4b004b0bd2dfad2d,0x880882e050050550,0xfaa8488683dfa1ba,0x32df3b045544943d,0xa400444a8007ba01,0xca5df0050504400,0x4203003a22842e08,0x7a3044118515dc48,0x6ba0b00b06ba308a,0x4084cf4dfa04554,0x5551e05005055040,0x532e5cd3df5da5df,0x159e18bbc3b8b354,0x6fe18b555bc5551e,0x132e131457575550,0xb10b10b16b122e12,0x3e5ea5df5508fe16,0x81488455383df51b,0xde15142e51e159e1,0x134e135145353555,0xb10b10b16b122e12,0xf0fa5df0000cfe16,0x183df01b2e0dd3d,0x5e21e18bbc3b8b0,0x8b000bc0001e2,0x40007000de210001,0x2232322230001030,0x21e16b20b20b26b2,0xdf4b4b484df804fe,0x8384834b7b3b8ed3,0x3bba4df80c3b8877,0xdf880d0df5b3b09f,0xdf881e787775b731,0xf4df8c14df888de4,0xdf85b924df4b84b5,0x1e7385b0d0df80d0,0x5df4810c14b4838,0xdf182dfc65df4b20,0xb80b86b5b24b282,0x2df8db7878786b5b,0xbbc8bc875b75b7dd,0xdf1e05b885b5b885,0xb73df01b1e0fd3,0x1e205e21e18778,0x300070309e215e07,0x2232322210001000,0x21e16b20b20b26b2,0x387831e81b8804fe,0xb8b44a43df888488,0x1b332df1bca4df48,0xb444882e488447b8,0x441e81b5df8841e8,0x18b18b1e43838448,0xb82888d65df82844,0xdf82e46b80b40b46,0xe48b48b2e4884505,0x15358581b8584481,0x3df558448841838,0xc0df85432df1b54e,0x4548588544488555,0x2e5852b5df554555,0x54435351e4787844,0xb56b82588e65df82,0x5df8545546b80b50,0x58583e5455458460,0x2e3df01b0002e,0xf1b594df00301b03,0x32df1e21e11bb43d,0x3b5df0001e202e25,0x10001000b04df000,0x100040007000de2,0xb26b222323222100,0x604fe21e16b20b20,0x6883633e63636668,0x55866766bbbb8886,0x661b66633bb08606,0x2df6d05df68b6446,0x6864bb667bbb6699,0x65544666466e386,0x76460afe37b301b6,0xb620461515444676,0xb6b7b320482df1b1,0x5546b30b0b330b36,0x1e307b4f05df606,0x63e3df86885e3055,0x68b641e636763686,0x7bbb6632df6da4df,0xb8b1e4662e468bb6,0x646bb1e4bb1e8448,0x284618b164446363,0xb66bbb2688f65df6,0xdf6464646b60bbb0,0x48b46bb6bb684015,0x58bb44bbbb44bb8b,0x8381b6655353851b,0x8ad1e81b8ad88383,0xf25df06686681558,0x1b564884bb33bb08,0xb1b5a92df1b54465,0xdf88ab4585ad0dfa,0x1e66e38215df8315,0xe31b301b60465544,0x51544467676460af,0x682df1b1b620461,0xb0b330b36b6b1b32,0x4815df6065546b30,0x5e305501e30ed2df,0x15381854e3df8885,0x2df3b54554488435,0x44488557c0df8573,0x4543e54555454585,0x4435351e47878445,0x56b82588075df825,0xdf8545546b80b50b,0xb009e54554584915,0x301b060031b3001,0x80df1b2e0501b003,0x73df800635df6006,0xd05df03300050503,0x22001b0651151baa,0xe66e30029909221b,0x460afe3233e21e11,0x6b235e25e1467676,0xe16b30b0b330b36b,0x1e05e31e21e33e21,0xf3040f031e05e3df,0x1e13bc43df3b694d,0x9e216e01e205e2,0x2210001000400070,0x20b20b26b2223232,0x55eb5804fe21e16b,0x88ebeb8eb86eb685,0x6442e8ad888383eb,0x48446b63df8eb1b8,0x11eb14484db7eb74,0x2b11eb1c92dfeb14,0x35df806655142b8,0x3bb173df088135df,0xbc88725df6556bb3,0x3df61e06e3df0088,0x3036e3df00fc026,0x963df1b062200050,0x1154774220a63df0,0x802990922fc20025,0x6033000505049f,0x681e681e63336330,0x8663383636333633,0x6677677686667767,0xb360f92df6065544,0x565925df86864e35,0xb001e308606e13df,0x3eb00eb0eb61e0e,0x2204aa400ad51e03,0x5220413df0eb1b06,0x2990922eb2002511,0xa13df08935df060,0x5033000500058,0x5655858583334b33,0x3ad5353334b334b8,0x8585115185848843,0x34b0550456115115,0x3300335565582e31,0x5565556551e30550,0xdf55353535565566,0x4565115677655324,0x1161551456115115,0x2e56555612b2b52b,0x3334b3353350550,0xb334b0004b60003b,0x3303033353380df4,0x4b0220511586d4b8,0x4b1b0622022a2df0,0x2e3234b22040f0,0x6063e305500860,0x661b1e6ec4df3e60,0xee4df604df06061c,0x4df64b36363d14df,0x7767767b66bbbb84,0x21a2df6261147b66,0xb66776776f15df66,0x5df2761df9692261,0x2df3e2df60665572,0x68bcbc600bb0004e,0x68a23df6565a25df,0xe3df05633631bbb6,0x53d4df52a4df0007,0x4df507e3df55fc65,0xd44df553535350fe,0xdc5215df4ecec455,0xf5425df255251151,0xfc1b56115115525d,0xa35df5bc22b95922,0xb1e52e0505655855,0x3df0584df0533531,0x53a4df2e08e3df6b,0xfc4df60832df6065,0xf30dfbbd64df666,0xfe30df6b3df6faf0,0x4df5050f4df08e3d,0x44df067f4df2e0e1,0xdf0f30df00944df3,0x615156c315df0f30,0xfb92dfc95df6206c,0x7676025df6203a2d,0x22f30dfbb573df6,0xf5026861df93bf09,0x735df623df05a35d,0x5b23df565835df,0xe04e2df49f3e2df5,0x6281df00f30dfbb1,0x1eb1110eeb6eb6eb,0xeb51eb3b03b0eb1e,0x285df1eb21611eb5,0x4641b6eb4eb42211,0x1112992273dfebeb,0x11dbeb7474eb4116,0x41eb1e1eb5e14eb1,0x1180c880c3b80c51,0x1553535150ceb50c,0xf182184e151e145f,0x5df580052211485d,0x8111233200545487,0x155e145111747511,0xb457b3df725df51e,0x4463df7b885df7b7,0x78c4dfdb5e16c17b,0xf80510bf1e1dbdb7,0x55e16c17b405a85d,0xf17b121172e1db77,0x19121e1221e1aa5d,0xb5e14ce1db6e1219,0xb408b3df825df01d,0x80226f5e21e147b7,0x7b221e15e2101040,0xb459b3df1b503fe2,0xe7f9e14a4df147b7,0x66262616fe145851,0x683b63b0603e63c6,0xd62611eb66334df6,0x61d66eb299276621,0x664c8b66464661b6,0x3df1b864bb667bbb,0xb44db77894df48ab,0xe32df1bea4df47c1,0x5b36f443d0df5b1b,0xf8245df848844774,0x7474745b445b424d,0x475b75b78e2df4db,0xb445b5b445bdc4dc,0x461b6647b661b685,0x1b461b8b641b4446,0x6461bbb67bbb61b6,0xd04df1b361b63846,0x44bb3b83b848b8b4,0x41b76167617b16bb,0xbb67b4885df64646,0x1b8b16db41b46bb6,0xff2df1b1b621b761,0xbbb0b66b6b7bbb26,0xbb8b48b46b60b0b1,0x60bb44bbbb7b47b4,0x21e122246664601b,0x301b630406021b7e,0x465e21010e04df1b,0x25e17e21e1764676,0xb0b1b20b26b6b7e,0x6eb61e4a449e26b2,0x74a448488480a04a,0x472244a4477b4474,0xa1444227c13df4a7,0x42994922a2aa2411,0x44a45b445b8b44]) (by decide +kernel)
def n41_d8_8 := decStates xRoots6 wBank 10 48 [0x71fc371dc09098bf,0x7e0605c5fae63f8d,0x4ccbf140770242e2,0x3fa683f80e3b818,0x687f59c7f0487f5d,0x168fe670fe128fe0,0x51b1fc421fc3a1fc,0x48185f8583f87e3f,0x7f4087f0000c2fc0,0x125f8fa0497e310,0x71f47fa28092fc00,0x3e3e0be228be040f,0x17d6e17c8e17d1a1,0x63b8103785a37832,0x5077a307724477a2,0x340f6540f66b8f63,0xb21ed151ed]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_8 : LevelN true n41_T 8 n41_d8_8 := n41_g8 (decHints n41_P 3129 [0xb60e3b8883b80e3b,0xb4b34b33b33b3b63,0xaaa8a83b0c114df3,0x2df6d3b6d690df3b,0xb1245df83b74749e,0x3df3b3b223b8113,0xb74b7003b2803df7,0x3b3223b00789f4b3,0xb445b888b48b4233,0xdf48bb3df925df85,0xdf4dcdc44db77994,0x4df042dfa45dffa4,0x5b2bf440b0df5bf5,0xf8b45df848844774,0x7474745b445b524d,0x475b75b7ae2df4db,0xb445b5b445bdc4dc,0xf88845ae3df88855,0x233df81b8884a53d,0x42df3b54bc558488,0x2e4584588557b851,0x454543e545855485,0x5df8545543515381,0x35db4844554584a8,0x588875df82574385,0x5856b80b50b56b82,0xf1e02e585855bc55,0xf01b00048840be3d,0xe0205e21e100033d,0x30009e212e022242,0x10007e21e13040,0xb26b22232322210,0x604e69e26b20b2,0x4b36363b6060660,0x676767866be2df60,0xdf6261161a45dfeb,0x7678667678662903,0x5b5b66fb56542992,0xb4b83b84b35b3363,0x81e34b04b603b084,0x2e01e30303335383,0x1151b45df5800047,0x4707220280802205,0x47e305501e322040,0x45544d43df545df,0x80df30442dfe45df,0xf45df0455402fe3e,0x1e30ce2df4c85df,0x1b116121215e3055,0xb53b13b03b01b1e1,0x4111eb61d6ebeb51,0x921112112165c41b,0x1b1e11b11463e129,0x48db3dfa25df8141,0x4dcdc44db77a94df,0xdf11642df055df1,0x48844774108f4455,0xdb74144118155df1,0xb711de2df4db71e1,0xe14417c14dcdc115,0xbae23e11e601b602,0x1b6301010406021,0x461e15e2124df1b3,0xfe25e17e2764676,0x20b0b1b20b26b6b0,0x840ce3df1e01e26b,0xc03df01b0001e148,0xe1ce216e0205e200,0x30007e2004070001,0x26b2223238e23010,0x184df1e26b20b20b,0xb454dffb3dfb25df,0xa4dfa54dfdb7db7d,0xb4dfae54dfacac5,0xa552df942df555df,0x5b2a41d2555df7ba,0xb7db5b59f0efc0df,0xacae4df804dfdb7d,0x2df655dfaa14dfac,0xfc65df755df3aae7,0xdf5ba24dfa3f62d,0xb35dfdb5bfc0dffc,0xdfadbdb77adb7db7,0x2df2adb772a77fe2,0xacaca75b75b772fe,0x5b1a4df2df1ac4aa,0xb5baa5b7775bacac,0x1e36b5b0ba0ba6b5,0x652df1e01e58778,0xdf3001d1df01b1e,0xb070075750efe3ca,0xe300202007022e0d,0xb36b9e3005014e01,0x4df09b9b06b30b30,0xb55eb9be43df9b79,0xdfa42df9b1b4df09,0x2c203029b39b0752,0x5df02c56f00980df,0xdf005050704df0c4,0x1b9b30624df00a75,0x55eb1e0180df9b30,0x2df795df955df0eb,0x9b4d35df00f2df6e,0x2c002c7d63df49b7,0x51549b154eb0550,0x2c1e0d2f40fc4f50,0xc3f00b06b6b980df,0xdfd25df06b2c0b0b,0x44b53df0e7b402c3,0xf0b42dfc55df0455,0x1bd55dffb4dfeb4d,0xb064df3c1df2c1df,0x8007b46f007b7b1,0xf00b75df00505040,0x444df3074d30724d,0x5df7b4045541e0db,0xdf27b3407b7b4489,0xb504004200302895,0x15dcd45df448b058,0xe0444500517c1544,0x1df00b06b6b7b7b1,0xc405506b7b0b0bc6,0xf501101e1dc14bcb,0x1500111b2e50c4d,0x100500100100505,0xc101e11e01130113,0x5754510114a5df1b,0x1001110101001755,0x111e010203021353,0x500b06b6b111e051,0x3ee3df1e36b10b0b,0xb0001e58f43df1b8,0x201b02000852df01,0x4fe35ae37d0df300,0x5df0c75df0001e50,0xb072e06f2df0805a,0x50001e3007b040d,0xb36bde3005012e05,0x83c3df1b86b30b30,0x8b8b44c53df0e7b4,0x8c1b1bfcf1b1b8c4,0x7b7b1b1b2fcf71b2,0x8b8b448847b18f44,0xf8c8e75dff55df84,0xd65df065df38824d,0x8448c24dfb24df38,0xe7b44995df7b3e4,0xb7b442995df27b44,0x448b8b48b8b2e427,0xb447b4e418b4418b,0x56b7b0b40b46b7b7,0x53df1b454c3df1b,0x11121e11b3e1dc14,0xe145851541df3e12,0x265df35111f75df3,0xe1d24dfab35e65df,0x41e17a5df1085df7,0x2ae17ab447365df4,0xb16b2e145e12111,0x53df3b81e36b10b1,0x1e0952df1e01e581,0xfe3cd0df32040f02,0x1e3004076e01e50c,0xb36b9e3005014e0,0x6665c3df686b30b3,0x3c68b647b66985df,0xa52dfd42df62b4df,0xb67bbb267626db66,0x7b46b85df6464bfb,0x83c8565df848b8b4,0xdfe24df36f65df63,0xc6467b4bb44bbf24,0x67b7b44a95df6447,0x267b462a95df2646,0x8b8b48b8b46bb6bb,0x4bb44bb18b461644,0xb6b7bbbbb1e4bb44,0x60b0bd61dfbb0b66,0xf456c3dfe25df56b,0x2df5e14253df645d,0x1df1e1211121e1b5,0x65df355e14585174,0x1034dfab35075df8,0x1e18a5df1185df7e,0xae17ab447965df44,0x6b6b3e143e121112,0x6b10b0be61df10b1,0x3b60002223b223b0,0x3030320221002000,0xd83b83e2734df3b0,0x3b201101e103b606,0x3b1b0633002080df,0xe2330322233040f0,0xd4df662226221e62,0x606cf060621b1e60,0x221e13b060434df0,0x67677b6627f2df26,0xf62e1213e27677b6,0xb662262622e1055d,0xf261e24667767767,0x1e32381df262e2ea,0x52df1e01e547b7b4,0xb3009b1df01b1e0c,0x7b042e01e50efe37,0x1e3200402021e0,0xb36bbe3005013e05,0x745df41e36b30b30,0x52df1e01e14353df,0xe31300b4f01b1e0d,0xdf0385df001e10cf,0xe01e3004074e09a5,0x36b9e3201021e011,0x3b04b06b30b30b,0x4b4e05004b2e04b0,0x84b804b62e0734df,0xf4b000151505506d,0x24b1e040f4b02a2d,0x94dffe3df0233032,0x6019f2b54df6d6db,0x23b6d3b9c4df066f,0x3030322202213e0,0x28221e122a44df6d,0x7b0470700028f2df,0xf6d10110213e2000,0x3032282022e1155d,0x33034e2440303770,0x4b603b03b3b4b02,0xe051e04b3b4b4b3b,0x53e084e0a44df4b4,0x15151255df4b505,0x3224b1e04808800,0xb1e601b1b61b0233,0xb1e01b1b61b06551,0xdf04b06061b001bb,0x1b1e0f14df5051f4,0xb01b01b001b180df,0x7e2dfc95df60655e,0xbb7646764601f2df,0x15461541b0550600,0x1e01b680df1b5005,0xb1b00b06b6b1bbb,0x9c3df035df56b60b,0x1dc14d53df0e7b45,0xb11f52df1285df4e,0x1df1b175df4c4dfa,0x41df1e11bab1cf49,0x85df4e1dc1458518,0x75df275df3511814,0x17bae1834dfab358,0x2122e17b141aa5df,0x1dbdc117cbe121e1,0x6b6b7e146e121112,0x6b10b0b971df10b1,0x44453df845df41e3,0xb2052dfa65df2411,0xe0b9e31e0b6d4df0,0xe95df475df241141,0xb21121e0b22f2df4,0x44553df1b41e35e0,0xb9152df1b942b2b,0xe0b9e30b6b0b0b6b,0x5df575df942b2b41,0x2b91e0b93f2df4f9,0xb447741e35e0b92b,0xb0b9252df1b942b2,0x1e0b9e30b6b0b0b6,0x7b40a5df7972b2b4,0x35e0b92b2b91e0b9,0x941144653df1b41e,0xb0b6b0b9352df1b,0x941141e0b9e30b6b,0x4f2df41a5df675df,0x1e35e0b91191e0b9,0xb1e21e14753df1b4,0xb9e30b6b0b0b6b0,0xb1e21e0b3e21e11e,0xdf43335b5df335e0,0xdf941144853df945,0x7d4df0b9452dfb65,0xb3336b5df9e31e0b,0xf94813df11dc41e0,0x95f2df43a5df775d,0xb9dc1785df191e0b,0xf1b831f3df1e35e0,0x52df1b085588953d,0x24dfae37d0df308,0x5dfd75df085587e3,0x5501e30d62df86a,0x48ac3df135df85e3,0xc11dc44e53df0e7b,0x91df585df5c4df47,0xa41df447b1164df6,0xdf847c11dc448841,0xe141441934df8685,0x1441e1aa5df7b441,0x17b17b117c141dc4,0x8b1e31a71df447b1,0x31301101e18b7c7c,0xe301e101e15e31ae,0xdf235df05e301101,0x21e18b7c7c8b0dc3,0x108b0bc02b41df5e,0x1e304fe21e15e210,0x301101e18b7c1b8b,0x1e101e15e31ae31,0x3df1b05e301101e3,0xe21e18b7c1b8b0ec,0x108b0bc02c41df5,0x5df004fe21e15e21,0xe18b778b0fc3df33,0x108b070215f5e21,0x4fe21e1db15e21,0xb77db01d3df435df,0xdb07027bf5e21e1d,0x304fe21e15e21010,0x2df1b0855887781e,0x7802fe39d0df3006,0x1e30cf2df8db7075,0x2d3df1b05e30550,0x51df5e21e11b77db,0xe15e21010db07020,0xd3df535df004fe21,0x8f5e21e1db77db03,0xb15e21010db07023,0xae2db7e21e1d]) (by decide +kernel)
def n41_d8_9 := decStates xRoots6 wBank 10 10 [0x72cc0001cbba347b,0x61766c0f60000,0x28002ac00024bb0,0x1f0fa3b0fa5a8fa]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l8_9 : LevelN true n41_T 8 n41_d8_9 := n41_g8 (decHints n41_P 490 [0x3231e21e187781e3,0x1e33e21e1db102fe,0xd3df735df55e31e2,0xdf6c595df6c6c455,0xe16c2e16c16c4013,0xe1dbdb77ac4dfdb1,0x5695df8051251df1,0x51e16c2e16c16c40,0xf16c121172e1db77,0x19121e1221e1aa5d,0xdf2e1395df2e1219,0xdb5e14be171e1723,0x6d3df835df284df1,0x3dfd85df6c554df,0xb1262dff85df16cf,0xdf1dbdb77bc4dfd,0x85df6c1351df0e55,0xdf095df16c213dfe,0x550df1db77db1f72,0x95df195df11550df,0x50df1e1723df16c2,0x2e1dbde2dfdb16c5,0xdf935df01db5b7db,0xbf5e247741e107d3,0xdb15e24070101029,0x3df6003fe21221e1,0xe2462df1e21e109d,0x2e64df6661d4df62,0x6001e210102abf1e,0x34df534df00c95df,0x22213e2644df0606,0xdf3e21e1f85df6e1,0xdf63e27f2df22462,0x17f4e27b67676a95,0xdf1e0293f3e2a2f2,0x2562df1e21e102f3,0xdf00a4f0c95df000,0x1e2a64df6d6dcc4,0xf2e02e201e212e02,0x100022215e2b44d,0x3e21e1095df1001,0x70003e28f2df22,0xdfa35df5209e27b0,0x4df1e16a4df15ad3,0x121e1c64dfececdc,0x51e1be4df12a6f11,0x121121e1744df5ec,0x121e11e21e1395df,0x278f11121e1aa5df,0x8b5adda5df521e12,0xbc5173f9e18b7c7c,0xdf0b5df014fe18b5,0x21e18b7c7c8b0283,0x10108b0bc0248f5e,0xdf1b004fe21e15e2,0xf53df1bc94df02e3,0x2e2962df1e21e11b,0x3df04b5df02b51df,0x4fe21e15e21010c7,0]) (by decide +kernel)
def n41_d8 : List (List Nat) := (((n41_d8_0 ++ n41_d8_1) ++ (n41_d8_2 ++ (n41_d8_3 ++ n41_d8_4))) ++ ((n41_d8_5 ++ n41_d8_6) ++ (n41_d8_7 ++ (n41_d8_8 ++ n41_d8_9))))
theorem n41_l8 : LevelN true n41_T 8 n41_d8 := (LevelN_append (LevelN_append (LevelN_append n41_l8_0 n41_l8_1) (LevelN_append n41_l8_2 (LevelN_append n41_l8_3 n41_l8_4))) (LevelN_append (LevelN_append n41_l8_5 n41_l8_6) (LevelN_append n41_l8_7 (LevelN_append n41_l8_8 n41_l8_9))))
def n41_x8 := toC16 n41_d8
set_option maxHeartbeats 0 in
theorem n41_len8 : 442 = n41_d8.length := by decide +kernel
def n41_d9_0 := decStates xRoots6 wBank 10 43 [0x707c7f0047f0145f,0x7e258fe030f6030f,0x1fc341fe8e1fc801,0x43f9be3f8163f81a,0x5c7f00c7f2087f1c,0x1a8fe0e8fe098fe0,0x41e1fc241fc3b1fc,0x78303f8283f84e3f,0x7f0547f29c7f0807,0xfe110fe020fe6e8,0x31fc2e1fc261fc5d,0x3c3f8da3f8ac3f84,0x7f0247f0307f3,0xf6050fe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l9_0 : LevelN true n41_T 9 n41_d9_0 := levelStep_fast (nl := 442) (nx := n41_x8) (decHints n41_P 3705 [0xb52f0b30b30b0e6b,0xb74f0b84f0b43f0,0x391f62f344f0b04f,0xf64ff0f03fb1fa1f,0x1f14fa0f32f51f53,0x42f371f3c1f301f4,0xf33f22f302f381f3,0x1f80f90f24f61f12,0x34f72f23f70f55f1,0xf3411df222e0ff2f,0x1dfd4f82f632df6a,0x94fdb06f7b77f3a2,0xdc611df7be21dfdb,0xd7f16fdc231df1e1,0xf3f0bf3f6b25b0df,0xafb2fc2fb7f6b20b,0xf3af87f031df5af2,0x2d7f16f22f4f119a,0x5f241f0ef3f22aaf,0x1bafc5f97f131dfe,0x1df731dfdaf2e4f1,0xaf2f3ff3f2a7f271,0xffaf531df21af11c,0x122f3ff3f22d5f0a,0x912df3332e211221,0x333db3e3412df333,0xdc1e3482df11e37b,0x36b3f70df33362df,0xb6b330b3c72df0b3,0x31dff7f8326f1e36,0x2711df36f281188a,0x23e3e7fae3580df3,0xf808f2bf281183e3,0x7b45e321121e320b,0x4312df7b7b4ccf7b,0x4222387b4732df83,0x230f7b7b7c41e17b,0x8f86b20bed0bed6b,0xbabf7b7b48541df3,0x51df241147b446f7,0xb4255f0eed220af3,0x41147b418f8bbf87,0x17b42eded2289bf2,0x8f73f7b7b227c41e,0x112221eed2227b24,0x7bd41df7b2e21122,0xbf7b051df7bc41df,0x30f48f73f7c117b7,0x251dfa41df2eded2,0xf11b41df841df4bf,0xeed22d5f86f2941d,0x2741df1115f270f0,0x1122eded220bfa6f,0x1dc111dc12e21122,0x1117b131dc111311,0xb16b211122211db,0x51dff51df56b20b1,0x1dc14d51dfcbf45e,0x852f2f111221121e,0x211221121e1dc145,0x1122211221e121e1,0x31dc112e21e12212,0x31e1492df832df11,0x1e17b111db11109f,0xb10b10b16b122e12,0xc8b5261df561df56,0x6e1461df2e18b7c7,0x58f2e18b5bc5151f,0x2df3330afe17c6e1,0x3db3e3b02df333b1,0x3233313331337b33,0x8b1e36b30b30b36b,0x31301101e18b7c7c,0x1e101e17c15e31be,0xf1115e301e101e30,0xf131a02df111c12d,0x21e17b113111932d,0x6b10b10b16b122e1,0x47b7b45861dfc3f5,0x585161f9e1961df1,0x209fe17bee1b3f14,0x2802df222d12df22,0x1e2592dfa32df223,0x882dfdb1e2032df3,0x1e2122652df7b1e2,0xfebf06b20b20b26b,0xe21e18b7c7c8b0c6,0x101108b0bc02e0f5,0x7c221e17c15e257f,0xe7b6e21ae2271df2,0x3dbdb7b32dfdb370,0xdb171dbdb7f6fdb7,0xdbdb7862dfdb27dc,0xf6b5b0b70b5b6b72,0xba71dfeaf381dff9,0x88f7b68f7bdb77b7,0xfc9fe9fc71df7c7c,0x3f0e8c0df5b4af87,0x7f17f7b7db77b5b0,0x7af281dfa2f7c7c2,0xc0df5b971dfa31df,0x7b793f7b5b8c0df8,0x5b746f7bdb77bdb7,0x7cd51df7c78f75b7,0x8c0df5b5b31f7c5b,0x3e12df3335b8c0df,0x1333db2e3df1df33,0x333962df333dc333,0x1e36b30b30b36b32,0x97f6bf085588778,0x789e37b7e37a0df3,0x501e3018f8db7075,0xbdb77c8bdb75e305,0x138bdb77c8b377c8,0xdb77c8b217b7b411,0x86b10b70b5b6b121,0x777c48c81dfd81df,0x111af8bf141144db,0x1144774124f4431f,0x117b4144118b6f14,0x5b7117c4db7117b1,0xf1df222ecf222ae1,0xf223222c32df232b,0x1e21222122230f30,0x91df06b20b20b26b,0xe21e17b777b028f2,0xe210107b070223f5,0x8e214e27b2e21e15,0xcf6d0dfb4f05f333,0xfdbc7fdb8a1df7b1,0xca1dfdc691df7b25,0x2791dfdc3cf1dbf1,0xbfd4fa5fa62df66f,0x10f0b30b36b10f25,0xb91df3b4f05f336b,0x1bf37feaf96fa9f3,0x2fd3fa8f261df99f,0xf3310f10f2cfb2fd,0x91df3aa1df310f91,0xfa4f392f3ea1df38,0xa1df1e379f26f3b9,0xdfc81df861dfc4f6,0x541df5b1df76f7a1,0x8f10f3310f28f4bf,0xfc6fe51df4b1dfb,0xb410f3310f10f331,0x1df7b7b4122df7b7,0x4147b4333db7b83f,0x7b4b62df7b247c41,0x36b40b30b36b427b,0xe7b43891dfeb1df,0xfdb1df48b8b4417f,0x337b7b89fc5ffb1d,0xb37b337b8337b71f,0x3bb1df30c1df3438,0xb7b41c1df7b2e41e,0xb43348b48b443347,0xc4322df5dc47b337,0xdb57b41112f1df5d,0x62df5213337b5db4,0x10b30b36b121dc5c,0x92fac1df5c1df36b,0xc44a2f4cf44c1df3,0xe4f7c1df1458f11d,0x383181f33890df11,0x3bc1df5313311334,0xc1df141141e31e7f,0x3311741df49c1df8,0x111e3157f111dc11,0xdf222522df222133,0xfdb1e2f70df220f1,0xe2822df7b1e2982d,0x132df11e2582df11,0x36b20b30b36b2333,0xdffc1df379f0d1df,0x1e1ec1df971df1d1,0x3222f33222a7f1e2,0x31313bb1df32d1df,0x34e21e11e3233223,0xdf3323322333e23,0xb1e3a82dfdb4e36d,0x3682df11e3022df7,0x62df1e3222dfdc1e,0x3422df21e3282dfd,0x330b3d72df0b336b,0x1b83b91df2e36b6b,0x2af1b085588a71df,0x34c1dfae39b0df30,0xd1df8d1df085587e,0x305501e30841df89,0x32df834f6f7b7b5e,0x147b47b7b4387b4d,0xb4e62df7b247c414,0x72df0b7b46b427b7,0x7f1b86b6b7b40b4e,0xb8b47b68f1e7b483,0x7b1b3af1bad1df48,0x8b448847bf0f447b,0x8ec1df8bd1df848b,0x7b4cd1df7b2e4844,0x47b1e48b48b2e47b,0xc4e32df8341117b4,0x47b4db4db47b438d,0xdc4f62dfdc21dcdc,0x4f72df0bdc46b121,0xf1b86b6b7b0df10b,0x1dc44c71df1b48a8,0x11f4f1b11461df11,0x44884132f447b0df,0x114144118e8f1411,0x941df41e1df7cf14,0xdf17b0df4e14411,0x22325b0df222e17b,0xdf31e2692dff32df,0x1e2b82dfdb1e21f1,0x782df11e2cf1df7b,0x226b1e2902df11e2,0x6b6b220b2082df0b,0xb4af1bf8f02cf1b0,0x1f2e2aaf2e21e11,0x2101089f05e1df02,0x310f3304fe21e15e,0x33313337b333db3e,0xb32333072df333dc,0xee1df36b30b30b36,0x5588f9fae1df82e3,0xd0df30b7fbe1df08,0x85584e3fe1dfbe3b,0x41df8de1dfce1df0,0x7b7b5e305501e30a,0x4387b4242df834db,0x247c414147b47b7b,0x6b427b7b4172df7b,0xf5f1df86b40b40b4,0xb40e7b8f1df7b8a9,0xf1df4f1df48b8b47,0xa1f447b7bf8f5af6,0x8b8b47b489cf847b,0x448fc1df87f1df84,0x4acf7b47c4447b48,0xb1e48b48b2e47b7b,0x542df8341117b447,0xb4db4db47b438dc4,0x2dfdc217b0dfdc47,0xb40b46b121dc427,0xdf481bfff1df86b1,0x111402df1488f002,0xdf119af102df1dc4,0xf144884164f446c0,0x18202df1dc41502d,0x14961df11dc41441,0xb41df4702df302df,0x1dc1602df1114411,0x2842df232f3f226e,0x1e2c82dfdb1e2322,0x212221222dd1df7b,0xdf06b20b20b26b1e,0xfc8f4f1df0d3fe02,0x112df21e1ad1dfe9,0xb1df0bcf02a0f6e2,0x14e2212df221010d,0x3142df33304fe21e,0x5447b7b43e3ab1df,0x37b30e5f622df045,0x3337c33313337b6e,0x30b36b32333572df,0x4554de37b336b30b,0x1e307b4722df7b0,0xb1df3442df8e3055,0x2df4333e22df1e39,0xa22df04114427f92,0x3db7e3e90df30baf,0x672df333dc337b33,0x182df0b336b32333,0x3e313e36b6b330b3,0xb3f11dc44e3f22df,0x3015f4d22df5cf04,0x8e30dc1c22df101e,0xf83e38b1df3742df,0x1e21e18281df332d,0xb1e3d82dfdb8e323,0x33133313332c1df7,0x7e36b30b30b36b32,0x1e21e33e21e15e32,0x3b4f05f3ee1df6e3,0x1b381df1b5f1df2e,0xdf1b561df1bff1df,0xd0df1b1bc2f1be02,0x4f10f05f1b62f336,0xdf3eb1df3b42df3b,0xdf5c1df3d42dfe22,0x30d1df3f42df3ac1,0x2df36d0df36d0df3,0xbdbb81dfdb1b7b04,0x1df11bdc342df7b1,0xf1b2642dfdc1b176,0xf1b21b56f59fa72d,0xb13f30b36b6b6d0d,0x2df942df6b1b65f0,0xfa42dfd81dfc3fe4,0x51df38f252df052d,0xffcf1b331b291df2,0x331bebff51df152d,0xdf942df81b331b1b,0x7ba52df7b7b486a1,0x4493f0e7b47b498f,0xcaf352df147c11dc,0x2df834133f447b11,0x11dc448847b438f5,0xe144118452df147c,0x72df7b7b21db7b41,0x1df27b17b4382dfb,0xb16b10b40b46b149,0x4552df7b17b41117,0x17c111dc1144117b,0xfa42df02e17b17b1,0xbf2b52df22207a1d,0xf5e21e147b7b422f,0x2232062df232290,0x22eded7e21010408,0xb20b26b1e2122212,0xf03fe27b21e16b20,0x1df7b1b96f1bae1d,0x2df2e7bdb77b8f,0x31df1bc8f1b7c1b,0x5bb1f1b1bf6f5b1b,0xdb37db73db7b777b,0xcf7c7c922df3c1df,0xdff7fd52df332df4,0xdb75bf6ff6f5b1d1,0xf7bdb77b77b77bdb,0xfdcdbdb75b75b7ab,0xd61df1dbdb17952d,0xb51dfdbdb72dbdb7,0x5b0b76b6bf6f5b27,0xcc52df6b707f0bdb,0x5bf6ff6f5b7ccbf7,0xb42df35bf6ff6f5b,0x88db779cf83aa1df,0xd1df8db7db7ef1df,0xf162dfbcf8bcbc8e,0xea0df5b5e1df131d,0x7b8337b335bc1f33,0x3262df383837b7b8,0xdb7878784e32d1df,0xfdcdb87335b7bbf8,0xdb7e61df1db81719,0xb5b27c51df8db728,0xbc8bc86b70b30b36,0xfcf05b335b5b335b,0x22478fc52df40b8f,0x21e1223bf2662df2,0x2df2324080272f5e,0x8e2dc10110223276,0x61df27b2092df2db,0x1e219e21e1dc122c,0xae2126b20b20b26b,0x18b7c1b8b599f1b5,0x6e17b0df3e1402df,0x1132e18b5bc5153f,0xdf17bae1cc1df131,0x6fe10cf1db2e1752,0x10b16b6b1122e120,0x2df31e16b185f0b1,0x8b7c7c8b3ea1dfd4,0xe1c02df2e1502df1,0x3142f333e12e1df2,0x31dc111331338b38,0xdb2e17b2e11e3131,0x11e34e13331334e1,0x10b30b36b122e121,0x5c4fe42df513316b,0xf2e1d02df2e14774,0x14775112f5e13e1d,0x6e1dc1df1311132e,0x2e1205fe1db3e17b,0x1e16b10b10b16b12,0xf1df1bd2f1bbe1df,0xb11102df1bc9f1b6,0xe2d7f16f2112df21,0xdf214f1b1b5b0df3,0xfb1df6bf162df622,0x2df27c1df11a22df,0xdf1b3432df236f37,0x4d1df3d1df31ba72,0x52df25b0df5b0df2,0x92df472df28bf113,0xb852df286f351df1,0xf2db8af7b1bdb1b7,0xdf211225b0df5b0d,0x11211dc1b11dc462,0xdf2e2d7ff3f16f2,0xb54f1b0b1b6b6b5b,0x2dffe1df36b295f0,0xdf7f1df3b9fa4ff4,0x202dfbd1df7afd52,0x372df212df2e8f11,0xf512df02731dfdaf,0xd4fd9fa72df772d,0x3202f33f70df28cf,0x22df30c1df3262df,0xe233233bc1df531f,0xf3f70df3f70df332,0xf872df2b6f11452d,0xdf7b02a6f9bf292d,0x332db07b67fdb972,0x210dc511dc021122,0xb36b22332333233,0x52dfce1df6b20b3,0xdb7acf7b8d1df76f,0x1302dfcd1df7bdb7,0x2531df472df27cf1,0xfdbdb7db7612dfdb,0x7b280f0e30f27e1d,0x1df7bdb7db7722df,0x2df28c1df115cf1c,0xdb37db73db22bf87,0xf7b230f30f25d1df,0x7b27b2db71e1552d,0xb30f74e248f73f7b,0xdb7c217c122230f5,0x11db711562dfdbdc,0x27bed7b211247fdb,0xdb5b0b76b6b30f2e,0xdf152df56b221f0b,0x2df18b7c7c8b54b1,0x1812df121121e160,0x5234f11129e1df2e,0x121e1c22df18b5bc,0x127d1df131113121,0x1392df17c121e121,0x22112db2e17b1121,0xe211121e13e21121,0x63f0b110b16b6b12,0x1df252dfde1df6b2,0xdf11702df9d1df5b,0x2df2faf192df21e1,0xe30f28e1dfdbdb71,0xc1df11d22df211f0,0x532df208f292df29,0x30f30f26d1dfdbdb,0xf271df21392df122,0xb5f1db1f82dfe82d,0xf2e248fed73f2112,0x275f0e30]) n41_cfg n41_l8 n41_len8 rfl (by decide +kernel)
def n41_d9 : List (List Nat) := n41_d9_0
theorem n41_l9 : LevelN true n41_T 9 n41_d9 := n41_l9_0
def n41_x9 := toC16 n41_d9
set_option maxHeartbeats 0 in
theorem n41_len9 : 43 = n41_d9.length := by decide +kernel
def n41_d10_0 := decStates xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l10_0 : LevelN true n41_T 10 n41_d10_0 := levelStep_fast (nl := 43) (nx := n41_x9) (decHints n41_P 52 [0xf43f64ff0f84f90f,0xf14f52fa0f91f12,0x33f55f34fb1f62fe,0xf44fc1f6b41f1e6b,0x1f03f02f72f32f71,0xe6ba1f70f11f74f0,0x42f81f24f80f53f1,0xb22f51ff2f07f13f,0xb23f61f65f04f1e6,0x5e6]) n41_cfg n41_l9 n41_len9 rfl (by decide +kernel)
def n41_d10 : List (List Nat) := n41_d10_0
theorem n41_l10 : LevelN true n41_T 10 n41_d10 := n41_l10_0
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 11 := lowSearch n41_B n41_l10 (by decide +kernel)

def raw : Nat := 12297819516351578545
def wit : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [10, 16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n41_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 5) (p3 := 13)
    (by decide +kernel) (by decide +kernel) n41_B n41_L h hlt

end PEqualNP.Outside.V_meta_129887__k13

theorem PEqualNP.Outside.V_meta_129887__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297819516351578545 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297819516351578545 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129887__k13.upper, PEqualNP.Outside.V_meta_129887__k13.lower⟩
