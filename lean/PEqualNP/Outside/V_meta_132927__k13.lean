import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_132927__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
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
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
      | [] => none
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
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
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
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xff00ff00ff00ff00
def Jb : Nat := 0xaaaaaaaaaaaaaaaa
def Jc : Nat := 0xcccccccccccccccc
def Jd : Nat := 0xf0f0f0f0f0f0f0f0
def Je : Nat := 0xf0f0f0f000000000
def Jf : Nat := 0xcccc0000cccc0000
def Jg : Nat := 0xffff0000ffff0000
def Jh : Nat := 0xffffffff00000000
def Ji : Nat := 0xaa00aa00aa00aa00
def Jj : Nat := 0x00cc00cc00cc00cc
def Jk : Nat := 0x00aa00aa00aa00aa
def Jl : Nat := 0xffccff00ffccff00
def Jm : Nat := 0x5500550055005500
def Jn : Nat := 0x3300ff003300ff00
def Jo : Nat := 0x2222aaaa2222aaaa
def Jp : Nat := 0xffaaffaaffaaffaa
def Jq : Nat := 0xaaeeaaeeaaeeaaee
def Jr : Nat := 0xaa22aa22aa22aa22
def Js : Nat := 0xeeeeeeeeeeeeeeee
def Jt : Nat := 0xffccffccffccffcc
def Ju : Nat := 0x00ee00ee00ee00ee
def Jv : Nat := 0xf000f000f000f000
def Jw : Nat := 0x5050505050505050
def Jx : Nat := 0x2222222222222222
def Jy : Nat := 0x4444444444444444
def Jz : Nat := 0x55aa55aa55aa55aa
def JA : Nat := 0xfaf0faf0aa00aa00
def JB : Nat := 0xdd005500dd005500
def JC : Nat := 0x44cc44cc44cc44cc
def JD : Nat := 0xddcc5500ddcc5500
def JE : Nat := 0xff44ff44ff44ff44
def JF : Nat := 0x88aa00aa88aa00aa
def JG : Nat := 0xff22ff22ff22ff22
def JH : Nat := 0x00f000f000f000f0
def JI : Nat := 0xcc00cc00cc00cc00
def JJ : Nat := 0x2200aa002200aa00
def JK : Nat := 0x5544554455445544
def JL : Nat := 0x8888888888888888
def JM : Nat := 0x88cc88cc88cc88cc
def JN : Nat := 0x00cc000000cc0000
def JO : Nat := 0x3300330033003300
def JP : Nat := 0x2222aaee2222aaee
def JQ : Nat := 0x50f050f050f050f0
def JR : Nat := 0x55cc55cc55cc55cc
def JS : Nat := 0xaa22aaaaaa22aaaa
def JT : Nat := 0xaa88aa00aa88aa00
def JU : Nat := 0x0f000f00ff00ff00
def JV : Nat := 0x44ee44ee44ee44ee
def JW : Nat := 0x50f050f000000000
def JX : Nat := 0x55ff55ff00000000
def JY : Nat := 0x0f0c0f00ffccff00
def JZ : Nat := 0x22eeaaee22eeaaee
def J0 : Nat := 0xc0c0c0c0c0c0c0c0
def J1 : Nat := 0xcc000000cc000000
def J2 : Nat := 0xdddd0000dddd0000
def J3 : Nat := 0xddccddccddccddcc
def J4 : Nat := 0xfcfcf0f0cccc0000
def J5 : Nat := 0xff22ffaaff22ffaa
def J6 : Nat := 0x33cc33cc33cc33cc
def J7 : Nat := 0xaaff0000aaff0000
def J8 : Nat := 0x8888000088880000
def J9 : Nat := 0xcc44cc44cc44cc44
def Ka : Nat := 0xccee00aaccee00aa
def Kb : Nat := 0xfff0fff0ff00ff00
def Kc : Nat := 0x22aa22aa22aa22aa
def Kd : Nat := 0x8c8c8c8c8c8c8c8c
def Ke : Nat := 0xbb00bb00bb00bb00
def Kf : Nat := 0xdcdcdcdcdcdcdcdc
def Kg : Nat := 0xeeeeaaaaeeeeaaaa
def Kh : Nat := 0x50d050d000000000
def Ki : Nat := 0x50d050d050d050d0
def Kj : Nat := 0x55dd55dd00000000
def Kk : Nat := 0x0ccc0ccc0ccc0ccc
def Kl : Nat := 0x0f000f000f000f00
def Km : Nat := 0xcc88cc88cc88cc88
def Kn : Nat := 0xd0d0505000000000
def Ko : Nat := 0xd0d05050d0d05050
def Kp : Nat := 0xdddd555500000000
def Kq : Nat := 0xeeccaa00eeccaa00
def Kr : Nat := 0xf2f2fafa2222aaaa
def Ks : Nat := 0x6666eeee6666eeee
def Kt : Nat := 0x8800880088008800
def Ku : Nat := 0xaafaaafaaafaaafa
def Kv : Nat := 0x22aaaaaa22aaaaaa
def Kw : Nat := 0x3322332233223322
def Kx : Nat := 0x5544550055445500
def Ky : Nat := 0x55cc550055cc5500
def Kz : Nat := 0x7700ff007700ff00
def KA : Nat := 0xa0f0a0f0a0f0a0f0
def KB : Nat := 0xaf00af00af00af00
def KC : Nat := 0xccee00eeccee00ee
def KD : Nat := 0xccff0000ccff0000
def KE : Nat := 0xdd00dd00dd00dd00
def KF : Nat := 0xf0c0f00000000000
def KG : Nat := 0xf0c0f000f0c0f000
def KH : Nat := 0xfcccfcccfcccfccc
def KI : Nat := 0xff50ff50ff50ff50
def KJ : Nat := 0xffccff0000000000
def KK : Nat := 0x0c0c0000cccc0000
def KL : Nat := 0x22ee22ee22ee22ee
def KM : Nat := 0x8822882288228822
def KN : Nat := 0xa0a0a0a0a0a0a0a0
def KO : Nat := 0xafaaafaaafaaafaa
def KP : Nat := 0xc0ccc0cc00cc00cc
def KQ : Nat := 0xeecceecceecceecc
def KR : Nat := 0xf0a0f0a0f0a0f0a0
def KS : Nat := 0xfaaafaaafaaafaaa
def KT : Nat := 0xfafafafafafafafa
def KU : Nat := 0x0c0c0c0c0c0c0c0c
def KV : Nat := 0x1100550011005500
def KW : Nat := 0x33ccffcc33ccffcc
def KX : Nat := 0x88aa88aa88aa88aa
def KY : Nat := 0xbbaaffaabbaaffaa
def KZ : Nat := 0xf050f050f050f050
def K0 : Nat := 0xffcc0000ffcc0000
def K1 : Nat := 0xaaa0aaa0aa00aa00
def K2 : Nat := 0xee44ee44ee44ee44
def K3 : Nat := 0xeeaaeeaaeeaaeeaa
def K4 : Nat := 0xffc0ffc0ffc0ffc0
def K5 : Nat := 0x0088008800880088
def K6 : Nat := 0x0c0c0c0ccccccccc
def K7 : Nat := 0x0faa0faa0faa0faa
def K8 : Nat := 0x3322ffaa3322ffaa
def K9 : Nat := 0x7700770077007700
def Qa : Nat := 0x7744ff447744ff44
def Qb : Nat := 0x88cc000088cc0000
def Qc : Nat := 0x88ee00ee88ee00ee
def Qd : Nat := 0xcceecceecceeccee
def Qe : Nat := 0xeeee0000eeee0000
def Qf : Nat := 0xfaf2faf2aa22aa22
def Qg : Nat := 0xfff0fff0fff0fff0
def Qh : Nat := 0x0050005000500050
def Qi : Nat := 0x00fc00fc00cc00cc
def Qj : Nat := 0x0d0c0500ddcc5500
def Qk : Nat := 0x2200220022002200
def Ql : Nat := 0x5000500050005000
def Qm : Nat := 0xf0faf0fa00aa00aa
def Qn : Nat := 0xfafafafaaaaaaaaa
def Qo : Nat := 0x0022002200220022
def Qp : Nat := 0x0044004400440044
def Qq : Nat := 0x0a0a0a0aaaaaaaaa
def Qr : Nat := 0x22ccaacc22ccaacc
def Qs : Nat := 0x22eeeeee22eeeeee
def Qt : Nat := 0x33aaffaa33aaffaa
def Qu : Nat := 0x33ccff0033ccff00
def Qv : Nat := 0x3f003f003f003f00
def Qw : Nat := 0x54fc50f044cc0000
def Qx : Nat := 0x55cc554455cc5544
def Qy : Nat := 0x66cc66cc66cc66cc
def Qz : Nat := 0x8844884488448844
def QA : Nat := 0xa0aaa0aa00aa00aa
def QB : Nat := 0xaa88aa88aa88aa88
def QC : Nat := 0xaaccaa00aaccaa00
def QD : Nat := 0xaaee0000aaee0000
def QE : Nat := 0xbb00ff00bb00ff00
def QF : Nat := 0xbbaabbaabbaabbaa
def QG : Nat := 0xe0eee0ee00ee00ee
def QH : Nat := 0xee00aa00ee00aa00
def QI : Nat := 0xee00ee00ee00ee00
def QJ : Nat := 0xf300ff003300ff00
def QK : Nat := 0xfc00f000cc000000
def QL : Nat := 0xff22ffeeff22ffee
def QN : Nat := 0xff44ff00ff44ff00
def QO : Nat := 0xff88ff88ff88ff88
def QP : Nat := 0x00fa00fa00aa00aa
def QQ : Nat := 0x0aaa0aaa0aaa0aaa
def QR : Nat := 0x0f0a0f0a0f0a0f0a
def QS : Nat := 0x0f0c0f0cffccffcc
def QT : Nat := 0x55f055f055f055f0
def QU : Nat := 0x57005f007700ff00
def QV : Nat := 0xa8a8a0a088880000
def QW : Nat := 0xddcc5544ddcc5544
def QX : Nat := 0xf2f2f2f222222222
def QY : Nat := 0xf2f2fafe2222aaee
def QZ : Nat := 0xf300f300f300f300
def Q0 : Nat := 0xfa00fa00aa00aa00
def Q1 : Nat := 0xfc00fc00cc00cc00
def Q2 : Nat := 0xfcfc0000cccc0000
def Q3 : Nat := 0xfcfcfcfccccccccc
def Q4 : Nat := 0xff0cff00ffccff00
def Q5 : Nat := 0x002200aa002200aa
def Q6 : Nat := 0x002200ee002200ee
def Q7 : Nat := 0x0022aaaa0022aaaa
def Q8 : Nat := 0x00c000c000c000c0
def Q9 : Nat := 0x00cc88cc00cc88cc
def Va : Nat := 0x00ee00aa00ee00aa
def Vb : Nat := 0x00fa00fa00fa00fa
def Vc : Nat := 0x00fc00f000cc0000
def Vd : Nat := 0x00fc00fc00fc00fc
def Ve : Nat := 0x050c050c55cc55cc
def Vf : Nat := 0x0a000a00aa00aa00
def Vg : Nat := 0x0c8c0c8c0c8c0c8c
def Vh : Nat := 0x11cc55cc11cc55cc
def Vi : Nat := 0x2200aaaa2200aaaa
def Vj : Nat := 0x2200ff002200ff00
def Vk : Nat := 0x2322232223222322
def Vl : Nat := 0x2f0caf00ffccff00
def Vm : Nat := 0x2f222f22ff22ff22
def Vn : Nat := 0x3300ff443300ff44
def Vo : Nat := 0x33aa33aa33aa33aa
def Vp : Nat := 0x33eeffee33eeffee
def Vq : Nat := 0x4400440044004400
def Vr : Nat := 0x4400cccc4400cccc
def Vs : Nat := 0x4444000044440000
def Vt : Nat := 0x4488448844884488
def Vu : Nat := 0x50d0505000000000
def Vv : Nat := 0x50d0505050d05050
def Vw : Nat := 0x5454545444444444
def Vx : Nat := 0x54fc54fc44cc44cc
def Vy : Nat := 0x5550555055005500
def Vz : Nat := 0x5550555055505550
def VA : Nat := 0x5588558855885588
def VB : Nat := 0x55dd555500000000
def VC : Nat := 0x5f005f005f005f00
def VD : Nat := 0x6666666666666666
def VE : Nat := 0x66ee66ee66ee66ee
def VF : Nat := 0x7722ffaa7722ffaa
def VG : Nat := 0x7744ff007744ff00
def VH : Nat := 0x7744ffcc7744ffcc
def VI : Nat := 0x7766ffee7766ffee
def VJ : Nat := 0x77cc77cc77cc77cc
def VK : Nat := 0x80aa80aa80aa80aa
def VL : Nat := 0x88ff000088ff0000
def VM : Nat := 0x99aa55aa99aa55aa
def VN : Nat := 0xa2a2a2a222222222
def VO : Nat := 0xa8a8a8a888888888
def VP : Nat := 0xaa02aa02aa22aa22
def VQ : Nat := 0xaa2aaa2aaa2aaa2a
def VR : Nat := 0xaaeeaaaaaaeeaaaa
def VS : Nat := 0xaeaeaeaeaeaeaeae
def VT : Nat := 0xaeaeaeaeeeeeeeee
def VU : Nat := 0xafaaafaaffaaffaa
def VV : Nat := 0xbbff0000bbff0000
def VW : Nat := 0xc000c000c000c000
def VX : Nat := 0xc4c4c4c444444444
def VY : Nat := 0xcc0ccc0ccc0ccc0c
def VZ : Nat := 0xcc66cc66cc66cc66
def V0 : Nat := 0xccc0ccc0cc00cc00
def V1 : Nat := 0xccee0000ccee0000
def V2 : Nat := 0xd0d0d0d0d0d0d0d0
def V3 : Nat := 0xdc88dc88dc88dc88
def V4 : Nat := 0xdd445544dd445544
def V5 : Nat := 0xddff0000ddff0000
def V6 : Nat := 0xe0e0e0e0e0e0e0e0
def V7 : Nat := 0xe2e2eeee2222eeee
def V8 : Nat := 0xeaeaeaeaeaeaeaea
def V9 : Nat := 0xee22eeeeee22eeee
def Xa : Nat := 0xeecc0000eecc0000
def Xb : Nat := 0xf0aaf0aaf0aaf0aa
def Xc : Nat := 0xf0fef0fe00ee00ee
def Xd : Nat := 0xf500f500f500f500
def Xe : Nat := 0xf8f8f8f8f8f8f8f8
def Xf : Nat := 0xfa00fa00fa00fa00
def Xg : Nat := 0xfc00fc00fc00fc00
def Xh : Nat := 0xfc8cfc8cfc8cfc8c
def Xi : Nat := 0xff0aff0aff0aff0a
def Xj : Nat := 0xff0cff0cff0cff0c
def Xk : Nat := 0xff88ff00ff88ff00
def Xl : Nat := 0xffa0ffa0ffa0ffa0
def Xm : Nat := 0xffc4ffc4ff44ff44
def Xn : Nat := 0xffdd0000ffdd0000
def Xo : Nat := 0xffddff00ffddff00

def s0_T : Nat := 0xacacacacacacacac
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,128]
def s0_QM : List Nat := [1,2,16,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[Jb,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x6666666666666666
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0xacd8acd8acd8acd8
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (255,3,[1,2,0],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (12336,3,[0,3],true) := mkSlice (w := 4) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_3 : SliceProp true s2_R s2_T (17476,3,[2,3],false) := mkSlice (w := 2) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(255,3,[1,2,0],false),(65280,3,[0,1,2],false),(12336,3,[0,3],true),(17476,3,[2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  unfold s2_Z
  simp only [List.forall_mem_cons]
  exact ⟨s2_s_0,s2_s_1,s2_s_2,s2_s_3,by simp⟩
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(1,[]),(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4,6,7,10,11,13,15],[0,1,2,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16,64,128,1024,2048,8192,32768]
def s2_QM : List Nat := [1,2,4,32,256,512,4096,16384]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 4 4 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[1,0,3,2,16,15,5,133,4,8,10,11,14,24,25,26],[12,17,19,20,6,7,9,18,21,23,27,28,29,73,88,115],[120,137,13,30,70,129,144,22,40,42,48,67,68,82,153,31],[33,34,35,36,39,43,52,56,58,63,64,69,71,75,76,77],[78,79,83,84,85,87,89,91,94,95,102,107,108,109,110,112],[117,119,121,130,134,32,38,41,44,46,49,51,53,54,57,59],[60,61,65,66,72,74,80,81,86,90,92,93,96,97,98,99],[103,104,105,106,111,113,114,116,118,122,124,125,126,131,132,138],[139,37,45,47,50,55,62,100,101,123,127,128,135,136,140,141],[143,146,147,148,149,150,151,152,142,145,154]]
def s2_d_2 : List (List Nat) := [[Jw,V3,Jv],[Jw,Xh,Jp]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [24]) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[Kk,Jw,Jv,Jp],[Kk,Jb,KZ,Ja],[0x0cdc0cdc0cdc0cdc,Jb,Jd,Ja],[K7,Jw,Jc,Jv],[K7,Jw,Jc,Ja],[K7,Jw,Jc,Jp],[Kw,Jw,Jv,Jp],[Kw,KO,Jd,Ja],[Jw,Kd,Jv,Jp],[Jw,Jb,Xh,Ja],[Jw,Km,Jv,Jp],[Jw,Km,KR,Ja],[Jw,Jc,Jv,Jp],[Jw,Jc,Xb,Ja],[Jw,V3,Jd,Ja],[Jw,Kf,Jv,Jp],[Jw,Jv,KH,Jp],[Jw,KS,KH,Ja],[0x7322732273227322,Jb,Jd,Ja],[Kd,KA,Jb,Ja],[Kd,KB,Jd,Jp],[0x8cdc8cdc8cdc8cdc,Jb,Jd,Ja],[Jb,0xaf50af50af50af50,Jc,Jd],[Jb,0xdc8cdc8cdc8cdc8c,Jd,Ja],[Jb,Kf,Jv,KI],[Jb,Jd,0xf322f322f322f322,Ja],[Ku,Kf,Jd,Ja],[KO,Jc,KZ,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 16 [0x081801016601019b,1]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 28 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[Qh,Kd,Jb,Jd,Ja],[Qh,Jb,KB,Jc,Jd],[Qh,Jb,Kf,Jd,Ja],[Jk,Kk,Jb,Jd,Ja],[Jk,Kl,Jw,Jc,Ja],[Jk,Jw,Kd,Jd,Ja],[Jk,Jw,Jc,Jv,Ja],[Jk,KA,Jc,Jd,Ja],[Jk,KO,Jc,Jd,Ja],[Ju,Jb,Jc,Jv,Jd],[JH,Jw,Jc,Jd,Jp],[JH,Jm,Jb,Jc,Jd],[JH,QT,Jb,Jc,Jd],[JH,VC,Jb,Jc,Jd],[JH,KN,Jc,Jd,Jp],[JH,Jb,KB,Jc,Jd],[JH,Jb,Jc,KE,Jd],[JH,Jb,Jc,V6,Ja],[JH,Jb,Jc,QI,Jd],[JH,Jb,Kf,Jd,Ja],[JH,Jb,Jd,KH,Ja],[Vb,Jm,Jb,Jc,Jd],[QQ,Kk,Jb,Jd,Ja],[QQ,Jw,Jc,Jv,Ja],[0x0afa0afa0afa0afa,Jb,Jc,Jv,Ja],[KU,KA,Jb,Jc,Ja],[KU,Jb,Jd,Ja,JG],[Vg,Jb,KZ,Jd,Ja],[Vg,Jb,KZ,Ja],[Kk,Jw,Jb,Jv,Ja],[Kk,Jb,Jv,Jd,Jp],[Kk,Jb,Jd,KS,Ja],[Kk,Jb,Jd,Ja,Jp],[0x0eee0eee0eee0eee,Jb,Jc,Jd,Ja],[Kl,Kw,Jb,Jd,Ja],[Kl,Jw,Jb,Kf,Ja],[Kl,Jw,Jc,Ja,Jp],[Kl,Jb,Ku,Jc,Ja],[Kl,Jb,Jc,KZ,Ja],[QR,Kw,Jb,Jd,Ja],[QR,Jw,Jc,Ja,Jp],[K7,Jb,Jc,Jv,Jd],[K7,Jb,Jc,Jd,Ja],[K7,Jb,Jc,Jd,Jp],[0x0ff00ff00ff00ff0,Jb,Jc,Ja],[0x10f010f010f010f0,Jb,Jc,Jd,Ja],[0x20f020f020f020f0,Jb,Jc,Jd,Ja],[Jx,Jb,Jd,QZ,Ja],[Jx,Ku,Jc,Jd,Ja],[0x22f222f222f222f2,Jb,Jc,Jd,Ja],[Vk,Jb,KO,Jd,Ja],[Vk,KO,Jd,Ja],[Kw,Jw,Jd,Ja,Jp],[Kw,Jb,Jv,Jd,Ja],[Kw,Jb,Jv,Jd,Jp],[Kw,Jb,KR,Jd,Ja],[J6,Jb,Jd,Ja],[Qv,Jb,Jc,Jd,Jp],[0x3f2a3f2a3f2a3f2a,Jb,Jc,Jd,Ja],[Ql,Kd,Jb,Jd,Ja],[Ql,Jb,Jc,Jd,KI],[Ql,Jb,Kf,Jd,Ja],[Jw,0x50fa50fa50fa50fa,Jc,Jd,Ja],[Jw,Jm,Jb,Jc,Jv],[Jw,0x5f505f505f505f50,Jb,Jc,Ja],[Jw,Kd,Jb,Jv,Ja],[Jw,Kd,Jd,Ja,Jp],[Jw,KA,Jb,Jc,Ja],[Jw,Jb,KB,Jc,Jv],[Jw,Jb,Jc,Jv,Ja],[Jw,Jb,Jc,Jv,KI],[Jw,Jb,Jc,Jv,Jp],[Jw,Jb,Jc,KR,Ja],[Jw,Jb,Kf,Jv,Ja],[Jw,Jb,Jv,KH,Ja],[Jw,Ku,Jc,Jd,Ja],[Jw,KB,Jc,Jd,Jp],[Jw,Km,Jd,Ja,Jp],[Jw,Jc,Jv,Jd,Jp],[Jw,Jc,Jv,KS,Ja],[Jw,Jc,Jv,Ja,Jp],[Jw,Jc,Jv,Jp],[Jw,Jc,KR,Ja,Jp],[Jw,Jc,Jd,KS,Ja],[Jw,Jc,Jd,Ja,Jp],[Jw,Jc,Jd,KI,Jp],[Jw,Kf,Jd,Ja,Jp],[JQ,Jc,Jd,Ja,Jp],[Jm,QT,Jb,Jc,Jd],[Jm,Kd,Jb,Jd,Ja],[Jm,Jb,Km,Jd,Ja],[Jm,Jb,Jc,Jv,KT],[Jm,Jb,Jc,Jd,Xj],[Jm,Jb,Jc,Jd,KI],[Jm,Jb,Jc,Jd,K4],[Jm,Jc,V8,Jd,Ja],[0x5504550455045504,Jb,Jc,Jd,Ja],[0x5540554055405540,Jb,Jc,Jd,Ja],[Vz,Jb,Jc,Jv,Ja],[Jz,Jc,Jd,Ja],[QT,Jb,Jc,Jd,Ja],[0x5d0c5d0c5d0c5d0c,Jb,Jc,Jd,Ja],[0x5f0a5f0a5f0a5f0a,Jc,Jd,Ja,Jp],[Kd,Jb,KB,Jd,Ja],[Kd,Jb,Jd,Ja,KI],[Kd,Jb,Jd,Ja,Jp],[KN,Ku,Jc,Jd,Ja],[KN,Km,Jd,Ja,Jp],[KN,Jc,Jv,Jd,Jp],[KN,Jc,Jd,KS,Ja],[KA,Jb,J0,Jc,Ja],[KA,Jb,Jc,Jd,Ja],[KA,Jb,Jc,KT,Ja],[KA,Jc,Jd,Ja,Jp],[Jb,0xaaf0aaf0aaf0aaf0,Jc,Jd,Ja],[Jb,Ku,Jc,Jv,Ja],[Jb,Ku,Jc,Jd,Ja],[Jb,KB,Jc,Jd,Jp],[Jb,KB,Kf,Jd,Ja],[Jb,0xbfaabfaabfaabfaa,Jc,Jd,Ja],[Jb,Km,Jv,Jd,Jp],[Jb,Km,KR,Jd,Ja],[Jb,Jc,V2,Jv,Ja],[Jb,Jc,0xd5c0d5c0d5c0d5c0,Jd,Ja],[Jb,Jc,0xee0eee0eee0eee0e,Jd,Ja],[Jb,Jc,Jv,KZ,Ja],[Jb,Jc,Jv,Jd,JG],[Jb,Jc,Jv,Jd,KI],[Jb,Jc,Jv,Jd,Xl],[Jb,Jc,Jv,Jd,Jp],[Jb,Jc,Jv,KT,Jp],[Jb,Jc,0xf010f010f010f010,Jd,Ja],[Jb,Jc,0xf020f020f020f020,Jd,Ja],[Jb,Jc,KR,Jd,Ja],[Jb,Jc,KR,KT,Ja],[Jb,Jc,Xb,Jd,Ja],[Jb,Jc,Jd,0xf222f222f222f222,Ja],[Jb,Jc,Jd,QZ,Jp],[Jb,Jc,Jd,0xf3a2f3a2f3a2f3a2,Ja],[Jb,Jc,Jd,Xf,Jp],[Jb,Jc,Jd,KS,Ja],[Jb,Jc,Jd,0xfbaafbaafbaafbaa,Ja],[Jb,Kf,Jv,Jd,Ja],[Jb,Kf,Jd,Ja,KI],[Jb,Jv,Jd,KH,Jp],[Jb,Jv,KT,KH,Ja],[Jb,Jd,KS,KH,Ja],[Ku,Jc,Js,Jd,Ja],[VS,Jc,Jd,Ja,Jp],[KO,Jc,Jd,Ja,Jp]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 28) (nx := s2_x_3) (decHints s2_P 179 [0x6b960fb8c4b3ba1f,0x14628c10414d0214,0x10b21c08208611c0,0xab20430b14d306b4,0x0b1c032bb1329103,0xbebfb103a01311ca,0xb5b02b5b7c1043b4,0xb7b0c10100c4102e,0xb0151b012b38c8bd,0x088b1015b7b9014d,0x7bcb01445bbaba1b,0x41cc012b0131eb02,0x4046135031b10320,0x210c09b1016b0101,756739321995]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 150 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[Qh,Jw,Jb,Jc,Jd,Ja],[Qh,Jb,Jc,Jd,Ja],[Jk,Kl,Jb,Jc,Jd,Ja],[Jk,Jw,Jc,Jd,Ja],[Jk,Jm,Jc,Jd,Ja],[Jk,Jb,Jc,Jv,Jd,Ja],[Jj,JO,Jb,Jd,Ja],[Jj,Jm,Jb,Jc,Jd,Ja],[Ju,Jb,Jc,Jd,Ja],[JH,Kl,Jb,Jc,Ja],[JH,Jx,Jb,Jc,Jd,Ja],[JH,JO,Jb,Jc,Jd,Ja],[JH,Jw,Jb,Jc,Jd,Ja],[JH,Jm,Jb,Jc,Jd],[JH,Jm,Jb,Jc,Jd,Ja],[JH,KN,Jb,Jc,Jd,Ja],[JH,Ji,Jb,Jc,Jd,Ja],[JH,0xaa0aaa0aaa0aaa0a,Jb,Jc,Jd,Ja],[JH,Jb,Ku,Jc,Jd,Ja],[JH,Jb,Jc,0xccfcccfcccfcccfc,Jd,Ja],[JH,Jb,Jc,Js,Jd,Ja],[JH,Jb,Jc,Jv,Jd,Ja],[JH,Jb,Jc,Jv,Ja],[JH,Jb,Jc,Jd,Ja],[JH,Jb,Jc,Jd,Jp],[Vb,Jb,Jc,Jd,Ja],[Vd,Jb,Jc,Jd],[Vd,Jb,Jc,Jd,Ja],[QQ,Jb,Jc,Jv,Jd,Ja],[KU,Jx,Jb,Jd,Ja],[KU,Jm,Jb,Jc,Jd,Ja],[KU,Jb,Jc,Jd,Ja,Jp],[KU,Jb,Jd,Ja,Jt],[Kk,Jb,Jv,Jd,Ja],[Kk,Jb,Jd,Ja],[Kl,Jw,Jb,Jc,Ja],[Kl,Jb,Jc,Jd,Ja,Jp],[QR,Jb,Jc,Jd,Ja,Jp],[Jx,Jb,JI,Jd,Ja],[Jx,Jb,Jc,Jv,Jd,Ja],[Kw,Jb,Jd,Ja],[Kw,Jb,Jd,Ja,Jp],[Qv,Jb,Jc,Jd,Ja],[Ql,Jw,Jb,Jc,Jd,Ja],[Ql,Jb,Jc,Jd,Ja],[Jw,Jm,Jb,Jc,Jd,Ja],[Jw,Kd,Jb,Jd,Ja],[Jw,Jb,KB,Jc,Jd,Ja],[Jw,Jb,Jc,Jv,Jd,Ja],[Jw,Jb,Jc,Jv,Ja],[Jw,Jb,Jc,Jd,Ja],[Jw,Jb,Jc,Jd,Ja,KI],[Jw,Jb,Jc,Jd,Ja,Jp],[Jw,Jb,Kf,Jd,Ja],[Jw,Jc,Jd,Ja,Jp],[JQ,Jb,Jc,Jd,Ja],[0x5454545454545454,Jc,Jd,Ja],[Jm,JM,Jb,Jc,Jd,Ja],[Jm,KA,Jb,Jc,Jd,Ja],[Jm,Jb,J0,Jc,Jd,Ja],[Jm,Jb,Jc,Jv,Jd],[Jm,Jb,Jc,Jd,0xf5f0f5f0f5f0f5f0,Ja],[Jm,Jb,Jc,Jd,KT,Ja],[Jm,Jb,Jc,Jd,Ja],[Jm,Jb,Jc,Jd,Ja,Jp],[Jm,Jb,Jc,Jd,Ja,Qg],[Jm,Jc,Jd,Ja,Jp],[Vz,Jb,Jc,Jd,Ja],[VC,Jb,Jc,Jd,Ja],[0x7070707070707070,Jb,Jc,Ja],[K9,Jb,Jc,Jd],[K9,Jb,Jc,Jd,Ja],[Kd,Jb,Jd,Ja],[KN,Jb,Jc,Jv,Jd,Ja],[KN,Jc,Jd,Ja,Jp],[0xa0aaa0aaa0aaa0aa,Jc,Jd,Ja],[KA,Jb,Jc,Jd,Ja],[0xa8a8a8a8a8a8a8a8,Jc,Jd,Ja],[Ji,Jb,Jc,Jd,Ja,Qg],[Ji,Jc,Jd,Ja,Jp],[Jb,Jq,Jc,Jd,Ja],[Jb,Ku,Jc,Jd,Ja],[Jb,VS,Jc,Jd,Ja],[Jb,KB,Jc,Jd,Ja],[Jb,KO,Jc,Jd,Ja],[Jb,J0,Jc,Jd,Ja,Jp],[Jb,0xc0f0c0f0c0f0c0f0,Jc,Jd,Ja],[Jb,JI,Jc,Jd,Ja,Jp],[Jb,JI,Jd,Ja,Jt],[Jb,Km,Jc,Jd,Ja,Jp],[Jb,Km,Jd,Ja],[Jb,Km,Jd,Ja,Jp],[Jb,Jc,V2,Jd,Ja],[Jb,Jc,KE,Jd,Ja],[Jb,Jc,V6,Jd,Ja],[Jb,Jc,V8,Jd,Ja],[Jb,Jc,QI,Jd,Ja],[Jb,Jc,K3,Jd,Ja],[Jb,Jc,Js,Jv,Jd,Ja],[Jb,Jc,Jv,Jd,KS,Ja],[Jb,Jc,Jv,Jd,KH,Ja],[Jb,Jc,Jv,Jd,Ja],[Jb,Jc,Jv,Jd,Ja,Jp],[Jb,Jc,Jv,Jd,Ja,Jt],[Jb,Jc,Jv,Jd,Jp],[Jb,Jc,Jv,KT,Ja],[Jb,Jc,Jv,Ja,Qg],[Jb,Jc,KZ,Jd,Ja],[Jb,Jc,KZ,Ja],[Jb,Jc,KR,Jd,Ja],[Jb,Jc,KR,Jd,Ja,Jp],[Jb,Jc,0xf0c0f0c0f0c0f0c0,Jd,Ja],[Jb,Jc,Jd,QZ,Ja],[Jb,Jc,Jd,Xd],[Jb,Jc,Jd,Xd,Ja],[Jb,Jc,Jd,Xf,Ja],[Jb,Jc,Jd,KS,Ja],[Jb,Jc,Jd,KT,Ja,Jp],[Jb,Jc,Jd,Xg],[Jb,Jc,Jd,Xg,Ja],[Jb,Jc,Jd,Ja,Xi],[Jb,Jc,Jd,Ja,Xj],[Jb,Jc,Jd,Ja,JG],[Jb,Jc,Jd,Ja,KI],[Jb,Jc,Jd,Ja,QO],[Jb,Jc,Jd,Ja,Xl],[Jb,Jc,Jd,Ja,Jp],[Jb,Jc,Jd,Ja,K4],[Jb,Jc,Jd,Xi],[Jb,Jc,Jd,QO],[Jb,Jc,0xf0faf0faf0faf0fa,Ja],[Jb,Jc,Xe,Ja],[Jb,Kf,Jd,Ja],[Jb,Jv,Jd,KH,Ja],[Jb,Jd,KH,Ja],[KO,Jc,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 150) (nx := s2_x_4) (decHints s2_P 975 [0x389b30f0160f2f5f,0xbec0e1f6c30315c6,0x2bb3c1082f132915,0x54f230b2153f29a1,0x1052f10ab1a27ac0,0x3c1ffc037c115f03,0x308b30bd112f3032,0x1b7b30eb2c160f21,0x4c32363f0321f2f4,0x235d3f0cb6b331f1,0x31b5f05361f1535c,0x61f2b03cc0db05f1,0x020532015c302303,0x03030351bcb17313,0x10303b303015c303,0x4b1fb27acbc01010,0x3f273f018c02f010,0xf3045f3c5f11c011,0xb7d20120102101d5,0x0ab8d202026d5d04,0x13d9dc039d2c011d,0xc713d3b1f0dc54f7,0x101013013ad0d1f6,0xf101281f14f0235f,0xd313cd1031b1f332,0x262f01e4f2ad42fd,0xded72f10f01a0f30,0x3f10304c2021bc2f,0x1010d10f03c223f0,0xbb9c01001f811fed,0x2f106201fe3f300f,0xf24f231265f92f0b,0xc100f40f012d01a0,0xb70f1092f3a2f13a,0x50f0da90f80f20ff,0x2c13c0123210105d,0x10b0f23fd11f75f0,0x103271f321f10a2f,0x75f72f1030f20f10,0xf9d40fe2f10e3f9b,0x013d0b2fb0f29ce2,0xc1b90f80f2dcdc2f,0x2c0f12021d1fd2fd,0xf0f4f5251f010101,0x021207233f143fb3,0x54c52120de0f1212,0x13b2e0f15c02c3f0,0x3d3fd0f152124c02,0x0301310323151f52,0x06b21214c0212f0f,0xc1003f21f1010101,0x1041f1a3f34f2c26,0xb41f1093f83f123c,0xc3f20201035c010c,0xf011cb3f0b51f10f,0x30323253f3c0f263,0x060f31fbdb5f3010,0x010c1f61f2024c01,0xf210201232101c5f,0x5b3d207b21010171,0x3062f302120122f0,0x52f3201012010b4f,0xc2f93f0d0f310101,0x01004f3f3f1d0f31,0xb294f021014f2321,0x123243f1db023218,0x01010201cc2f1f02,0xa5f70f7c264f1201,0x2c02bc101073017d,0x08d180f202012127,0x41f2121013e1f32f,0xd85f190f2d20f91f,0x3084f74f3ddf3f06,0x0195fe0f91f02c10,0xfc3232f0f023030c,0x1f1ec3ac030104d1,0x30f44f2bc1ec3aca,0x4fd2f21301031010,0x2f030101301742f0,0x010202145f2e5f10,0xa0fa3f055f2bc101,0x1f13c01036c10102,0x01012bc355f044f9,0xc10c4f3113f30102,0x3f3025f381f13138,0x303131324f130312,0x106c334f10101010,0x33f306c37103123c,0x01010101010d4f31,0xf95f2a5f1eb065f1,0x12b0210202b85f50,24491762928]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 136 = s2_d_5.length := rfl
def s2_d_6 : List (List Nat) := [[Jk,Jb,Jc,Jd,Ja],[Jj,Jb,Jc,Jd,Ja],[JH,Jb,Jc,Jd,Ja],[0x0a0a0a0a0a0a0a0a,Jb,Jc,Jd,Ja],[KU,Jb,Jc,Jd,Ja],[Kl,Jb,Jc,Jd,Ja],[Jx,Jb,Jc,Jd,Ja],[0x3030303030303030,Jb,Jc,Jd,Ja],[JO,Jb,Jc,Jd,Ja],[Jy,Jb,Jc,Jd,Ja],[Jw,Jb,Jc,Jd,Ja],[Jm,Jb,Jc,Jd,Ja],[JL,Jb,Jc,Jd,Ja],[KN,Jb,Jc,Jd,Ja],[Ji,Jb,Jc,Jd,Ja],[Jb,J0,Jc,Jd,Ja],[Jb,JI,Jc,Jd,Ja],[Jb,Jc,Js,Jd,Ja],[Jb,Jc,Jv,Jd,Ja],[Jb,Jc,Jd,KT,Ja],[Jb,Jc,Jd,0xfcfcfcfcfcfcfcfc,Ja],[Jb,Jc,Jd,Ja,Jp],[Jb,Jc,Jd,Ja,Jt],[Jb,Jc,Jd,Ja,Qg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 136) (nx := s2_x_5) (decHints s2_P 377 [0xf41f93f191f0135f,0x0180f09b3bb9ab81,0x390fcc13a00b3101,0xf4b3b0131eb01db6,0xcb0c38b47b1b2b73,0x3f017c4b3b50306b,0x2f010151fd3f34ff,0x6d7d15dc3f04f01d,0x73f060f154f3c8d0,0x13f1017c09bdc29d,0x11b0adec5d23f14f,0xa10e2f1010101010,0xf32f101010101502,0xffc84f130f94f025,0x010a0f02f68f4fa4,0x10f1fabddcd10101,0xd9d4012fbd101010,0xfc2062f10281f9c1,0x82f1b2fb4f02072f,0x0b126ded99c1df1f,0xc15f016bcb00ffd2,0x10101a2f20f705f2,0xf50f1092fac22f10,0x70f0d42f1017b040,0xdb0f10143f08b2d2,0x1ec01d4fe1f24f0e,0x1033f1f2f0102c0f,0xadf0f2b0f0f5bc4f,0x40ffc2a1f5c53f12,0x11f83f212fbd21f0,0xf044f6c163f0fdbb,0x4b3b201f012b1f64,0x122f014b3b31f0fb,0x11c61f21f082f71f,0xde3fe4f01052fc2f,0x0fddcd71f50f18c4,0x7db0f9c0d1d9c1d7,0x1d0fe0f003f13c0f,0x311f83fd1f74f103,0xc1f630a3fb3fdc0c,0x04c10301ff2f8d10,0xb31f10f01000f32d,15]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_x_6 := toC16 s2_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_6 : 24 = s2_d_6.length := rfl
def s2_d_7 : List (List Nat) := [[Jb,Jc,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_7 : LevelN true s2_T 7 s2_d_7 := levelStep_fast (nl := 24) (nx := s2_x_6) (decHints s2_P 25 [0x1babeb6b7cadb40c,0xb8b0b92b7b583bcb,0x0000bb9bfbcc5b64]) s2_cfg s2_l_6 s2_n_6 rfl (by decide +kernel)
def s2_x_7 := toC16 s2_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_7 : 1 = s2_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 8 := lowSearch s2_B s2_l_7 (by decide +kernel)

def s3_T : Nat := 0x88f0f7a288f0f7a2
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3435973836,8,[0,2,3,4],false) := mkSlice (w := 2) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(3435973836,8,[0,2,3,4],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,5,7,8,9,10,12,13,14,15,20,21,22,23,27,31],[0,2,3,4,6,11,16,17,18,19,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,32,128,256,512,1024,4096,8192,16384,32768,1048576,2097152,4194304,8388608,134217728,2147483648]
def s3_QM : List Nat := [1,4,8,16,64,2048,65536,131072,262144,524288,16777216,33554432,67108864,268435456,536870912,1073741824]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1]]
def s3_d_8 : List (List Nat) := [[Jb,Jc,Jd,Ja,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_8 : LevelN true s3_T 8 s3_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [1]) s3_cfg (LevelN_nil true s3_T 7) rfl rfl (by decide +kernel)
def s3_x_8 := toC16 s3_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_8 : 1 = s3_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 9 := lowSearch s3_B s3_l_8 (by decide +kernel)

def s4_T : Nat := 0xaac0d580aac0d580
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (4042322160,8,[0,1,3,4],false) := mkSlice (w := 4) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(4042322160,8,[0,1,3,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[7,8,10,12,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,6,9,11,13,16,17,18,19,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [128,256,1024,4096,16384,32768,4194304,8388608,33554432,134217728,536870912,2147483648]
def s4_QM : List Nat := [1,2,4,8,16,32,64,512,2048,8192,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,1073741824]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1]]
def s4_d_8 : List (List Nat) := [[Jb,Jc,Jd,Ja,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_8 : LevelN true s4_T 8 s4_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [1]) s4_cfg (LevelN_nil true s4_T 7) rfl rfl (by decide +kernel)
def s4_x_8 := toC16 s4_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_8 : 1 = s4_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 9 := lowSearch s4_B s4_l_8 (by decide +kernel)

def s5_T : Nat := 0x078a078a078a078a
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (3084,3,[0,3],false) := mkSlice (w := 2) s5_B s1_B s1_L (by decide +kernel)
def s5_Z : List SliceD := [(43690,3,[3,2,1],true),(3084,3,[0,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,128,256,512,1024]
def s5_QM : List Nat := [1,4,16,32,64,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,1,3,4,5]]
def s5_d_3 : List (List Nat) := [[Jk,JL,Jd,Ja],[JL,Jb,Xe,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[Jk,Jb,Jc,Jd,Ja],[JL,Jb,Jd,Ja],[Ji,Jb,Jc,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 6 [1191956]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 3 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[Jb,Jc,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 3) (nx := s5_x_4) (decHints s5_P 7 [1196805]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 1 = s5_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 0x07778aaa07778aaa
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,9,13),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(4278255360,6,[0,1,2,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,5,7,9,11,15,16,17,18,20,21,22,24,25,26],[0,2,4,6,8,10,12,13,14,19,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,32,128,512,2048,32768,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864]
def s6_QM : List Nat := [1,4,16,64,256,1024,4096,8192,16384,524288,8388608,134217728,268435456,536870912,1073741824,2147483648]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1]]
def s6_d_6 : List (List Nat) := [[Jb,Jc,Jd,Ja,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [1]) s6_cfg (LevelN_nil true s6_T 5) rfl rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_6 : 1 = s6_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 0x2e2e2e2e2e2e2e2e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[Jb,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_2 : 1 = s7_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 0x802e802e802e802e
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (255,3,[0,1,2],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (34952,3,[2,3],true) := mkSlice (w := 3) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (41120,3,[1,3],true) := mkSlice (w := 5) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(255,3,[0,1,2],false),(34952,3,[2,3],true),(41120,3,[1,3],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,s8_s_2,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,15],[0,4,6,7,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,32768]
def s8_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 3 3 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,4,3,6,12,5,7,8,11,9,10,13,14,15],[16,17,18,19]]
def s8_d_2 : List (List Nat) := [[Jj,VK,J0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_2 : 1 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[Jj,Qv,Jb,J0],[Jj,Jr,J0,Ja],[Jj,Jb,J0,K4],[Kk,Jb,J0,Ja],[VK,J0,Jc,Ja],[0xa222a222a222a222,Jc,Jd,Ja],[VQ,J0,Jc,Ja],[VQ,Jc,Jd,Ja],[Jb,VW,Jc,K4],[Jb,J0,VY,Ja],[Jb,Jc,Jv,K4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 1) (nx := s8_x_2) (decHints s8_P 4 [16451]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 11 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[Q8,Jb,J0,Jc,Ja],[Q8,Jb,Jc,Jd,Ja],[Jj,Jr,Jc,Jd,Ja],[Jj,Jb,J0,Jd,Ja],[Jj,Jb,J0,Ja],[JH,Jb,J0,Jc,Ja],[Kk,Jb,Jc,Jd,Ja],[0x30f030f030f030f0,Jb,Jc,Jd,Ja],[Qv,Jb,J0,Jc,Ja],[Jr,Jc,Jd,Ja],[Jb,VW,J0,Jc,Ja],[Jb,J0,Jc,Jv,Ja],[Jb,J0,Jc,Ja,K4],[Jb,VY,Jc,Jd,Ja],[Jb,Jc,0xf030f030f030f030,Jd,Ja],[Jb,Jc,Jd,Ja,K4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 11) (nx := s8_x_3) (decHints s8_P 30 [0x470130231b60b13b,0x617a52ba50418596,43]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 16 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[Jk,Jb,Jc,Jd,Ja],[Jj,Jb,Jc,Jd,Ja],[JH,Jb,Jc,Jd,Ja],[KU,Jb,Jc,Ja],[Ji,Jb,Jc,Jd,Ja],[Jb,J0,Jc,Jd,Ja],[Jb,J0,Jc,Ja],[Jb,JI,Jc,Jd,Ja],[Jb,Jc,Jv,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 16) (nx := s8_x_4) (decHints s8_P 74 [0x132670102101028b,0x29125b031028506b,0x37b2010201020101,0x0a44b2b10913b501,0x3b0b021201b12028,8481]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 9 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[Jb,Jc,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 9) (nx := s8_x_5) (decHints s8_P 14 [0x71a31b050b948106]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 1 = s8_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 0x8ffa8ffa8ffa8ffa
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (4369,3,[2,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (17476,3,[2,3],false) := mkSlice (w := 2) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(4369,3,[2,3],false),(17476,3,[2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,s9_s_1,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,32768]
def s9_QM : List Nat := [1,4,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s9_d_3 : List (List Nat) := [[Jb,Jc,Jv,Qg],[Ku,Jc,Jd,Ja],[KO,Jc,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 3 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[JH,Jb,Jc,Jd,Ja],[Kl,Jb,Jc,Jd,Ja],[Jb,Jc,Jv,Jd,Ja],[Jb,Jc,Jd,Ja,Qg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 3) (nx := s9_x_3) (decHints s9_P 12 [0x0000201201041035]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 4 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[Jb,Jc,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (decHints s9_P 9 [13509857302]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 1 = s9_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def stop_T : Nat := 0xd8e250ee882200ee
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,40,44),(3,1,9),(4,2,18),(5,12,44)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,9,[1,4,5,0,3],false) := mkSlice (w := 4) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446462603027742720,9,[1,2,5,0,3],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446744069414584320,9,[1,4,2,0,3],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17361376567555522560,8,[1,5,0,3],false) := mkSlice (w := 20) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462598732840960,8,[1,2,0,3],false) := mkSlice (w := 48) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (14757395258967641292,7,[3,0,2,5,4],true) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (252645135,7,[0,1,4,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (13889313184910721216,6,[3,0,5,4],true) := mkSlice (w := 6) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (14757395255531667456,6,[3,0,2,4],true) := mkSlice (w := 34) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (17361641477096079360,6,[1,4,0,3],false) := mkSlice (w := 36) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (15728880,3,[0,1,4],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (88304527626320,3,[5,1,3],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (93823560581120,3,[2,1,3],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (67553994426286080,3,[5,0,1],false) := mkSlice (w := 20) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (13835269164735971328,3,[4,5,0],false) := mkSlice (w := 14) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14699973484109365248,3,[4,2,0],false) := mkSlice (w := 42) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (18374686479671623680,3,[1,2,0],false) := mkSlice (w := 56) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (134744072,3,[3,4],true) := mkSlice (w := 3) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (2155905152,3,[3,4],true) := mkSlice (w := 7) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (2694840320,3,[1,3],true) := mkSlice (w := 21) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (52982716563456,3,[0,3],false) := mkSlice (w := 36) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (578721382569869312,3,[3,4],true) := mkSlice (w := 35) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (723390690146385920,3,[1,3],true) := mkSlice (w := 49) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (3472275312702652416,3,[0,3],false) := mkSlice (w := 52) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,9,[1,4,5,0,3],false),(18446462603027742720,9,[1,2,5,0,3],false),(18446744069414584320,9,[1,4,2,0,3],false),(17361376567555522560,8,[1,5,0,3],false),(18446462598732840960,8,[1,2,0,3],false),(14757395258967641292,7,[3,0,2,5,4],true),(252645135,7,[0,1,4,3],false),(13889313184910721216,6,[3,0,5,4],true),(14757395255531667456,6,[3,0,2,4],true),(17361641477096079360,6,[1,4,0,3],false),(15728880,3,[0,1,4],false),(88304527626320,3,[5,1,3],false),(93823560581120,3,[2,1,3],false),(67553994426286080,3,[5,0,1],false),(13835269164735971328,3,[4,5,0],false),(14699973484109365248,3,[4,2,0],false),(18374686479671623680,3,[1,2,0],false),(134744072,3,[3,4],true),(2155905152,3,[3,4],true),(2694840320,3,[1,3],true),(52982716563456,3,[0,3],false),(578721382569869312,3,[3,4],true),(723390690146385920,3,[1,3],true),(3472275312702652416,3,[0,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(17,[]),(20,[]),(12,[]),(14,[]),(22,[]),(7,[]),(13,[]),(8,[(0,0,1)]),(6,[(0,0,3)]),(4,[(1,0,3)]),(23,[]),(1,[(2,3,4),(0,1,2)]),(9,[]),(1,[(0,3,4),(0,1,2)]),(6,[(2,0,3)]),(6,[(2,1,3),(3,4,0)]),(16,[]),(18,[]),(3,[]),(5,[(2,0,4)]),(5,[(2,0,4),(0,2,3)]),(6,[(0,1,2),(3,4,3)]),(0,[(2,3,4),(0,3,4)]),(10,[]),(2,[(2,0,4),(0,3,4)]),(6,[]),(9,[(0,2,3)]),(7,[(0,0,1),(1,4,2)]),(2,[(2,0,4),(3,5,3)]),(6,[(0,1,2)]),(6,[(2,1,3),(0,1,2)]),(1,[(3,0,4),(0,1,2)]),(2,[(2,3,4),(3,3,4)]),(1,[(3,0,3),(0,3,4),(0,1,2),(1,0,4)]),(1,[(3,0,3),(0,1,2)]),(11,[]),(2,[(2,0,4),(0,3,4),(0,0,1)]),(6,[(2,1,3)]),(6,[(0,1,3)]),(8,[]),(6,[(0,1,2),(1,4,3)]),(1,[(3,0,3),(0,3,4),(1,0,4)]),(9,[(2,2,3)]),(1,[(2,3,4)]),(1,[(0,3,4)]),(21,[]),(2,[(0,0,1),(3,5,3),(3,6,4)]),(1,[(0,1,2),(2,0,4),(1,6,3)]),(1,[(2,0,4),(1,5,3)]),(2,[(0,0,1),(3,5,3),(1,5,4)]),(2,[(0,0,4),(3,5,3)]),(2,[(3,3,4),(3,5,0)]),(2,[(2,0,3),(3,5,4)]),(1,[(0,1,2),(2,0,3),(1,6,4)]),(1,[(2,0,3),(1,5,4)]),(5,[(0,0,4)]),(2,[(0,3,4),(1,3,4)]),(5,[(0,0,4),(0,2,3)]),(1,[(0,1,2),(0,3,4),(1,6,0)]),(5,[(2,0,4),(0,0,1),(0,2,3)]),(5,[(2,0,4),(0,0,1)]),(1,[(0,1,2),(1,0,4),(0,6,3)]),(1,[(2,0,4),(0,1,2)]),(1,[(2,0,4)]),(2,[(0,3,4),(3,5,0)]),(1,[(2,0,3),(0,1,2)]),(1,[(2,0,3)]),(1,[(3,3,4),(0,1,2)]),(1,[(3,3,4)]),(1,[(3,0,4)]),(1,[(3,0,3)]),(1,[(0,1,2),(1,3,4)]),(1,[(1,3,4)]),(6,[(2,1,3),(3,4,0),(0,1,2)]),(7,[(0,0,1)]),(19,[]),(1,[(0,1,2),(3,0,4),(3,6,3)]),(0,[(0,0,4)]),(1,[(0,1,2),(2,3,4),(1,6,0)]),(2,[(0,0,3)]),(15,[]),(1,[(2,3,4),(3,0,4),(0,1,2)]),(6,[(2,1,3),(0,1,2),(3,5,3)]),(1,[(3,0,3),(0,1,2),(1,0,4)]),(1,[(3,0,3),(1,0,4)]),(1,[(0,3,4),(0,1,2),(1,5,6)]),(1,[(2,0,4),(0,1,2),(3,3,4),(1,7,0)]),(1,[(2,0,4),(3,3,4),(1,6,0)]),(1,[(2,3,4),(0,1,2),(3,3,4),(1,5,7)]),(1,[(2,3,4),(3,3,4),(1,5,6)]),(1,[(0,1,2),(3,3,4),(1,6,0)]),(1,[(3,3,4),(1,5,0)]),(4,[(0,0,3),(1,0,3)]),(4,[(2,0,3),(3,0,2)]),(2,[(0,0,1),(3,5,3)]),(1,[(2,0,4),(3,3,4),(0,1,2)]),(1,[(2,0,4),(3,3,4)]),(1,[(0,0,4),(0,1,2)]),(1,[(0,0,4)]),(2,[(2,3,4),(3,3,4),(1,5,6)]),(6,[(2,1,3),(0,1,2),(1,5,3)]),(1,[(0,3,4),(0,1,2),(1,0,4)]),(1,[(0,3,4),(1,0,4)]),(2,[(0,3,4),(0,0,1)]),(2,[(0,3,4)]),(1,[(1,0,3),(0,1,2)]),(1,[(1,0,3)]),(1,[(0,3,4),(1,0,3),(0,1,2)]),(1,[(0,3,4),(1,0,3)]),(1,[(0,0,3),(0,1,2)]),(1,[(0,0,3),(0,1,2),(1,0,4)]),(1,[(0,0,3),(1,0,4)]),(1,[(0,0,3)]),(0,[(2,0,4),(3,5,3)]),(0,[(0,0,1),(3,5,3),(1,5,4)]),(2,[(0,0,1),(1,0,4),(3,5,4)]),(2,[(2,0,4)]),(2,[(3,3,4)]),(0,[(3,3,4),(3,5,1)]),(1,[(0,1,2),(3,3,4),(3,6,0)]),(1,[(3,3,4),(3,5,0)]),(2,[(2,3,4),(0,0,1)]),(1,[(2,3,4),(3,3,4),(0,1,2)]),(1,[(2,3,4),(3,3,4)]),(2,[(2,3,4)]),(2,[(0,0,1),(3,5,4)]),(1,[(2,0,4),(0,3,4),(0,1,2)]),(2,[(2,0,4),(0,0,1)]),(1,[(2,0,4),(0,3,4)]),(2,[(0,0,1),(2,0,4),(1,6,3)]),(2,[(2,0,4),(1,5,3)]),(1,[(0,1,2),(1,0,4),(0,3,4),(3,7,6)]),(2,[(1,3,4)]),(1,[(0,3,4),(3,5,2)]),(1,[(0,3,4),(3,5,1)]),(1,[(0,3,4),(3,5,1),(0,6,2)]),(2,[(2,0,3),(0,0,1)]),(2,[(2,0,3)]),(2,[(0,0,1),(2,0,3),(1,6,4)]),(2,[(2,0,3),(1,5,4)]),(1,[(3,0,3),(0,1,2),(2,5,4)]),(1,[(3,0,3),(2,5,4)]),(1,[(0,1,2),(3,0,3),(3,6,4)]),(1,[(0,1,2),(3,0,3),(1,6,4)]),(2,[(0,0,1),(1,0,3),(2,6,4),(3,5,4)]),(2,[(0,0,1),(1,0,3),(3,5,4)]),(1,[(3,0,3),(3,3,4),(0,1,2)]),(1,[(3,0,3),(3,3,4)]),(1,[(2,3,4),(1,5,0)]),(1,[(0,3,4),(0,1,2),(2,3,4),(1,7,0)]),(1,[(0,3,4),(2,3,4),(1,6,0)]),(1,[(0,3,4),(1,0,4),(3,5,6)]),(4,[]),(1,[(0,1,2),(3,5,4)]),(1,[(0,1,2),(3,5,3)]),(1,[(0,1,2),(1,5,3)]),(4,[(2,0,3),(3,0,3)]),(3,[(1,0,3),(2,4,1)]),(3,[(1,0,3)]),(1,[(0,1,2),(3,5,0)]),(3,[(3,0,2),(3,4,1)]),(1,[(3,0,3),(0,1,2),(1,0,4),(3,6,7)]),(0,[(0,0,1),(3,5,3),(3,6,4)]),(3,[(1,0,3),(3,0,2),(3,5,1)]),(1,[(0,1,2),(1,0,4),(0,0,3),(3,7,6)]),(1,[(1,0,4),(0,5,3)]),(1,[(2,3,4),(3,0,4)]),(0,[(3,3,4),(2,3,4),(1,6,5)]),(0,[(0,0,1),(3,5,3)]),(1,[(3,0,3),(0,3,4),(1,0,4),(0,1,2),(3,8,7)]),(1,[(2,0,4),(3,0,3),(0,3,4),(0,1,2)]),(1,[(2,0,4),(3,0,3),(0,3,4)]),(1,[(0,3,4),(0,1,2),(1,0,4),(3,6,7)]),(1,[(0,3,4),(0,1,2),(1,3,4)]),(1,[(0,3,4),(1,3,4)]),(0,[(2,0,4),(0,3,4)]),(0,[(2,0,4),(0,3,4),(0,0,1)]),(2,[(0,3,4),(3,5,2)]),(1,[(2,3,4),(0,3,4),(0,1,2)]),(0,[(0,3,4),(3,5,2)]),(2,[(2,3,4),(0,3,4)]),(1,[(2,3,4),(0,3,4)]),(0,[(0,3,4),(0,0,1)]),(1,[(0,1,2),(1,5,4)]),(1,[(3,0,3),(3,5,4)]),(0,[(0,3,4),(1,3,4)]),(1,[(3,0,3),(1,5,4)]),(1,[(2,0,4),(3,5,3)]),(1,[(0,1,2),(2,0,4),(3,6,3)]),(0,[(0,3,4)]),(1,[(0,1,2),(3,5,0),(2,3,4),(1,7,0)]),(1,[(0,1,2),(1,5,0),(2,3,4),(1,7,0)]),(1,[(3,0,3),(3,0,4),(0,1,2)]),(1,[(3,0,3),(3,0,4)]),(1,[(3,3,4),(0,1,2),(2,3,4),(1,7,0)]),(1,[(3,3,4),(2,3,4),(1,6,0)]),(1,[(0,3,4),(1,5,0)]),(0,[(0,3,4),(3,5,0)]),(1,[(1,0,4),(0,0,3),(3,6,5)]),(1,[(0,1,2),(3,5,4),(3,6,3)]),(1,[(0,1,2),(1,5,4),(0,3,6)]),(1,[(0,1,2),(1,5,3),(2,6,4)]),(1,[(0,1,2),(1,5,3),(0,6,4)]),(1,[(0,1,2),(1,5,3),(0,0,6)]),(1,[(0,1,2),(0,5,0)]),(6,[(0,1,2),(3,4,3),(3,5,0)]),(6,[(0,1,2),(2,4,3),(3,5,0)]),(6,[(0,1,2),(0,4,3)]),(1,[(0,1,2),(1,0,4),(3,0,3),(3,7,4)]),(1,[(1,0,4),(3,0,3),(3,6,4)]),(1,[(3,0,3),(3,5,1),(0,6,2),(1,0,4),(3,7,8)]),(1,[(1,0,4),(3,0,3),(3,6,1)]),(1,[(3,0,3),(3,5,1)]),(1,[(3,0,4),(0,1,2),(0,5,3)]),(1,[(3,0,4),(0,5,3)]),(1,[(3,0,4),(3,5,3)]),(1,[(3,0,3),(0,1,2),(2,0,4),(1,7,5)]),(1,[(3,0,3),(2,0,4),(1,6,5)]),(1,[(2,0,4),(3,5,3),(3,6,2)]),(0,[(2,0,4),(3,5,3),(3,6,2)]),(2,[(2,0,4),(3,5,3),(3,6,2)]),(1,[(2,0,4),(3,5,3),(3,6,1)]),(1,[(2,0,4),(3,5,3),(3,6,1),(0,7,2)]),(1,[(3,0,4),(0,1,2),(1,0,4)]),(1,[(3,0,4),(1,0,4)]),(0,[(0,0,1),(1,0,4),(3,5,4)]),(1,[(0,1,2),(1,0,4),(2,6,3)]),(1,[(3,0,3),(0,1,2),(1,0,4),(2,7,3)]),(1,[(3,0,3),(1,0,4),(2,6,3)]),(1,[(1,0,4),(2,5,3)]),(1,[(0,1,2),(0,0,4),(3,6,3)]),(1,[(0,0,4),(3,5,3)]),(0,[(2,0,4)]),(1,[(2,3,4),(0,1,2),(3,6,4)]),(1,[(2,3,4),(0,1,2),(1,5,6)]),(1,[(0,1,2),(1,3,4),(2,6,0)]),(1,[(1,3,4),(2,5,0)]),(1,[(0,0,4),(0,1,2),(1,3,4)]),(1,[(0,0,4),(1,3,4)]),(1,[(0,3,4),(0,1,2),(1,6,4)]),(0,[(0,0,1),(3,5,4)]),(1,[(0,1,2),(1,5,0)]),(0,[(2,0,4),(0,0,1)]),(1,[(3,0,4),(0,3,4),(0,1,2)]),(1,[(3,0,4),(0,3,4)]),(1,[(3,0,3),(0,1,2),(1,0,4),(0,3,4),(3,8,7)]),(2,[(0,0,4)]),(9,[(1,2,3)]),(2,[(3,3,4),(3,5,1)]),(1,[(0,3,4),(0,1,2),(3,5,0)]),(1,[(0,3,4),(3,5,0)]),(1,[(2,3,4),(0,3,4),(0,1,2),(1,6,7)]),(0,[(2,3,4),(3,3,4)]),(1,[(0,1,2),(2,0,3),(3,6,4)]),(0,[(2,3,4),(0,0,1)]),(1,[(2,0,3),(3,5,4)]),(0,[(0,0,1),(2,0,3),(1,6,4)]),(0,[(2,0,3),(1,5,4)]),(0,[(3,3,4)]),(1,[(0,1,2),(1,0,3),(2,6,4)]),(1,[(1,0,3),(2,5,4)]),(0,[(0,0,1),(1,0,3),(2,6,4),(3,5,4)]),(0,[(0,0,1),(1,0,3),(3,5,4)]),(0,[(2,0,3),(3,5,4)]),(0,[(2,3,4)]),(0,[(2,0,4),(1,5,3)]),(1,[(3,0,3),(0,3,4),(0,1,2)]),(0,[(0,0,1),(2,0,4),(1,6,3)]),(1,[(3,0,3),(0,3,4)]),(0,[(2,0,3),(0,0,1)]),(0,[(3,3,4),(3,5,0)]),(0,[(1,3,4)]),(0,[(0,0,4),(3,5,3)]),(0,[(0,0,3)]),(0,[(2,0,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,5,6,7,17,21,27,31,33,34,35,37,38,39,44,46,49,53,54,55,59,60,62,63],[0,4,8,9,10,11,12,13,14,15,16,18,19,20,22,23,24,25,26,28,29,30,32,36,40,41,42,43,45,47,48,50,51,52,56,57,58,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,32,64,128,131072,2097152,134217728,2147483648,8589934592,17179869184,34359738368,137438953472,274877906944,549755813888,17592186044416,70368744177664,562949953421312,9007199254740992,18014398509481984,36028797018963968,576460752303423488,1152921504606846976,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,16,256,512,1024,2048,4096,8192,16384,32768,65536,262144,524288,1048576,4194304,8388608,16777216,33554432,67108864,268435456,536870912,1073741824,4294967296,68719476736,1099511627776,2199023255552,4398046511104,8796093022208,35184372088832,140737488355328,281474976710656,1125899906842624,2251799813685248,4503599627370496,72057594037927936,144115188075855872,288230376151711744,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 275 275 274877906943 26 38 274877906944 (ofL [274877906945,18014398509547520,4294967296,281474976711680,67108864,4398046511120,288230376152760320,68719476736,4503599627386880,1073741824,70368744177920,16777216,1099511627780,72057594038190080,17179869184,1125899906846720]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,268435455]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,3,2,4,6,5,7,16,17,8,23,10,35,12,45],[9,80,39,11,26,14,19,20,15,281,21,27,42,22,24,25],[75,287,282,305,28,74,283,299,13,30,276,280,285,297,323,278],[284,286,296,307,320,321,324,29,36,47,277,288,293,294,301,343],[33,40,279,289,298,322,327,333,369,48,295,300,325,330,362,373],[383,403,37,292,304,326,342,347,349,361,366,375,378,391,414,31],[291,302,303,306,309,310,339,341,344,345,346,359,371,372,381,382],[405,406,32,38,46,50,52,53,54,55,85,275,290,308,311,318],[328,331,332,335,338,350,355,360,365,376,377,379,384,392,393,394],[396,400,404,408,412,420,607,34,41,51,56,57,317,319,329,334],[340,348,354,356,357,363,364,367,368,370,374,387,389,395,397,399],[542,608,18,58,67,312,313,314,351,352,358,380,386,398,402,407],[413,417,421,506,517,519,543,554,646,59,60,62,63,78,86,87],[336,337,385,409,415,431,456,501,503,534,537,544,553,555,599,611],[628,634,686,49,64,65,66,69,73,83,84,92,96,353,388,390],[401,410,411,427,432,433,434,440,453,457,458,476,477,493,495,499],[502,516,525,526,531,536,561,572,580,582,600]]
def stop_d_3 : List (List Nat) := [[Jj,JF,JD,Je],[Ju,QU,Jf,Je],[JJ,Jq,Je,QL],[JJ,Jq,QY,Ja],[Jo,JR,Je,Jl],[JP,Qc,Je,Ja],[JP,QC,Je,Ja],[JZ,Ji,Je,Jl],[JZ,Jb,Kn,Jl],[Vl,Jb,Jc,JB],[Jn,Qw,Js,Je],[Jq,JB,QY,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 12 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[Q6,JP,Jq,Je,Ja],[Jk,Jn,JK,Jf,Je],[JN,Jo,JK,Je,Ja],[Jj,Qj,Jb,JD,Ja],[Jj,KV,JF,Jf,Je],[Jj,JJ,Jb,JD,Je],[Jj,JJ,Jb,Je,Jl],[Jj,Jo,Jm,Je,Jl],[Jj,Jo,Kx,Je,Jl],[Jj,Jo,Ji,Je,Jl],[Jj,Jo,JT,Je,Jl],[Jj,Jo,Jb,Kn,Jl],[Jj,Jo,Jb,KF,Jl],[Jj,Jn,Jb,JD,Je],[Jj,Jn,Jb,Kq,Je],[Jj,Kh,KM,Ja,Jg],[Jj,Jm,JF,Jf,Je],[Jj,Jm,Jf,Ka,Je],[Jj,JF,Jb,Je,Jl],[Jj,JF,JD,Jd,Jh],[Jj,Jr,JD,Je,Ja],[Jj,JT,Jb,Jf,KF],[Jj,Jb,JB,Je,Jl],[Jj,Jb,JD,Je,Jl],[Ju,Jo,Jb,Je,Jl],[Ju,Jn,Jm,Jf,Je],[Ju,Jn,Ji,Jf,Je],[Ju,Jn,Jq,Jf,Je],[Ju,JW,Ji,Jf,Ja],[Ju,Jm,J1,Jf,Je],[Ju,Jm,Jf,KC,Je],[Ju,Kz,Jb,Jf,Je],[Ju,J8,Jb,Je,Jl],[Ju,QV,Jf,Je,Ja],[Ju,Ji,Jf,JA,Ja],[Ju,Jb,Jf,JB,Je],[Ju,Jb,Jf,Je,QJ],[Ju,Jb,Jf,Je,QK],[Ju,Jb,Jf,Kr,Ja],[Ju,Jb,Jf,JA,Ja],[0x02ee0eee22eeeeee,Jb,Jf,Je,Ja],[Ve,JR,Jb,Jf,Ja],[0x0cee00eeccee00ee,Jb,Jf,Je,Ja],[Qj,JJ,Jb,Jc,Ja],[Qj,Jb,Jc,JB,Ja],[JY,JJ,Jb,Jc,Ja],[JY,Jo,Jm,Jc,Ja],[JY,Jo,Kx,Jc,Ja],[JY,Jo,Ji,Jc,Ja],[JY,Jo,Ji,Jc,Jl],[JY,Jo,JT,Jc,Ja],[JY,Jo,Jb,Js,Ja],[JY,Jn,Ji,Jb,Jc],[JY,JF,Jb,Jc,Ja],[JY,Jb,Jc,JB,Ja],[JY,Jb,Jc,JD,Ja],[Vh,Jn,Jb,Jf,Je],[JJ,JP,Jq,Je,Ja],[JJ,Jq,Jf,Je,Ja],[JJ,Jq,Jd,QL,Jh],[Jo,JZ,Jb,Je,Jl],[Jo,Vl,Jb,Jc,Ja],[Jo,JK,Jf,Kr,Ja],[Jo,Ky,Jc,Je,Ja],[Jo,Ky,Jc,Je,Jl],[Jo,JR,Jf,Je,Ja],[Jo,JR,Jd,Jl,Jh],[Jo,VI,Jf,Je,Ja],[Jo,Ji,Jc,KF,Jl],[Jo,Jb,Je,JE,Jl],[Jo,Jq,Je,Ja,Jl],[JP,JZ,Jq,Je,Ja],[JP,Jn,Jq,Je,Ja],[JP,Qc,Jd,Ja,Jh],[JP,QC,Jd,Ja,Jh],[JP,Jq,JB,Je,Ja],[JP,Jq,Je,Ja,QL],[JP,Jq,Je,Ja,Jl],[JP,Jq,QY,Ja],[Kv,JK,Jf,Je,Ja],[Qr,Jn,Jb,Jf,Je],[Qr,Jb,Jf,Je,Ja],[KL,Kh,Jr,Ja,Jg],[JZ,Jm,Jf,Je,Ja],[JZ,Ji,Jf,Je,Ja],[JZ,Ji,Jd,Jl,Jh],[JZ,Jb,Jf,Kn,Ja],[JZ,Jb,Ko,Jl,Jh],[JZ,Jb,Kp,Jd,Jl],[JZ,Jb,Je,Ja,Jl],[Qs,Jm,Jf,Je,Ja],[Jn,KW,Jb,Je,Jl],[Jn,Vp,Jb,Jf,Je],[Jn,Qw,Jb,Jc,Je],[Jn,Ky,Jb,Jc,Je],[Jn,JR,Jb,Jf,Je],[Jn,Ji,Jq,Jf,Je],[Jn,Ji,Jf,KC,Je],[Jn,Ji,Js,Je,J4],[Jn,Jb,V7,Je,Ja],[J6,Kh,Jr,Ja,Jg],[Jy,Jf,Kn,Ja,J5],[JC,Jz,Jf,Je,Ja],[JV,JW,Jf,Ja],[Vu,JS,Jf,Ja,Jt],[Qw,Jf,Js,Je,Ja],[JK,JF,Jf,Je,Ja],[JK,JS,Jf,Je,Ja],[JK,Jf,Ka,Je,Ja],[Jz,Qz,Jf,Je,Ja],[Jz,Jf,Jc,JA,Ja],[Qx,JS,Jf,Je,Ja],[Qx,Jb,Jf,Je,Ja],[JR,Jb,Jf,Je,Jl],[JR,Jb,Jf,JA,Ja],[QU,Jf,Js,Je,Ja],[Ks,Jb,Je,Ja,Jl],[Ks,Jf,Kn,Ja],[Ks,Jf,JB,Je,Ja],[Qa,Jb,Je,Ja,Jl],[JF,Jq,Jf,Je,Ja],[JF,Jc,JD,Je,Ja],[Qc,Jb,Jf,Je,Ja],[Qc,Jq,Jf,Je,Ja],[VM,Jf,Jc,Je,Ja],[Ji,Jq,Jf,Je,Jl],[Ji,Jq,Jf,JA,Ja],[Ji,Jf,QG,Je,Ja],[JS,Jc,JD,Je,Ja],[JT,Jq,Jf,Je,Ja],[Jb,Jf,JB,Je,JE],[Jb,Jf,V4,Je,Ja],[Jb,Jf,QW,Kr,Ja],[Jb,Jc,Kn,JB,Jl],[Jb,Jc,JB,Je,Q4],[Jb,Jc,JD,0xf2f0faf02200aa00,Ja],[QC,Jq,Jf,Je,Ja],[Jq,Jf,Ka,Je,Ja],[Jq,Jf,KC,Je,Ja],[Jq,Jf,JB,Je,Ja],[Jq,Jf,Kq,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 12) (nx := stop_x_3) (decHints stop_P 93 [0x04f04f4e8f01eb6c,0x00e04fbc17c5f0df,0xdf10fc102e8f0e8f,0xd010d219a0df19a0,0x5d2d0dfbcfd01fd4,0xd2101014105f0df1,0x0eb50f0fd6deb0d0,0xc0ebc7c7c16d4d01,0x1d30131d21211d07,0x50f0d04f13fc170f,964048]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 141 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[Q6,JP,Jq,Jd,Ja,Jh],[Jk,Jj,Jn,Jb,Jf,Je],[Jk,Jj,Jm,Jf,Je],[Jk,Jn,JK,Jf,Jd,Jh],[Jk,Jn,Jb,Jf,Je,Jt],[Jk,Jn,Jb,Jc,Je,J4],[Jk,JC,JW,Jc,Ja,Jg],[Jk,JK,Jf,Je,Ja],[Jk,Jz,JM,Je,Ja,Jg],[Jk,Jz,J7,Jc,Je,Ja],[Jk,Jb,KP,Jf,Je,Ja],[Jk,Jq,Jf,Je,Ja],[JN,Jo,Jm,Jc,Je,Ja],[JN,Jo,JK,Jd,Ja,Jh],[JN,Jo,Jb,Je,Ja,Jt],[JN,Jn,Jm,Jb,Jc,Je],[JN,JK,Jb,Jf,Je,Ja],[JN,Jb,Jc,JB,Je,Ja],[JN,Jb,Jc,JD,Je,Ja],[Jj,KV,Jn,Jb,Jf,Je],[Jj,KV,JF,Jf,Jd,Jh],[Jj,JJ,Jn,Jb,Jf,Je],[Jj,JJ,Jb,Jf,Je,Ja],[Jj,JJ,Jb,JD,Jd,Jh],[Jj,JJ,Jb,Jd,Jl,Jh],[Jj,Jx,Kh,Jr,Ja,Jg],[Jj,Jx,JW,Ji,Ja,Jg],[Jj,Jx,Ji,JA,Ja,Jg],[Jj,Jo,Jm,Jf,Je,Ja],[Jj,Jo,Jm,Jd,Jl,Jh],[Jj,Jo,Kx,Jd,Jl,Jh],[Jj,Jo,Ji,Jf,Je,Ja],[Jj,Jo,Ji,Jd,Jl,Jh],[Jj,Jo,JT,Jd,Jl,Jh],[Jj,Jo,Jb,Jf,Kn,Ja],[Jj,Jo,Jb,Ko,Jl,Jh],[Jj,Jo,Jb,Kp,Jd,Jl],[Jj,Jo,Jb,KG,Jl,Jh],[Jj,Jo,Jb,Je,Ja,Jl],[Jj,Jo,Jb,Je,Jl],[Jj,Jo,Jb,Jd,KJ,Jl],[Jj,JP,Jq,Je,Ja],[Jj,JO,Kh,Jr,Ja,Jg],[Jj,Jn,Jm,Jb,Jf,Je],[Jj,Jn,JF,Jb,Jf,Je],[Jj,Jn,Ji,Jb,Jf,Je],[Jj,Jn,Jb,KY,Jf,Je],[Jj,Jn,Jb,Jf,Je,Jp],[Jj,Jn,Jb,JD,Jd,Jh],[Jj,Jn,Jb,Kq,Jd,Jh],[Jj,Jn,Jb,Je,Jl],[Jj,K8,Jb,Jf,Je,Ja],[Jj,Kh,Jr,Jb,Jf,Ja],[Jj,Kh,Jr,Jf,Ja],[Jj,Ki,KM,Ja,Jg,Jh],[Jj,JW,Ji,Jb,Jf,Ja],[Jj,Jm,JF,Jf,Jd,Jh],[Jj,Jm,Jr,Jf,Je,Ja],[Jj,Jm,Jb,Jf,Je,Jl],[Jj,Jm,Jf,Ka,Jd,Jh],[Jj,Kx,Jb,Jf,Je,Jl],[Jj,JR,Jb,Jf,Je,Ja],[Jj,Kj,KM,Jd,Ja,Jg],[Jj,KM,Jr,Je,Ja,Jg],[Jj,KM,Jb,Je,Ja,Jg],[Jj,JF,Jb,Jf,Je,Ja],[Jj,JF,Jb,Jd,Jl,Jh],[Jj,KX,Jr,Je,Ja,Jg],[Jj,Ji,Jr,Jf,Je,Ja],[Jj,Ji,Jb,Jf,Je,Jl],[Jj,Ji,Jb,Jf,JA,Ja],[Jj,Ji,Jb,J2,Je,Ja],[Jj,Ji,Jq,Jf,Je,Ja],[Jj,Ji,Jf,Kg,Je,Ja],[Jj,Jr,JD,Jd,Ja,Jh],[Jj,JT,Jb,Jf,KG,Jh],[Jj,JT,Jb,Jf,Je,Ja],[Jj,JT,Jb,Jf,Je,Jl],[Jj,JT,Jb,Jf,Jd,KJ],[Jj,Jb,Jf,Ka,Je,Ja],[Jj,Jb,Jf,JB,Je,Ja],[Jj,Jb,Jf,JD,Je,Ja],[Jj,Jb,Jf,QH,Je,Ja],[Jj,Jb,Jf,Kq,Je,Ja],[Jj,Jb,Jf,KF,Jl],[Jj,Jb,JB,Jd,Jl,Jh],[Jj,Jb,JD,Je,Ja],[Jj,Jb,JD,Jd,Jl,Jh],[Q9,Jb,Jf,JB,Je,Ja],[Ju,KK,Jb,Jf,Je,Ja],[Ju,JU,Jb,Jf,Je,Ja],[Ju,Jo,Jb,Jf,Je,Ja],[Ju,Jo,Jb,Jd,Jl,Jh],[Ju,Jn,Jm,Jf,Jd,Jh],[Ju,Jn,Ji,Jf,Jd,Jh],[Ju,Jn,Jb,Jf,Je],[Ju,Jn,Jb,Jf,Je,Ja],[Ju,Jn,Jq,Jf,Jd,Jh],[Ju,JW,Ji,Jc,Ja,Jg],[Ju,JQ,Ji,Jf,Ja,Jh],[Ju,Jm,J1,Jf,Jd,Jh],[Ju,Jm,Jf,KC,Jd,Jh],[Ju,Jm,Jf,Je],[Ju,Jm,Jf,Je,Ja],[Ju,JX,Ji,Jf,Jd,Ja],[Ju,Kz,Jb,Jf,Jd,Jh],[Ju,J8,Jb,Jf,Je,Ja],[Ju,J8,Jb,Jd,Jl,Jh],[Ju,Ji,Jb,Jf,Je,Ja],[Ju,Ji,Jf,Je,Ja],[Ju,Ji,Jc,JA,Ja,Jg],[Ju,Jb,J1,Jf,Je,Ja],[Ju,Jb,Jf,KC,Je,Ja],[Ju,Jb,Jf,JB,Jd,Jh],[Ju,Jb,Jf,Je,Xc,Ja],[Ju,Jb,Jf,Je,J4,Ja],[Ju,Jb,Jf,Je,Jl],[Ju,Jb,Jc,JA,Ja,Jg],[Ju,Jq,Jf,Je,Ja],[Vc,Jo,Jb,Jc,Je,Ja],[0x04ae04ae44ee44ee,Ji,Jc,Je,Ja,Jg],[0x050a050a55aa55aa,Jz,Jc,Je,Ja,Jg],[Ve,JR,Jb,Jc,Ja,Jg],[KK,Jn,Jb,Js,Je,Ja],[KK,Jn,Jb,Je,Ja,Jt],[KK,Jb,Jc,JB,Je,Ja],[Qj,Jb,Jf,Jc,JD,Ja],[Qj,Jb,Jc,JD,Ja],[JU,Ji,Jf,Js,Je,Ja],[JU,Ji,Jc,Je,JG,Jg],[JY,Jo,Jb,Jc,Ja],[JY,Jo,Jb,Jc,Ja,Jl],[JY,Jn,Jb,Jc,Ja],[JY,Jm,Jb,Jf,Jc,Ja],[JY,Kx,Jb,Jf,Jc,Ja],[JY,Ji,Jb,Jf,Jc,Ja],[JY,Ji,Jb,Jf,Jc,Jl],[JY,JT,Jb,Jf,Jc,Ja],[JY,Jb,Jf,Js,Ja],[KV,JF,Jf,Jc,Je,Ja],[Vh,Jn,Jb,Jf,Jd,Jh],[JJ,JP,Jq,Jd,Ja,Jh],[JJ,Jb,Jf,Je,Ja,Jt],[JJ,Jb,Jc,JD,Je,Ja],[JJ,Jb,Jc,Je,J4,Ja],[JJ,Jb,Jc,Je,Ja,Jl],[JJ,Jq,Jf,Jd,Ja,Jh],[JJ,KY,Jf,Jc,Je,Ja],[Jx,Ji,KP,Je,Ja,Jg],[Jo,JZ,Jb,Jf,Je,Ja],[Jo,JZ,Jb,Jd,Jl,Jh],[Jo,Jy,Jb,Je,Ja,Jl],[Jo,Jy,Jf,Kn,Ja],[Jo,Jy,Jf,JB,Je,Ja],[Jo,Jy,Jf,Je,Ja,J5],[Jo,Jm,Jf,Jc,Kr,Ja],[Jo,Jm,Jc,Je,Ja,Jl],[Jo,Kx,Jc,Je,Ja,Jl],[Jo,JK,Jf,Je,Ja],[Jo,Ky,Jc,Jd,Ja,Jh],[Jo,Ky,Jc,Jd,Jl,Jh],[Jo,JR,Jf,Jd,Ja,Jh],[Jo,Ks,Jf,Je,Ja],[Jo,VF,Jf,Jc,Je,Ja],[Jo,VI,Jf,Jd,Ja,Jh],[Jo,Ji,Jf,Je,Ja,Jt],[Jo,Ji,Jc,KG,Jl,Jh],[Jo,Ji,Jc,Je,J4,Ja],[Jo,Ji,Jc,Je,Ja,Jl],[Jo,Ji,Jc,Je,Jl],[Jo,Ji,Jc,Jd,KJ,Jl],[Jo,JT,Jc,Je,Ja,Jl],[Jo,Jb,Jf,QW,Je,Ja],[Jo,Jb,Jf,Je,Ja,JE],[Jo,Jb,Jf,Kr,Ja,Jt],[Jo,Jb,Jc,Kn,Ja,Jl],[Jo,Jb,Jc,JB,Je,Jl],[Jo,Jb,Jc,KF,Ja,Jl],[Jo,Jb,Jc,Je,Ja,Q4],[Jo,Jb,Jc,Je,J5,Jl],[Jo,Jb,Jc,Kr,Ja,Jl],[Jo,Jb,Js,Je,Ja,Jl],[Jo,Jb,Jd,JE,Jl,Jh],[Jo,Jq,Jf,Je,Ja],[Jo,Jq,Jd,Ja,Jl,Jh],[JP,JZ,Jq,Jd,Ja,Jh],[JP,Jn,Jq,Jd,Ja,Jh],[JP,Jq,Jf,Je,Ja],[JP,Jq,JB,Jd,Ja,Jh],[JP,Jq,Je,Ja],[JP,Jq,Jd,Ja,QL,Jh],[JP,Jq,Jd,Ja,Jl,Jh],[Kv,Jm,Jf,Jc,Je,Ja],[Kv,JK,Jf,Jd,Ja,Jh],[Kv,Jb,Jf,Je,Ja,Jt],[Kv,Jb,Jc,Je,Ja,Jl],[Qr,Jn,Jb,Jf,Jd,Jh],[Qr,Jb,Jf,Jd,Ja,Jh],[KL,Ki,Jr,Ja,Jg,Jh],[KL,Kj,Jr,Jd,Ja,Jg],[KL,Jr,Jb,Je,Ja,Jg],[KL,Jr,Je,Ja,Jg],[JZ,Jm,Jf,Jd,Ja,Jh],[JZ,Ji,Jf,Jd,Ja,Jh],[JZ,Jb,Jf,Ko,Ja,Jh],[JZ,Jb,Jf,Kp,Jd,Ja],[JZ,Jb,Jf,Je,Ja],[JZ,Jb,Jd,Ja,Jl,Jh],[Qs,Jm,Jf,Jd,Ja,Jh],[Qs,Jb,Jf,Je,Ja],[Vm,Ji,Jc,Je,Ja,Jg],[Jn,Qt,Jb,Jf,Jc,Je],[Jn,Qu,Jb,Jc,Je,Ja],[Jn,KW,Jb,Jf,Je],[Jn,KW,Jb,Jf,Je,Ja],[Jn,KW,Jb,Jd,Jl,Jh],[Jn,Vp,Jb,Jf,Jd,Jh],[Jn,0x3f0cff00ffccff00,Jb,Jc,Je,Ja],[Jn,Jy,Jb,Je,Ja,Jl],[Jn,Jm,Jf,Js,Je,Ja],[Jn,JK,Jb,Jf,Je,Ja],[Jn,Ky,Jb,Jc,Jd,Jh],[Jn,JR,Jb,Jf,Jd,Jh],[Jn,Qa,Jb,Jf,Je,Ja],[Jn,Ji,Jb,Jf,Je,Jt],[Jn,Ji,Jb,Jc,Je,J4],[Jn,Ji,Jb,Jc,Je,Jl],[Jn,Ji,Jq,Jf,Jd,Jh],[Jn,Ji,KY,Jf,Jc,Je],[Jn,Ji,Jf,Jc,Je,Jp],[Jn,Ji,Jf,KC,Jd,Jh],[Jn,Ji,Jf,Js,Je],[Jn,Ji,Jf,Js,Je,Ja],[Jn,Jb,Jq,Jf,Je,Ja],[Jn,Jb,Jf,Jc,JB,Je],[Jn,Jb,Jf,Jc,Je,J5],[Jn,Jb,Jf,KC,Je,Ja],[Jn,Jb,Jf,Je,Ja,JE],[Jn,Jb,Jf,Je,JE],[Jn,Jb,Jc,JD,Je,Ja],[Jn,Jb,Jc,Kq,Je,Ja],[Jn,Jb,Js,Je,J4,Ja],[Jn,Jb,Je,J4,Ja,Jt],[Jn,Jq,Jf,Je,Ja],[Vn,Jb,Jf,Je,Ja,JE],[K8,Ji,Jf,Jc,Je,Ja],[Qt,Jb,Jf,Jc,Je,Ja],[J6,Ki,Jr,Ja,Jg,Jh],[J6,Kj,Jr,Jd,Ja,Jg],[J6,KM,Jb,Je,Ja,Jg],[J6,Jr,Jb,Je,Ja,Jg],[J6,Jr,Je,Ja,Jg],[J6,Jq,Je,Ja,Jg],[Qu,Jb,Jc,Je,Ja],[KW,Jb,Jf,Je,Ja],[Jy,Jb,Jf,JB,Je,Ja],[Jy,Jb,Jf,KF,Ja,Jl],[Jy,Jb,Jf,Je,Ja,J5],[Jy,Jf,Ko,Ja,J5,Jh],[Jy,Jf,Kp,Jd,Ja,J5],[Vt,Jz,Jc,Je,Ja,Jg],[JC,JW,Jr,Jc,Ja,Jg],[JC,JW,Jb,Jf,Ja],[JC,Jz,Jf,Jd,Ja,Jh],[JC,Jz,Jc,Je,Ja,Jg],[JC,Qy,Jb,Je,Ja,Jg],[JC,VE,Ji,Je,Ja,Jg],[JC,Ji,Jf,Je,Ja,Jp],[JV,JW,Ji,Jc,Ja,Jg],[JV,JW,Jc,Ja,Jg],[JV,JQ,Jf,Ja,Jh],[JV,JX,Jf,Jd,Ja],[JV,Ji,Jf,Je,Ja],[JV,Ji,Jc,JA,Ja,Jg],[JV,Jb,Jf,Je,Ja],[JV,Jb,Jc,JA,Ja,Jg],[Vu,JS,Jf,Jc,Ja],[Vv,JS,Jf,Ja,Jt,Jh],[Kh,Jr,Jf,Jc,Ja],[Kh,Jr,Jc,Ja,JG,Jg],[JW,Jz,Jc,Ja,Jg],[JW,Ji,Jf,Js,Ja],[JW,Ji,Jc,Ja,JG,Jg],[Qw,Jb,Jf,Jc,Je,Ja],[Jm,JF,Jf,Jc,Je,Ja],[Jm,Jr,Jc,Qf,Ja,Jg],[Jm,JS,Jf,Jc,Je,Ja],[Jm,J1,Jf,Js,Je,Ja],[Jm,Jf,Jc,Ka,Je,Ja],[JK,JF,Jf,Jd,Ja,Jh],[JK,JS,Jf,Jd,Ja,Jh],[JK,Jb,J1,Jf,Je,Ja],[JK,Jf,Ka,Jd,Ja,Jh],[VA,Jr,Jc,Je,Ja,Jg],[Jz,Qz,Jf,Jd,Ja,Jh],[Jz,Qz,Jc,Je,Ja,Jg],[Jz,JM,Je,Ja,Jg],[Jz,Ji,Jf,Jc,Je,Ja],[Jz,Jb,Jc,JA,Ja,Jg],[Jz,Jb,Jc,JA,Jg],[Jz,J7,Jc,Je,Ja],[Jz,Jf,Jc,Je,Ja],[Jz,Jc,Je,Qm,Ja,Jg],[Jz,Jc,Je,0xf5faf5fa55aa55aa,Ja,Jg],[Jz,Jc,JA,Ja,Jp,Jg],[Jz,Jc,JA,Ja,Jg],[Jz,J3,Je,Ja,Jg],[Ky,Jb,Jf,Jc,Je,Ja],[Ky,Jb,Jf,Jc,Je,Jl],[Qx,JS,Jf,Jd,Ja,Jh],[Qx,Jb,Jf,Jd,Ja,Jh],[JR,Ji,Jb,Jf,Je,Ja],[JR,Jb,Jf,Je,Ja],[JR,Jb,Jf,Jd,Jl,Jh],[JR,Jb,Jc,JA,Ja,Jg],[VB,JS,Jf,Jd,Ja,Jt],[QU,Jb,Jf,Jc,Je,Ja],[0x5d005500dd005500,Jb,Jf,Jc,Je,Ja],[Ks,Jb,Jf,Je,Ja],[Ks,Jb,Jd,Ja,Jl,Jh],[Ks,Jf,Ko,Ja,Jh],[Ks,Jf,JB,Jd,Ja,Jh],[Ks,Jf,Kp,Jd,Ja],[Qy,Jb,Je,Ja,Jg],[Kz,Jb,Jf,Js,Je,Ja],[Kz,Jb,Jf,Je,Ja,Jt],[Kz,Jb,Jc,Je,Ja,Jl],[VG,Jb,Jc,Je,Ja,Jl],[Qa,Jb,Jf,Je,Ja],[Qa,Jb,Jd,Ja,Jl,Jh],[VH,Jb,Jf,Je,Ja],[VJ,Jb,Je,Ja,Jg],[J8,Jb,Jc,KF,Ja,Jl],[J8,Jb,Js,Je,Ja,Jl],[JF,Jb,Jf,Je,Ja,Jt],[JF,Jb,Jc,Je,J4,Ja],[JF,Jb,Jc,Je,Ja,Jl],[JF,Jq,Jf,Jd,Ja,Jh],[JF,Jc,JD,Jd,Ja,Jh],[Qb,Jq,Je,Ja],[Qc,Jb,Jf,Jd,Ja,Jh],[Qc,Jq,Jf,Jd,Ja,Jh],[VM,Jf,Jc,Jd,Ja,Jh],[QV,Jf,Js,Je,Ja],[Ji,Jb,KP,Jf,Je,Ja],[Ji,Jb,Jf,Jc,KF,Jl],[Ji,Jb,Jf,Je,Ja,JE],[Ji,Jb,Jf,JA,Ja,Jt],[Ji,Jq,Jf,Je,Ja],[Ji,Jq,Jf,Jd,Jl,Jh],[Ji,Jq,Jc,JA,Ja,Jg],[Ji,Jf,Jc,JA,Ja,Jp],[Ji,Jf,Js,Je,JA,Ja],[Ji,Jf,Js,Je,J4,Ja],[Ji,Jf,Js,Je,Jl],[Ji,Jf,Js,JA,Ja],[Ji,Jc,QG,Je,Ja,Jg],[Ji,Jc,0xe4eee4ee44ee44ee,Je,Ja,Jg],[Ji,Jc,JA,Ja,JG,Jg],[Jr,Jq,Jf,Je,Ja],[Jr,Jc,Qf,Ja,JG,Jg],[Jr,Jc,Qf,Ja,Jp,Jg],[JS,Jb,Jf,Je,Ja,Jt],[JS,Jf,Js,Je,Ja],[JS,Jf,Je,Ja,Jt],[JS,Jc,JD,Jd,Ja,Jh],[JT,Jb,Jf,Jc,KF,Ja],[JT,Jq,Jf,Jd,Ja,Jh],[JT,Jf,Js,Je,Ja],[K1,Jf,Js,Je,Ja],[Jb,Jq,Jf,Je,Ja,Jl],[Jb,Ke,Jf,Je,Ja,JE],[Jb,J1,Jc,JD,Je,Ja],[Jb,VZ,Je,Ja,Jg],[Jb,Jf,Jc,Kn,JB,Ja],[Jb,Jf,Jc,Kn,Ja,J5],[Jb,Jf,Jc,JB,Je,Jl],[Jb,Jf,Jc,JB,Kr,Ja],[Jb,Jf,Jc,Je,0xfc54f050cc440000,Ja],[Jb,Jf,Jc,Kr,Ja,J5],[Jb,Jf,Ka,Je,Ja,Jt],[Jb,Jf,JB,J3,Je,Ja],[Jb,Jf,JB,Js,Je,Ja],[Jb,Jf,JB,Je,Ja,Jt],[Jb,Jf,JB,Jd,JE,Jh],[Jb,Jf,V4,Jd,Ja,Jh],[Jb,Jf,QG,Je,Ja],[Jb,Jf,V7,Je,Ja],[Jb,Jf,V9,Je,Ja],[Jb,Jf,K2,Je,Ja],[Jb,Jf,Kq,Je,Ja,Jt],[Jb,Jf,KQ,JA,Ja],[Jb,Jf,Js,Je,QJ,Ja],[Jb,Jf,Js,Je,QK,Ja],[Jb,Jf,Js,Kr,Ja],[Jb,Jf,Js,JA,Ja],[Jb,Jf,Je,QJ,Ja,Jt],[Jb,Jf,Je,0xf3c0ffcc3300ffcc,Ja],[Jb,Jf,Je,QK,Ja,Jt],[Jb,Jf,Je,Ja,Xm],[Jb,Jf,Je,JE,Jl],[Jb,Jf,Kr,Ja,Jt],[Jb,Jf,JA,Ja,Jt],[Jb,Jc,Ka,Je,J4,Ja],[Jb,Jc,Ko,JB,Jl,Jh],[Jb,Jc,0xd8d0d8d088008800,Ja,Jg],[Jb,Jc,0xd8f0d8f088008800,Ja,Jg],[Jb,Jc,JB,JD,Je,Ja],[Jb,Jc,JB,Kp,Jd,Jl],[Jb,Jc,JB,Je,J4,Ja],[Jb,Jc,JB,Je,Ja,Jl],[Jb,Jc,JD,Je,Ja,Jl],[Jb,Jc,K2,JA,Ja,Jg],[Jb,Jc,JA,Ja,JG,Jg],[Jb,Jc,Qf,Ja,JG,Jg],[Jb,J3,JA,Ja,Jg],[Jb,J2,Je,Ja,JE],[QC,Jq,Jf,Jd,Ja,Jh],[Jq,Jf,Ka,Jd,Ja,Jh],[Jq,Jf,KC,Jd,Ja,Jh],[Jq,Jf,JB,Jd,Ja,Jh],[Jq,Jf,Kq,Jd,Ja,Jh],[Jq,Jf,Je,Ja,Jl],[Jq,J2,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 141) (nx := stop_x_4) (decHints stop_P 1209 [0xcb04f041d1f0a1df,0xfc1fcf8f0281f020,0x2020fc20251f7230,0xd39f0fd194f0195f,0x39f43f007f21d0ff,0x70f00f64f561f0fd,0x0df180fb4f70f20f,0x0feb01c0f86feb25,0x56ff7f0196feb0d2,0x3fbcc2f7cc2f7c12,0x0e1f1d5dc4f5d100,0xf6c6da6f6d31f6d1,0xf17c5d02debe2fb6,0xc6cbc1d90feb6d84,0xf0aa0df01014f2f6,0xf00f52fe6f114f02,0x250df80f13f10f70,0xfebf1f180f00f20f,0x0df010210106f210,0x20f1014f1daf10ed,0x90f3bf01f0f0752f,0x90f1380df81f27c1,0xf14f014f210702bc,0x010f10f52f127f37,0x0dfeb150f65fdaf1,0xa0df01015bf05d46,0xdeb75f17df0f010a,0xf181f2cb95f7d7d1,0x1000f90f42d39f32,0x460df180f99f87f4,0x4f0f02d12127d6c1,0x9f32f90f0d90f4d0,0x034f2eb0df0216f3,0xcc0a2f2b7f08d0df,0x6f06f30f01ff8fcc,0x0f106f02030f62fc,0xf72f72f062f201f3,0x1f8c20708c2f8f91,0x91f2022c0df70209,0x20237f82f72f001f,0x590dfc7f8d8d082f,0x92f030f2072f92f2,0x2590df58f291fcb1,0x24ffb0dfa2f0cb8c,0x02cb020cc8d2a7f0,0x70158f202c7f0202,0xfc31df0c01062f20,0x01089f413eb0dff6,0x138f44f26f4d0404,0xfad3da1f36f9da1f,0xf11fbd21f9d11a0d,0x21254f9d11a0dfa0,0x1f2ad12121f2b0f1,0x129d160f2a0f1212,0xf2bd1ca0dfb0f23d,0x211f129d1ca0dfb0,0x70f55f47f212a1f1,0x174f46f04166f64f,0x144f0d6bf4055f40,0x1f147fc0f049deb9,0x22f84fa6f31f84fe,0x3e4f125f0313d2f0,0xc31ad7c310e4f35f,0xe0df269f0b1fa0fb,0x56fc2fb2f194ffd3,0x2b1f01035f325f03,0xf94f140f450f56f1,0x0fb2f313133d5d50,0x1f1d340f5cbd40f5,0xf063f53f20148f01,0x85f3a0df69f48fd2,0x185f0d0df59f6d30,0x8131089f16c40f48,0x1d2f0a1fcc301301,0x01e2f032f2c0f010,0x01c1f66f2f2f1e2f,0xdf50f0132f2c0f01,0xbf0a4fc1fe7f1290,0x46fa4f04fd7f74f2,0x14e7f90d1f50fd7f,0xfb4f1376f63f876f,0xfc4ff7f100e96f86,0xdfe1fa6fe1f31f03,0x4fb6ff7f03f108d0,0x06f8d0dfd4f0b6fc,0x1f12f1f12121d4f3,0x0df01245fc6ff1ff,0x3f04a0df01f2312c,0xf45f1e6fd0f2fc13,0x50f341fd6f1e8fe6,0x2e8f13f1b0f2d0f1,0x3e8f323fe8f2023f,0x8f2590df0341fe8f,0x3f37f27f0c0f30fe,0xf12021cb23f21cb1,0xdf80f87f100f4055,0x1228fc0f441f0fb0,0x02f121262f13fc1f,0x12181002f101002f,0x80353f63f1215102,0x7303030e4fe4f321,0x12f403f4f0f4ff4f,0x2f0323012f2b312f,0xf130307032323031,0x101005f05f13ec0d,0xf72f030312f03030,0x11b0c52f55fd6f08,0x1f091fd4f101261f,0x51f76f63f43f33f8,0x815f79ff4f15f15f,0xd0f294f10102579f,0x7f07f18fd0f2b2f1,0xdf256fc31df04701,0x17f0c41c2fe6f380,0x2014bf40dc0df05f,0xf25f022f322f0303,0xf10182f337f25f35,0xf1014a0df1445f45,0x10f333f1018d0322,0x010155f20f27f54f,0xbf3147f28f66f37f,0xf014240f10124f04,0x5bf0c0f99f120c17,0x0f13f65f02050f01,0xf300c79f5bf65f05,0x32350f2323241f08,0x338f92f0c30c300c,0x43f207f013121010,0x118f205f12121031,0x1232375f7d2161f2,0x275f65fe2f121010,0x185f0139f10250f0,0xf1051f1031010e4f,0x53f86f0a2f103039,0x02f6f1030138f63f,0x16f0313035038121,0x103a7fb31df0334f,0xdfc7f4101031b7f0,0xd2f1010101010250,0x5f01010101012120,0x2d85f26f39f0c518,0xf10321f4090f36f3,0xf32f058f95f7bfd1,0x2107bf265fe7f199,4323287329]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 424 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[Qo,Jb,J9,Je,Ja,Jg],[Q5,Jb,Jf,Jc,Je,Ja],[Q7,Jb,Jc,Je,Ja,K0],[Qp,Jb,Jf,Je,Ja],[K5,Jb,Qd,Je,Ja,Jg],[0x00a800a800880088,Jb,Jc,Je,Ja,Jg],[Jk,Jj,Jn,Jb,Jf,Jd,Jh],[Jk,Jj,Jm,Jf,Jd,Jh],[Jk,Jj,Jm,Jc,Je,Jg],[Jk,Jj,JL,Jb,Je,Ja,Jg],[Jk,Jj,Jb,Jf,Je,Ja],[Jk,Qi,Jb,Jc,Je,Jg],[Jk,K6,Ji,Jc,Je,Ja,Jg],[Jk,K6,Jb,J9,Je,Ja,Jg],[Jk,JU,Jb,Jf,Jc,Je,Ja],[Jk,QS,Jb,Jc,Ja,Jg],[Jk,Jn,Jb,Jf,Jc,Je],[Jk,Jn,Jb,Jf,Jc,Je,Ja],[Jk,Jn,Jb,Jf,Jd,Jt,Jh],[Jk,Jy,Ji,Jc,Je,Ja,Jg],[Jk,Jy,Jb,Jf,Je,Ja],[Jk,JC,JQ,Jc,Ja,Jg,Jh],[Jk,JC,JX,Jc,Jd,Ja,Jg],[Jk,JC,Ji,Jc,Je,Ja,Jg],[Jk,JC,Jb,Jc,Je,Ja,Jg],[Jk,JV,Jb,Jc,Je,Ja,Jg],[Jk,JW,Ji,Jc,Ja,Jg],[Jk,Vw,Jc,Je,Ja,Jg],[Jk,Jm,Jz,Jc,Je,Ja,Jg],[Jk,Jm,JM,Je,Ja,Jg],[Jk,Jm,Ji,Jc,Je,Jg],[Jk,Jm,J7,Jc,Je,Ja],[Jk,Jm,JI,Jc,Je,Jg],[Jk,Jm,Jf,Jc,Je,Ja],[Jk,Jm,Jc,Je,Qm,Ja,Jg],[Jk,Jm,J3,Je,Ja,Jg],[Jk,JK,Jf,Jd,Ja,Jh],[Jk,JK,Jc,Je,Ja,Jg],[Jk,Vy,Jc,Je,Ja,Jg],[Jk,Jz,JM,Jd,Ja,Jg,Jh],[Jk,Jz,Jb,Jc,Je,Ja,Jg],[Jk,Jz,Jb,Jc,Je,Jg],[Jk,Jz,J7,Jc,Jd,Ja,Jh],[Jk,Jz,Jc,Je,Ja,Jg],[Jk,JM,Jb,Je,Ja,Jg],[Jk,VO,Jc,Je,Ja,Jg],[Jk,Ji,Jf,Jc,Je,Ja],[Jk,Ji,Jc,Je,Qm,Ja,Jg],[Jk,Ji,Jc,Je,Qn,Ja,Jg],[Jk,Ji,Jc,Je,Jp,Jg],[Jk,Ji,Jc,JA,Ja,Jg],[Jk,Jr,Jc,Je,Ja,Jg],[Jk,QB,Jc,Je,Ja,Jg],[Jk,K1,Jc,Je,Ja,Jg],[Jk,Jb,J7,Jc,Je,Ja],[Jk,Jb,Ke,Jc,Je,Ja,Jg],[Jk,Jb,0xc0c8c0c800880088,Jc,Je,Ja,Jg],[Jk,Jb,KP,Jc,Je,Ja,Jg],[Jk,Jb,J9,Jf,Je,Ja],[Jk,Jb,Jf,Jc,Je,Qm,Ja],[Jk,Jb,Jf,Jc,Je,J4,Ja],[Jk,Jb,Jf,Jc,Je,Jl],[Jk,Jb,Jf,Qd,Je,Ja],[Jk,Jb,Jf,Js,Je,Ja],[Jk,Jb,Jf,Je,Ja,Jt],[Jk,Jb,Jc,V1,Je,Ja],[Jk,Jb,Jc,KD,Je,Ja],[Jk,Jb,Jc,KE,Je,Jg],[Jk,Jb,Jc,J2,Je,Ja],[Jk,Jb,Jc,Qe,Je,Ja],[Jk,Jb,Jc,Je,Q0,Ja,Jg],[Jk,Jb,Jc,Je,0xfa50fa50aa00aa00,Ja,Jg],[Jk,Jb,Jc,Je,Q1,Jg],[Jk,Jb,Jc,Je,Q2,Ja],[Jk,Jb,Jc,Je,Ja,K0],[Jk,Jb,Jc,Je,Ja,Xn],[Jk,Jb,Jc,Je,JG,Jg],[Jk,Jb,Jc,0xf0f2f0f200220022,Ja,Jg],[Jk,Jb,Jc,QX,Ja,Jg],[Jk,Jb,Jc,JA,Ja,Jg],[Jk,Jb,J3,Je,Ja,Jg],[Jk,Jq,Jf,Jd,Ja,Jh],[Jk,Jq,Jc,Je,Ja,Jg],[0x00ae00ae00ee00ee,Jb,Jc,Je,Ja,Jg],[JN,Jo,Jm,Jc,Jd,Ja,Jh],[JN,Jo,Jb,Jc,Je,Ja],[JN,Jo,Jb,Jd,Ja,Jt,Jh],[JN,Jn,Jm,Jb,Jc,Jd,Jh],[JN,Jn,Jb,Jc,Je,Ja],[JN,Jm,Jb,Jf,Jc,Je,Ja],[JN,JK,Jb,Jf,Jd,Ja,Jh],[JN,Jb,Jf,Js,Je,Ja],[JN,Jb,Jf,Je,Ja,Jt],[JN,Jb,Jc,JB,Jd,Ja,Jh],[JN,Jb,Jc,JD,Jd,Ja,Jh],[Jj,KV,Jn,Jb,Jf,Jd,Jh],[Jj,JJ,Jn,Jb,Jf,Jd,Jh],[Jj,JJ,Jb,Jf,Jd,Ja,Jh],[Jj,Jx,Ki,Jr,Ja,Jg,Jh],[Jj,Jx,JQ,Ji,Ja,Jg,Jh],[Jj,Jx,Jm,Je,Ja,Jg],[Jj,Jx,Kj,Jr,Jd,Ja,Jg],[Jj,Jx,JX,Ji,Jd,Ja,Jg],[Jj,Jx,Ji,Jb,Je,Ja,Jg],[Jj,Jx,Ji,Je,Ja,Jg],[Jj,Jx,Jr,Jb,Je,Ja,Jg],[Jj,Jx,Jr,Je,Ja,Jg],[Jj,Jx,Jq,Je,Ja,Jg],[Jj,Jo,Jm,Jf,Jd,Ja,Jh],[Jj,Jo,Ji,Jf,Jd,Ja,Jh],[Jj,Jo,Jb,Jf,Ko,Ja,Jh],[Jj,Jo,Jb,Jf,Kp,Jd,Ja],[Jj,Jo,Jb,Jf,Je,Ja],[Jj,Jo,Jb,Jd,Ja,Jl,Jh],[Jj,Jo,Jb,Jd,Jl,Jh],[Jj,JP,Jq,Jd,Ja,Jh],[Jj,Kc,Jb,Je,Ja,Jg],[Jj,KL,Jb,Je,Ja,Jg],[Jj,JO,Ki,Jr,Ja,Jg,Jh],[Jj,JO,Kj,Jr,Jd,Ja,Jg],[Jj,JO,Jr,Jb,Je,Ja,Jg],[Jj,JO,Jr,Je,Ja,Jg],[Jj,JO,Jq,Je,Ja,Jg],[Jj,Jn,Jm,Jb,Jf,Jd,Jh],[Jj,Jn,JF,Jb,Jf,Jd,Jh],[Jj,Jn,Ji,Jb,Jf,Jd,Jh],[Jj,Jn,Jb,KY,Jf,Jd,Jh],[Jj,Jn,Jb,Jf,Je],[Jj,Jn,Jb,Jf,Je,Ja],[Jj,Jn,Jb,Jf,Jd,Jp,Jh],[Jj,Jn,Jb,Jd,Jl,Jh],[Jj,K8,Jb,Jf,Jd,Ja,Jh],[Jj,J6,Jb,Je,Ja,Jg],[Jj,Kh,Jr,Jb,Jc,Ja,Jg],[Jj,Kh,Jr,Jc,Ja,Jg],[Jj,Ki,Jr,Jb,Jf,Ja,Jh],[Jj,Ki,Jr,Jf,Ja,Jh],[Jj,JW,Ji,Jb,Jc,Ja,Jg],[Jj,JQ,Ji,Jb,Jf,Ja,Jh],[Jj,Jm,Jr,Jf,Jd,Ja,Jh],[Jj,Jm,Jr,Jc,Je,Ja,Jg],[Jj,Jm,Jb,Jf,Je,Ja],[Jj,Jm,Jb,Jf,Jd,Jl,Jh],[Jj,Kx,Jb,Jf,Jd,Jl,Jh],[Jj,JR,Jb,Jf,Jd,Ja,Jh],[Jj,JR,Jb,Jc,Je,Ja,Jg],[Jj,Kj,Jr,Jb,Jf,Jd,Ja],[Jj,Kj,Jr,Jf,Jd,Ja],[Jj,JX,Ji,Jb,Jf,Jd,Ja],[Jj,K9,Jb,Je,Ja,Jg],[Jj,KM,Jr,Jd,Ja,Jg,Jh],[Jj,KM,Jb,Jd,Ja,Jg,Jh],[Jj,JL,Ji,Jb,Je,Ja,Jg],[Jj,JF,Jb,Jf,Jd,Ja,Jh],[Jj,KX,Jr,Jd,Ja,Jg,Jh],[Jj,KX,Jb,Je,Ja,Jg],[Jj,Ji,Jr,Jf,Jd,Ja,Jh],[Jj,Ji,Jr,Jc,Je,Ja,Jg],[Jj,Ji,Jb,Jf,Jc,Je,Ja],[Jj,Ji,Jb,Jf,Je,Ja],[Jj,Ji,Jb,Jf,Jd,Jl,Jh],[Jj,Ji,Jb,Jc,JA,Ja,Jg],[Jj,Ji,Jb,J2,Jd,Ja,Jh],[Jj,Ji,Jq,Jf,Jd,Ja,Jh],[Jj,Ji,Jq,Jc,Je,Ja,Jg],[Jj,Ji,Jf,Kg,Jd,Ja,Jh],[Jj,Jr,Jb,Jf,Je,Ja],[Jj,Jr,Jf,Je,Ja],[Jj,JT,Jb,Jf,Jd,Ja,Jh],[Jj,JT,Jb,Jf,Jd,Jl,Jh],[Jj,Jb,Jq,Jf,Je,Ja],[Jj,Jb,Jf,Ka,Jd,Ja,Jh],[Jj,Jb,Jf,JB,Jd,Ja,Jh],[Jj,Jb,Jf,JD,Jd,Ja,Jh],[Jj,Jb,Jf,QH,Jd,Ja,Jh],[Jj,Jb,Jf,Kq,Jd,Ja,Jh],[Jj,Jb,Jf,Kg,Je,Ja],[Jj,Jb,Jf,KG,Jl,Jh],[Jj,Jb,Jf,Je,Ja,Jp],[Jj,Jb,Jf,Je,Ja,Jl],[Jj,Jb,Jf,Je,Jl],[Jj,Jb,Jf,Jd,KJ,Jl],[Jj,Jb,KD,Je,Ja],[Jj,Jb,KE,Je,Ja,Jg],[Jj,Jb,JD,Jd,Ja,Jh],[Jj,Jb,J2,Je,Ja],[Jj,Jq,Jf,Je,Ja],[Q9,Jb,Jf,JB,Jd,Ja,Jh],[Va,Jb,Jf,Jc,Je,Ja],[Ju,JU,Jb,Jc,Je,Ja,Jg],[Ju,Jo,Jb,Jf,Jd,Ja,Jh],[Ju,Jn,Jb,Jf,Jd,Ja,Jh],[Ju,Jn,Jb,Jf,Jd,Jh],[Ju,JQ,Ji,Jc,Ja,Jg,Jh],[Ju,Jm,Jf,Jd,Ja,Jh],[Ju,Jm,Jf,Jd,Jh],[Ju,Jm,Jc,Je,Ja,Jg],[Ju,Jm,Jc,Je,Jg],[Ju,JX,Ji,Jc,Jd,Ja,Jg],[Ju,J8,Jb,Jf,Jd,Ja,Jh],[Ju,JL,Jb,Je,Ja,Jg],[Ju,Ji,Jb,Jf,Jd,Ja,Jh],[Ju,Ji,Jb,Jc,Je,Ja,Jg],[Ju,Ji,Jf,Jd,Ja,Jh],[Ju,Ji,Jc,Je,Ja,Jg],[Ju,Jb,J1,Jf,Jd,Ja,Jh],[Ju,Jb,Jf,KC,Jd,Ja,Jh],[Ju,Jb,Jf,Je,Ja],[Ju,Jb,Jf,Jd,Jl,Jh],[Ju,Jb,Jc,Je,Xc,Ja,Jg],[Ju,Jq,Jf,Jd,Ja,Jh],[Ju,Jq,Jc,Je,Ja,Jg],[QP,Ji,Jb,Jc,Je,Ja,Jg],[QP,Jb,Jf,Jc,Je,Ja],[Vc,Jb,Jf,Jc,Je,Ja],[Qi,Ji,Jb,Jc,Je,Ja,Jg],[Qi,Ji,Jb,Jc,Je,Jg],[Qi,VP,Jb,Jc,Je,Ja,Jg],[0x02aa02aa22aa22aa,Jb,Jc,Je,Ja,Jg],[Vf,Ji,Jc,Js,Je,Ja,Jg],[KK,Jo,Jb,Jc,Je,Ja],[KK,Jn,Jb,Jc,Je,Ja],[KK,Jb,Jf,Js,Je,Ja],[KK,Jb,Jf,Je,Ja,Jt],[JU,Jx,Ji,Jc,Je,Ja,Jg],[JU,Ji,Jb,Jf,Jc,Je,Ja],[JU,Ji,Jc,Js,Je,Ja,Jg],[JU,Ji,Jc,Je,Jp,Jg],[JU,Jb,Jf,Js,Je,Ja],[JU,Jb,Jf,Je,Ja,Jt],[JU,Jb,Jc,Je,Ja,JG,Jg],[JU,Jb,J3,Je,Ja,Jg],[0x0f020f02ff22ff22,Jb,Jc,Je,Ja,JG,Jg],[JY,Jb,Jf,Jc,Ja],[JY,Jb,Jf,Jc,Ja,Jl],[QS,Ji,Jb,Jc,Ja,Jg],[KV,Jn,Jb,Jf,Jc,Je,Ja],[KV,JF,Jf,Jc,Jd,Ja,Jh],[Qk,JC,Jb,Je,Ja,Jg],[Qk,Jb,Jc,JA,Ja,Jg],[JJ,Jn,Jb,Jf,Jc,Je,Ja],[JJ,Jb,Jf,Jc,Je,Ja],[JJ,Jb,Jf,Jd,Ja,Jt,Jh],[JJ,Jb,Jc,JD,Jd,Ja,Jh],[JJ,Jb,Jc,Jd,Ja,Jl,Jh],[JJ,KY,Jf,Jc,Jd,Ja,Jh],[Vi,Jb,Jc,KD,Je,Ja],[Vj,Jb,Jc,J2,Je,Ja],[Jx,JC,Ji,Je,Ja,Jg],[Jx,JC,Jb,Je,Ja,Jg],[Jx,JW,Ji,Jc,Ja,Jg],[Jx,JM,Je,Ja,Jg],[Jx,Ji,Jc,Je,JA,Ja,Jg],[Jx,Ji,Jc,JA,Ja,Jg],[Jx,K1,Jc,Je,Ja,Jg],[Jx,Jb,KP,Je,Ja,Jg],[Jx,Jb,J9,Je,Ja,Jg],[Jx,Jb,Jc,JA,Ja,Jg],[Jx,Jb,Je,Ja,JE,Jg],[Jx,Jq,Je,Ja,Jg],[Jo,JZ,Jb,Jf,Jd,Ja,Jh],[Jo,Jn,Jb,Jf,Jc,Je,Ja],[Jo,Jy,Jb,Jf,Je,Ja],[Jo,Jy,Jb,Jd,Ja,Jl,Jh],[Jo,Jy,Jf,Ko,Ja,Jh],[Jo,Jy,Jf,JB,Jd,Ja,Jh],[Jo,Jy,Jf,Kp,Jd,Ja],[Jo,Jy,Jf,Je,Ja],[Jo,Jy,Jf,Jd,Ja,J5,Jh],[Jo,Jm,Jf,Jc,Je,Ja],[Jo,Jm,Jc,Jd,Ja,Jl,Jh],[Jo,Kx,Jc,Jd,Ja,Jl,Jh],[Jo,JK,Jf,Jd,Ja,Jh],[Jo,Ks,Jf,Jd,Ja,Jh],[Jo,VF,Jf,Jc,Jd,Ja,Jh],[Jo,Ji,Jf,Jc,Je,Ja],[Jo,Ji,Jf,Jd,Ja,Jt,Jh],[Jo,Ji,Jc,Jd,Ja,Jl,Jh],[Jo,Ji,Jc,Jd,Jl,Jh],[Jo,JT,Jc,Jd,Ja,Jl,Jh],[Jo,Jb,Jf,Jc,Kn,Ja],[Jo,Jb,Jf,Jc,JB,Je,Ja],[Jo,Jb,Jf,Jc,Je,Ja,J5],[Jo,Jb,Jf,Jc,Je,Ja,Jl],[Jo,Jb,Jf,Jc,Kr,Ja],[Jo,Jb,Jf,QW,Jd,Ja,Jh],[Jo,Jb,Jf,Js,Je,Ja],[Jo,Jb,Jf,Je,Ja,Jt],[Jo,Jb,Jf,Jd,Ja,JE,Jh],[Jo,Jb,Jc,Ko,Ja,Jl,Jh],[Jo,Jb,Jc,JB,Jd,Jl,Jh],[Jo,Jb,Jc,Kp,Jd,Ja,Jl],[Jo,Jb,Jc,KG,Ja,Jl,Jh],[Jo,Jb,Jc,Je,J4,Ja],[Jo,Jb,Jc,Je,Ja,Jl],[Jo,Jb,Jc,Jd,Ja,KJ,Jl],[Jo,Jb,Jc,Jd,J5,Jl,Jh],[Jo,Jb,Js,Jd,Ja,Jl,Jh],[Jo,Jq,Jf,Jd,Ja,Jh],[JP,Jq,Jf,Jd,Ja,Jh],[JP,Jq,Jd,Ja,Jh],[0x222a222a22aa22aa,Jb,Jc,Je,Ja,Jg],[Kc,Jm,Jc,Je,Ja,Jg],[Kc,Ji,Jc,Je,Ja,Jg],[Kc,Jb,Jf,Jc,Je,Ja],[Kc,Jb,Je,Ja,Jt,Jg],[Kv,Jm,Jf,Jc,Jd,Ja,Jh],[Kv,Jb,Jf,Jc,Je,Ja],[Kv,Jb,Jf,Jd,Ja,Jt,Jh],[Kv,Jb,Jc,Jd,Ja,Jl,Jh],[KL,Jr,Jb,Jd,Ja,Jg,Jh],[KL,Jr,Jd,Ja,Jg,Jh],[JZ,Jb,Jf,Jd,Ja,Jh],[Qs,Jb,Jf,Jd,Ja,Jh],[0x2a222a22aa22aa22,Jb,Jc,Je,Ja,Jg],[Vm,Jb,Jc,Je,Ja,Jg],[JO,JC,Jb,Je,Ja,Jg],[JO,Jb,KP,Je,Ja,Jg],[JO,Jb,Jc,JA,Ja,Jg],[Jn,Qt,Jb,Jf,Jc,Jd,Jh],[Jn,Qu,Jb,Jc,Jd,Ja,Jh],[Jn,KW,Jb,Jf,Jd,Ja,Jh],[Jn,KW,Jb,Jf,Jd,Jh],[Jn,Jy,Jb,Jf,Je,Ja],[Jn,Jy,Jb,Jd,Ja,Jl,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 424) (nx := stop_x_5) (decHints stop_P 2261 [0x3121882df20bb2df,0x82320313c80df29f,0x210c3f1ed1808010,0x081c2028882df037,0x02fd0246f020fcbb,0x301df2010fd80802,0xd02ec10176f2dd20,0x02720fcfd2028b26,0x0818021d01010108,0x50df70f2016e1df3,0xb902df30d150df31,0xf4d1fc70f238b01c,0x32303522df030770,0x0eb73eb03eb03030,0xeb0b030307303103,0xd850df3bc2050253,0x5030305b32dfbc05,0xf0202034f32df5d0,0x2430202332df042d,0x725542df0142dffd,0x2077c84d202732df,0x030305bc20b027c4,0x2380b142df25d034,0x5032730502050450,0x0b30cbf0df032023,0x2d30df2301273053,0x1034054032300b20,0x103823013031d010,0x82df131016a2df03,0x372382302130d03d,0x892df03723802010,0x201f82df20230302,0x150df70f27c02c3f,0x3032303032303020,0x0354024023031302,0x3023030130245023,0x2303023013080801,0xc103030130230130,0xf0df3500bbf0df01,0x15b2df202402425b,0xf08026d4034026d0,0xf3ed38af1036c1bb,0x0f49f0180f6c3181,0xdf14f210f1df80f0,0x21212321012df7e1,0x110f5bcf0ecf114f,0xdf0942df14f26c12,0xf30152f00f49f532,0x212321792df2e72d,0xdfd72df1021d50df,0x2152f280f15b2f72,0x82df81f02c90df21,0x20ff0f3d99f10f50,0xdf1250df1bd7d1df,0x178f8d1df7dcc250,0x01f19d1df2dcc04b,0x1ad1df02070230f0,0x20201f2f530f001f,0xf201bd1df030f62f,0x071210201f12100c,0x72f91f124b1df1cf,0xd1df82f8d10ed1df,0x10e1df92fa2f010f,0xf8a1df192f34f010,0x92f10101fbf01e1d,0x2f82f101b4f22dec,0xc1df2e1dfc7fb7f7,0x1b7f91f8d0c4fccb,0x34f31fcca2f9a1df,0xb31dfc7fa7f8c24f,0xa0df04b1014cc1df,0xbd1df2152c31df0b,0x6fa02df2161010cf,0x16f69fb02df16f13,0xcf201b1f2b2f07cf,0xf02df216f194f208,0x64f1f1df1b11b010,0xcf26fc2ff0f44f3d,0x9d250df1250dfbd5,0xf20fad7d8e1df1ad,0xf112df9e1df11f26,0x6f02dcb602dfcf1d,0x1f244ffca0f9d125,0x2c2fccae1dfa0f11,0xf0a1f2101e3f11f8,0xb2f288cf7cf1f02d,0x0dbb0f01f1010101,0x054f16f01f1db101,0xfdafacdd0df0b0f1,0x1f30f51301daf154,0x01d1f0704b21f102,0x59f74f011b20774f,0xe1f86f0474fb42df,0x4fc0ffd272f0dd01,0x0f291f131fc42df4,0x84f28c31f1790dfc,0x2101257059f89070,0xf7ad0df0b0f1059f,0x921f101daf154fda,0x01011b01e52df510,0x1021b2f94f69f36f,0xf64f1462df762df0,0x1b1fb2fb1f056fc2,0x1040fdaf1daf100b,0x0201013040f2db12,0x120dc40ff62dfc1f,0x0ec21f1e2f02df7f,0x2df9dd2f0282f66f,0xdf1460dfcc1d5f07,0x53172dfd2f08d460,0x04bf2f94be2f62f9,0x20101030c1fba0df,0xf1016af0166f0c1f,0x74f240f102ddecb0,0x240f54f171ed6af1,0xccd7f282df10174f,0x6af02bfe7fa4f24f,0x50df0102c1f10101,0xf2bb5b2df102dd0d,0x4f49f7b2df76f146,0xf4b0103d31f4b4fc,0x2bd87f8b2df96f86,0x10166f0101410f7f,0x8212a4fa7f10296f,0xf50df2020242003f,0xf582df2a1f01a0f2,0x2d2fb7f1025b9b2d,0x212111f210d7fc0f,0x1f184f2e7fc7f1ec,0xf8122bfb31df03f1,0x02152510103f460d,0x0f31f904d1f01251,0x101ab2df41e1f4b9,0xc31df106af102f2f,0x6f49f7b2df102c1f,0x102340201329f30a,0xfc6f03bf8021d4f0,0x13f2d6fd0f1e3ff1,0x20d0f23fbe1dfe3f,0xf0e6f090df501df0,0x8023c0df702f6f41,0xe4f80712f0d6f02f,0x2f4020702f4f002f,0xf05f41ff4f408071,0x3f43f008f202762d,0xf0725f0351f045c3,0x05f70f6f2690df51,0x241f79f015f7d0f2,0xf18f202fbb1015f8,0xfbbe4f2690df6b2d,0x15f51f0ed35f0207,0x18fc80df229f07f2,0x5f51ff1f33f017f2,0xfb6f4bff4f12f021,0xf020e6f13f22f218,0x02bb020c6f43f2d4,0x20217f0102022f82,0x5f823f207016b2df,0x810101335f407403,0x10121245f1023031,0xdf030201209b2020,0x3010dbf14300c872,0x12ce1df10103165f,0xf13fb28f1fb47f13,0xdf21692df031fb47,0xb6f028f101030b92,0x0a2df01f92df2101,0xf5e1df0ec01047f1,0xb62df03075f17a1d,0x00b61f772df61f01,0x1f02592df0101405,0xec010102d4f01016,0x0520175f0ec02010,0xf26bf58f53f10142,0x160f1d90df48f185,0x189f95f27bf1263f,0x9b02d90df148f212,0x202df3020ca0df02,0x62df20f432f031cb,0x2df032ff0f562df9,0xdf0b0710b652dfc1,0xcb302df05101b9a2,0x5f36a1dfdf1dffb1,0xf87f37d5d0df68fa,0xdf5393f303135d0d,0x14012d68fa5f33a1,0x90f045c562df68f0,0x62dfa5fcc012a1df,0x51050101056a1df9,0x121cb1cb121cb303,0x0711b50103d12df7,0xf030303d22df0db3,0x013972df0c130130,0x501023120162f0c3,0x10101217a1df011b,0xc11b50b2df08a2df,0x403b2df401010310,0x0e1dffd1df1ab2df,0xcb03038a1df9a1df,0xf30df1dfef1dffb1,0x3010152df13131ea,0xc1df10212df412df,0x52df1aa1df030300,0x52df1aa1df3ebf02,0x52df8bf3512df2b3,0xe9f3552df1ca1df4,0xf38bf105b1df8bf1,0xf512df1ca1dfda1d,0x0df06b1dfda1dfe9,0x043101020ea1df29,0xa9f91f3172f6ca9f,0x42097b1df9bf8c31,0xf2babf900f4e0df0,0xf552df1452df352d,0xdf3136b1df105b1d,0xdf50f03131323b60,0xbfcb1dfbb1df3ab1,0xcbfd5f4b1df282fc,0x1df313bb1df8dbbf,0x1df32b9b1dfd5f3b,0x4eb1df24fdb1dfcb,0x82dfa82df310a0df,0x032c1df03038bf19,0xdf2e80df192df92f,0x30ca1df3982dfc82,0xff80df2103c1df10,0x1df93f3a82dfe82d,0x0f121016c1df03da,0x50f031023b82df26,0xf30d92df1310eaf1,0xea1df31c82dfe82d,0xdf0491c1df7c1df1,0xdf23d92df0313fb1,0x1f03b9f030313192,0x68f4a2df1c1df01f,0x50dffb1df0292df2,0xf80feafabfcbf01a,0x2df392df80100c0d,0x3d0df0c1dfebf049,0xf2c1dfa2f307a2df,0xf1ba2df7a2df1d0d,0x30ba2df3a0df3c1d,0xf9b1df482c1df34f,0x3a1df01014c1dfa7,0x45f1ab1df01ca2df,0x2c1df7c1dfeafb9f,0x2df3c1df6c1dfa5f,0x1dfb9f17af0a5fda,0xa9fcb1dfbb1df3aa,0x7f1eaf19bf0eb1df,0x63f4c1df1eafc7fb,0x31dfdb1df5c5b53f,0xf306c1df184c1dfb,0xb2df278f091b9fc6,0x8f09fbf1bc1df017,0xdfd5f01017b2df27,0xdfdc1df2d1df1290,0xf1d1df0a1df49ec1,0x3010d1df0fc1df04,0x2014323132051020,0x031433d1df121021,0xd1df13d1df31393f,0xd1df492df85d1df6,0x1df6d1df135d1df4,0xf0cfad1df9d1dfbd,0xdf1cfed1df109d0d,0xe1df3e3f1e1df2e1,0xf10103104e1df123,0xb3e52df101205e1d,0xf1511b01011b0511,0x1df127e1df126e1d,0xe1dfae1df9e1dfae,0xcf303b52df2f1df8,0x3102df002df1cb12,0x0002cf2c52df2cf1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[Jn,Jm,Jb,Jf,Jc,Je,Ja],[Jn,Jm,Jf,Js,Jd,Ja,Jh],[Jn,JK,Jb,Jf,Jd,Ja,Jh],[Jn,Qa,Jb,Jf,Jd,Ja,Jh],[Jn,JF,Jb,Jf,Jc,Je,Ja],[Jn,Ji,Jb,Jf,Jc,Je],[Jn,Ji,Jb,Jf,Jc,Je,Ja],[Jn,Ji,Jb,Jf,Jd,Jt,Jh],[Jn,Ji,Jb,Jc,Jd,Jl,Jh],[Jn,Ji,KY,Jf,Jc,Jd,Jh],[Jn,Ji,Jf,Jc,Jd,Jp,Jh],[Jn,Ji,Jf,Js,Jd,Ja,Jh],[Jn,Ji,Jf,Js,Jd,Jh],[Jn,Jb,Jq,Jf,Jd,Ja,Jh],[Jn,Jb,KY,Jf,Jc,Je,Ja],[Jn,Jb,Jf,Jc,JB,Jd,Jh],[Jn,Jb,Jf,Jc,Kg,Je,Ja],[Jn,Jb,Jf,Jc,Je,Ja,Jp],[Jn,Jb,Jf,Jc,Je,Ja,Jl],[Jn,Jb,Jf,Jc,Jd,J5,Jh],[Jn,Jb,Jf,KC,Jd,Ja,Jh],[Jn,Jb,Jf,Js,Je,Ja],[Jn,Jb,Jf,Je,Ja,Jt],[Jn,Jb,Jf,Jd,Ja,JE,Jh],[Jn,Jb,Jf,Jd,JE,Jh],[Jn,Jb,Jc,JD,Jd,Ja,Jh],[Jn,Jb,Jc,Kq,Jd,Ja,Jh],[Jn,Jb,Jc,Je,J4,Ja],[Jn,Jb,Jc,Je,Ja,Jl],[Jn,Jq,Jf,Jd,Ja,Jh],[Vn,Jb,Jf,Jd,Ja,JE,Jh],[K8,Ji,Jf,Jc,Jd,Ja,Jh],[K8,Jb,Jf,Jc,Je,Ja],[Vo,Jb,Jc,Je,Ja,Jg],[Qt,Jb,Jf,Jc,Jd,Ja,Jh],[J6,KM,Jb,Jd,Ja,Jg,Jh],[J6,Jr,Jb,Jd,Ja,Jg,Jh],[J6,Jr,Jd,Ja,Jg,Jh],[J6,Jb,JI,Je,Ja,Jg],[J6,Jb,Je,Ja,Jg],[J6,Jq,Jd,Ja,Jg,Jh],[Qu,Jb,Jc,Jd,Ja,Jh],[KW,Jb,Jf,Jd,Ja,Jh],[0x3b003b00bb00bb00,Jb,Jc,Je,Ja,Jg],[Vr,Jb,Jc,Je,Ja],[Jy,Ji,Jb,Jf,Je,Ja],[Jy,Ji,Jb,Jc,JA,Ja,Jg],[Jy,Jb,Ke,Jf,Je,Ja],[Jy,Jb,Jf,JB,Jd,Ja,Jh],[Jy,Jb,Jf,KG,Ja,Jl,Jh],[Jy,Jb,Jf,Je,Ja,JE],[Jy,Jb,Jf,Je,Ja,Jl],[Jy,Jb,Jf,Jd,Ja,J5,Jh],[Jy,Jb,Jf,Jd,Ja,KJ,Jl],[Jy,Jb,J2,Je,Ja],[Jy,Jf,Kg,Je,Ja],[Vt,Jz,Jc,Jd,Ja,Jg,Jh],[JC,JW,Ji,Jb,Jc,Ja,Jg],[JC,JW,Jb,Jc,Ja,Jg],[JC,JQ,Jr,Jc,Ja,Jg,Jh],[JC,JQ,Jb,Jf,Ja,Jh],[JC,Jz,Jc,Jd,Ja,Jg,Jh],[JC,JX,Jr,Jc,Jd,Ja,Jg],[JC,JX,Jb,Jf,Jd,Ja],[JC,Qy,Jb,Jd,Ja,Jg,Jh],[JC,VE,Ji,Jd,Ja,Jg,Jh],[JC,Ji,Jr,Jc,Je,Ja,Jg],[JC,Ji,Jb,Jf,Jc,Je,Ja],[JC,Ji,Jb,Jf,Je,Ja],[JC,Ji,Jb,Jc,JA,Ja,Jg],[JC,Ji,Jf,Jd,Ja,Jp,Jh],[JC,Ji,Jc,Je,Ja,Jp,Jg],[JC,Jb,Jf,Je,Ja],[JV,JQ,Ji,Jc,Ja,Jg,Jh],[JV,JQ,Jc,Ja,Jg,Jh],[JV,JX,Ji,Jc,Jd,Ja,Jg],[JV,JX,Jc,Jd,Ja,Jg],[JV,Ji,Jb,Jc,Je,Ja,Jg],[JV,Ji,Jf,Jd,Ja,Jh],[JV,Ji,Jc,Je,Ja,Jg],[JV,Jb,Jf,Jd,Ja,Jh],[JV,Jb,Jc,Je,Ja,Jg],[Vv,JS,Jf,Jc,Ja,Jh],[Kh,Jr,Jb,Jc,Ja,Jg],[Kh,Jr,Jc,Ja,Jg],[Ki,Jr,Jf,Jc,Ja,Jh],[Ki,Jr,Jc,Ja,JG,Jg,Jh],[JW,Kt,Jb,Jc,Ja,Jg],[JW,Ji,Jb,Jf,Jc,Ja],[JW,Ji,Jc,Js,Ja,Jg],[JW,Ji,Jc,Ja,Jp,Jg],[JQ,Jz,Jc,Ja,Jg,Jh],[JQ,Ji,Jf,Js,Ja,Jh],[JQ,Ji,Jc,Ja,JG,Jg,Jh],[0x50fa50fa00aa00aa,Ji,Jb,Jc,Je,Ja,Jg],[Vx,Ji,Jb,Jc,Je,Ja,Jg],[Vx,Jb,Jc,Je,Ja,Jg],[Jm,Jz,Jc,Je,Ja,Jg],[Jm,JF,Jf,Jc,Jd,Ja,Jh],[Jm,QA,Jc,Je,Ja,Jg],[Jm,Ji,Jb,Jc,JA,Jg],[Jm,Jr,Jc,Je,Ja,Jg],[Jm,JS,Jf,Jc,Jd,Ja,Jh],[Jm,Jb,J1,Jf,Jc,Je,Ja],[Jm,Jb,Jf,Jc,Je,Ja,Jl],[Jm,Jb,Jc,JA,Ja,Jg],[Jm,J1,Jf,Js,Jd,Ja,Jh],[Jm,Jf,Jc,Ka,Jd,Ja,Jh],[Jm,Jf,Js,Je,Ja],[Jm,Jc,Je,Ja,JG,Jg],[Kx,Jb,Jf,Jc,Je,Ja,Jl],[JK,Jb,J1,Jf,Jd,Ja,Jh],[JK,Jb,Jf,Je,Ja],[VA,Jr,Jc,Jd,Ja,Jg,Jh],[Jz,JX,Jc,Jd,Ja,Jg],[Jz,Qz,Jc,Jd,Ja,Jg,Jh],[Jz,JM,Jd,Ja,Jg,Jh],[Jz,Ji,Jb,Jc,Je,Ja,Jg],[Jz,Ji,Jb,Jc,Je,Jg],[Jz,Ji,Jf,Jc,Jd,Ja,Jh],[Jz,Ji,Jc,Je,Ja,Jp,Jg],[Jz,Ji,Jc,Je,Ja,Jg],[Jz,Jb,Jc,Je,Ja,Jg],[Jz,Jb,Jc,Je,Jg],[Jz,J7,Jc,Jd,Ja,Jh],[Jz,Jf,Jc,Jd,Ja,Jh],[Jz,Jc,Je,Ja,Jp,Jg],[Jz,Jc,Je,Ja,Jg],[Jz,J3,Jd,Ja,Jg,Jh],[Ky,Jb,Jf,Jc,Jd,Ja,Jh],[Ky,Jb,Jf,Jc,Jd,Jl,Jh],[JR,Ji,Jb,Jf,Jd,Ja,Jh],[JR,Ji,Jb,Jc,Je,Ja,Jg],[JR,Jb,Jf,Jd,Ja,Jh],[JR,Jb,Jc,Je,Ja,Jg],[VB,JS,Jf,Jc,Jd,Ja],[Kj,Jr,Jf,Jc,Jd,Ja],[Kj,Jr,Jc,Jd,Ja,JG,Jg],[JX,Ji,Jf,Js,Jd,Ja],[JX,Ji,Jc,Jd,Ja,JG,Jg],[0x5d005d00dd00dd00,Jb,Jc,Je,Ja,Jg],[VD,Jb,Je,Ja,Jg],[Ks,Jb,Jf,Jd,Ja,Jh],[Qy,Jb,Jd,Ja,Jg,Jh],[Kz,Jb,Jf,Jc,Je,Ja],[Kz,Jb,Jf,Js,Jd,Ja,Jh],[Kz,Jb,Jf,Jd,Ja,Jt,Jh],[Kz,Jb,Jc,Jd,Ja,Jl,Jh],[VG,Jb,Jc,Jd,Ja,Jl,Jh],[Qa,Jb,Jf,Jd,Ja,Jh],[VH,Jb,Jf,Jd,Ja,Jh],[VJ,Jb,Jd,Ja,Jg,Jh],[Kt,Jb,KQ,Je,Ja,Jg],[Kt,Jb,Je,Ja,Jt,Jg],[J8,Jb,Jf,Js,Je,Ja],[J8,Jb,Jf,Je,Ja,Jt],[J8,Jb,Jc,KG,Ja,Jl,Jh],[J8,Jb,Jc,Je,Ja,Jl],[J8,Jb,Jc,Jd,Ja,KJ,Jl],[J8,Jb,Js,Jd,Ja,Jl,Jh],[JL,Jb,Je,Ja,JE,Jg],[JF,Jb,Jf,Jc,Je,Ja],[JF,Jb,Jf,Jd,Ja,Jt,Jh],[JF,Jb,Jc,Jd,Ja,Jl,Jh],[KX,Ji,Jc,Je,Ja,Jg],[Qb,JM,Jb,Je,Ja],[Qb,Jb,Jc,Je,Ja],[Qb,Jq,Jd,Ja,Jh],[JM,Ji,Jb,Je,Ja,Jg],[JM,Jb,J7,Je,Ja],[JM,Jb,Jf,Je,Ja],[JM,Jq,Je,Ja,Jg],[VL,Jb,Jc,Je,Ja],[QA,Ji,Jc,Je,Ja,Jg],[QA,Jb,Jf,Jc,Je,Ja],[VN,Ji,Jc,Je,Ja,Jg],[0xa2a2aaaa2222aaaa,Jb,Jf,Jc,Je,Ja],[0xa800a80088008800,Jb,Jc,Je,Ja,Jg],[QV,Jb,Jf,Jc,Je,Ja],[Ji,Jr,Jc,Je,Ja,Jg],[Ji,Jb,J7,Jc,Je,Ja],[Ji,Jb,KP,Jc,Je,Ja,Jg],[Ji,Jb,0xc4ccc4cc44cc44cc,Jc,Je,Ja,Jg],[Ji,Jb,JI,Jf,Jc,Je,Ja],[Ji,Jb,J9,Jc,Je,Ja,Jg],[Ji,Jb,Jf,Jc,KG,Jl,Jh],[Ji,Jb,Jf,Jc,Je,JA,Ja],[Ji,Jb,Jf,Jc,Je,J4,Ja],[Ji,Jb,Jf,Jc,Je,Ja,Jl],[Ji,Jb,Jf,Jc,Je,Ja,Kb],[Ji,Jb,Jf,Jc,Je,Jl],[Ji,Jb,Jf,Jc,Jd,KJ,Jl],[Ji,Jb,Jf,Jc,JA,Ja],[Ji,Jb,Jf,KQ,Je,Ja],[Ji,Jb,Jf,Js,Je,Ja],[Ji,Jb,Jf,Je,Ja,Jt],[Ji,Jb,Jf,Jd,Ja,JE,Jh],[Ji,Jb,Jc,KD,Je,Ja],[Ji,Jb,Jc,KE,Je,Jg],[Ji,Jb,Jc,J2,Je,Ja],[Ji,Jb,Jc,V5,Je,Ja],[Ji,Jb,Jc,K2,Je,Ja,Jg],[Ji,Jb,Jc,Xa,Je,Ja],[Ji,Jb,Jc,KQ,JA,Ja,Jg],[Ji,Jb,Jc,Qe,Je,Ja],[Ji,Jb,Jc,Js,JA,Ja,Jg],[Ji,Jb,Jc,Je,Q1,Jg],[Ji,Jb,Jc,Je,Q2,Ja],[Ji,Jb,Jc,Je,Ja,JG,Jg],[Ji,Jb,Jc,Je,Ja,JE,Jg],[Ji,Jb,Jc,Je,Ja,K0],[Ji,Jb,Jc,Je,JG,Jg],[Ji,Jb,Jc,0xf2f0f2f022002200,Ja,Jg],[Ji,Jb,Jc,QX,Ja,Jg],[Ji,Jb,Jc,0xf8f0f8f088008800,Ja,Jg],[Ji,Jb,Jc,JA,Ja,Jp,Jg],[Ji,Jb,Jc,JA,Ja,Jt,Jg],[Ji,Jb,Jc,JA,Jp,Jg],[Ji,Jb,J3,Je,Ja,Jg],[Ji,Jq,Jf,Jd,Ja,Jh],[Ji,Jq,Jc,Je,Ja,Jg],[Ji,VT,Jc,Je,Ja,Jg],[Ji,VU,Jc,Je,Ja,Jg],[Ji,QF,Jc,Je,Ja,Jg],[Ji,Jf,Jc,Kg,Je,Ja],[Ji,Jf,Jc,Je,Ja,Jp],[Ji,Jf,Js,Je,Ja],[Ji,Jf,Js,Jd,Jl,Jh],[Ji,Jc,K3,Je,Ja,Jg],[Ji,Jc,Js,Je,JA,Ja,Jg],[Ji,Jc,Js,JA,Ja,Jg],[Ji,Jc,Je,Ja,JG,Jg],[Ji,Jc,Je,Jp,Kb,Jg],[Ji,Jc,JA,Ja,Jp,Jg],[VP,Jb,Jc,Je,Ja,Jg],[Jr,Jb,Jf,Jc,Je,Ja],[Jr,Jb,Jc,Je,Ja,JG,Jg],[Jr,Jb,Jc,Qf,Ja,Jg],[Jr,Jq,Jf,Jd,Ja,Jh],[Jr,Jq,Jc,Je,Ja,Jg],[Jr,Jf,Jc,Je,Ja],[Jr,Jc,Je,Ja,JG,Jg],[Jr,Jc,Je,Ja,Jp,Jg],[Jr,Jc,Qf,Ja,Jg],[JS,Jb,Jf,Jc,Je,Ja],[JS,Jb,Jf,Jd,Ja,Jt,Jh],[JS,Jf,Jc,Je,Ja],[JS,Jf,Js,Jd,Ja,Jh],[JS,Jf,Jd,Ja,Jt,Jh],[JT,Jb,Jf,Jc,KG,Ja,Jh],[JT,Jb,Jf,Jc,Je,Ja],[JT,Jb,Jf,Jc,Je,Ja,Jl],[JT,Jb,Jf,Jc,Jd,Ja,KJ],[JT,Jf,Js,Jd,Ja,Jh],[K1,Jb,Jf,Jc,Je,Ja],[K1,Jc,Js,Je,Ja,Jg],[K1,Jc,Je,Ja,Jp,Jg],[Jb,0xaaaf0000aaff0000,Jc,Je,Ja],[Jb,QD,Jc,Je,Ja],[Jb,Jq,Jf,Je,Ja],[Jb,Jq,Jf,Jd,Ja,Jl,Jh],[Jb,J7,J3,Je,Ja],[Jb,0xab00ab00bb00bb00,Jc,Je,Ja,Jg],[Jb,0xae00ae00ee00ee00,Jc,Je,Ja,Jg],[Jb,0xaeae0000eeee0000,Jc,Je,Ja],[Jb,Ke,Jf,Jc,Je,Ja],[Jb,Ke,Jf,Jd,Ja,JE,Jh],[Jb,Ke,Jc,Je,Ja,JE,Jg],[Jb,QE,Jf,Jc,Je],[Jb,QE,Jf,Jc,Je,Ja],[Jb,VV,Jc,Je,Ja],[Jb,KP,Jf,Je,Ja],[Jb,VX,Jf,Je,Ja],[Jb,J1,Jf,Jc,Je,Ja,Jp],[Jb,J1,Jf,Js,Je,Ja],[Jb,J1,Jf,Je,Ja,Jt],[Jb,J1,Jc,JD,Jd,Ja,Jh],[Jb,J1,Jc,Je,Ja,Jl]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 424) (nx := stop_x_5) (decHints stop_P 1927 [0x2df05d0df10bb2df,0x1df31cb1202df4f2,0x313c0df044f14fee,0xf06c0dfee1dfd6f2,0xfc52df3cf4d1432d,0x62df4af32f302f1d,0x30126f31cbc40df1,0x133f0df4cfc9fd9f,0x1df5388fe8f31313,0x02df560df301034f,0xf1dfbf1dffb1cb13,0x1f1df19d4cfc9f38,0x0f1df1d5f34cff8f,0xf8f1dfd9ff8fc9f2,0xbf1dfd0ff8f2690d,0xf3f8f39f1dff8f20,0x62df078f88f32bf8,0xcf1dfbb5cf762df4,0x31cbd9f40306a1df,0x13031030df1df1ad,0x0f28f1df34031cb3,0xbfd0df150bf31cba,0xfbb9f1df2ef1df1f,0xfff1dfcb2303ff1d,0xf88fbf1df3101029,0x8f6cfcb0c0dfee1d,0x8f1e6f13fcb21212,0xf4cf10102162df06,0x12147f98f3cfcb70,0xf120002df21cb152,0x2df3d40562df102d,0xa1df302dfbd87f20,0x1fb1fb98f1262df3,0x5f298f0d4f1df6cf,0x9f2cf21fd0df4afa,0xf078f48f212111fc,0x3f5cfdc1df12862d,0x02dfa8f2602df122,0x02df01210be0df08,0x2df12141a1f02048,0x7cf04bc02df94b90,0x188cfb02dfa02df1,0x15101c02df0280b2,0xf01b051b20510250,0x0012df181212f02d,0xdf3014112df12151,0x030130d62df37892,0x8fc3f7300cfa2df3,0x2df101d8f0df0dfd,0x18212df03392df49,0x1210d8fd8f1409cf,0x1df15b13a2df215b,0x9cf2cf2cf10303aa,0x1b09cf8412df1210,0x3712df01013b2df0,0x034303dbacf03eb1,0x3ac3acf0f9f305eb,0x2dfa12df0303f9f0,0xf303f9f0373acfb1,0x3acf130d12dfc12d,0x9f0313dd03701017,0xa12df03030c57f3f,0x4157f7b12df0757f,0xf0304b8f10303101,0xf0309b8f122df40a,0x622df03222df5c0a,0xdf3122df43230303,0x22df0322df72b222,0x37322df370afb8f4,0x7047522df32b02b2,0x1722df32b522df40,0x030ed0df010822df,0xf3101db10ed0df03,0x1afed0df010130c8,0xdf0bc8f1011af32b,0x3030f3f0503039a2,0xf0303c22df03f9f0,0xdf4040afb8f00c21,0x0502af450541fc22,0x22df0c22df32b2af,0x9b3d22dff6f03031,0xf027214109b09b20,0x850df0bb32df542d,0xf64f562df0f32df4,0xa010b147f0dff22d,0x0101b07010702050,0xcf0121082df032df,0x0106f782df1093fb,0xff50df232df3d1df,0x050c0f2a9f31217a,0x0101b0b12b2df85f,0x232df02f3e1df105,0xdf070ed332df46f0,0x0ee1df2232df0290,0x1217af0702f4f12f,0x9f02e0df84f29bf3,0x632df4d1df492df8,0xf7cabf0c3f0a50df,0x03cf52f2e0df632d,0x2df932df2af832df,0x0d32df203b32dfa3,0xdf9e32df43030303,0x03342dfccf04ba12,0x2afdcf0bb12df253,0x0df05040520bccf5,0xf0850df0850df085,0x042df08932dff32d,0xdfa32df0712df805,0xf20850df5255f242,0x850df0b042df850d,0xbbf6b90101542df0,0xf23b1df1ecf0f1df,0x2df04b9742df0f1d,0x70d42df5209b03a4,0x24b1df4b904a42df,0xb42df01f1dfc42df,0x270380df0137f057,0xf2b3b42df380df05,0x1afdafe42df1722d,0x9c22df2b3c8f1013,0x2df05f03030222df,0x2df02b20340505d2,0x0652df35152df125,0x5bfcf952df1c40df,0xf0fcf952df133af1,0xffcf13af08f3762d,0xc52df10a52df952d,0x2df16c0df14b52df,0x52df03e52df190d5,0x30501e52df052056,0x103033af21152df0,0xf21eaf133f0167f0,0xe60df01d52df01fc,0xf952df18afb5f101,0x1e60df10367fa52d,0x52dfb5fb5f1e60df,0x4329f3467f43f032,0x22df3dc0df310101,0xf4af3262dfc40dff,0xdf432df1056f162d,0x30202c4afc2f3162,0x010101662df01750,0xd10541505662df01,0x101662df4010161e,0x130101530b13012c,0x4101030209b10103,0x1030313052df2301,0x2df2310102309b72,0x3137103a62df01f4,0x43013037023430db,0xb62df07a1df30150,0xf13010dd20103013,0xf0310c62df429b1d,0xf130103a1df1372d,0xf1df5afab1dfe22d,0xb1dfecf60f12a5f4,0xf0d2f560dfc9f32b,0x742df3131302016b,0x0f023572df2cb1df,0xfc62df560dfc9f35,0xc62df5c2db1df17b,0x2df0c3013a92df03,0xfe62df35272df367,0x03073a92df0310e2,0x2df03522df73dd03,0xf1251f03030203e9,0x2dfe62df068f992d,0x2cbfb42dfa42df5a,0x3f0df4cf560df070,0x31305d62df049dd0,0x3130205031505301,0x0131305f2f023701,0x02301303fa2df053,0xf43401302530c013,0xb72020505303622d,0x103030b2df020309,0xdf3030137d62df20,0x20309b7207032560,0x09b103020309b720,0x053d32df053500c3,0x39bae62df0cd42df,0x457203e32df03035,0x8b2df1247502b2df,0x72df020d5f04978f,0x172df07f62df5cf0,0xb027ff62df402041,0x305250259b050249,0x6f0b60df34313130,0xdfccf272df57f026,0x7802df8f1df24042,0xdf372df3322df730,0x7a01df7c22df0672,0xf1df572df2305af3,0x6b361f2015f788fb,0x572df6b23d5f2323,0x22df0c372df02505,0xf79f0c672df30c44,0x0b75f20d22df972d,0xdf0cdcf342df0b20,0x3020309b730b5272,0xb2df101023071014,0x101b2df9b0102701,0x104b1032dfc72df3,0x01b107010106af12,0xdf171071af176af1,0x2df8120207c8fb72,0x2df3db18832df0c7,0x302031431032dfb7,0x72df1bcf23e72df1,0xf532df20942df4bd,0x3722dfe72df1d72d,0x212303f72df1bcf2,0x42df822df2e72df3,0x1f72df6b2e42df18,0x14387f3182dfa4f2,0x30df23382df23010,0xb1df0312a5f1d7fd,0xf182dfd30dfe7f2e,0x323182df2bf21095,0x82df01010382df32,0x20b2482df1010124,0xdf62dffbf014140b,0x1df582df1060c5f6,0xdf072dfbc1df10cf,0x582df902d5f02282,0x040450457505054b,0x10d8fd8f10101071,0x1014101010101014,0xf10161011d0b62df,0x13106f902df82a2d,0xb14e1df06f232df3,0x0118f06f12106f1c,0xcb1632df06f5d1df,0x6f10bf1112df06f1,0x6d1df1782df49f10,0x2181012df2121312,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[Jb,J9,Jf,Je,Ja],[Jb,J9,Je,Ja,Jt,Jg],[Jb,VZ,Jd,Ja,Jg,Jh],[Jb,V0,Je,Ja,Jt,Jg],[Jb,Jf,Jc,Ka,Je,Ja],[Jb,Jf,Jc,Ko,JB,Ja,Jh],[Jb,Jf,Jc,Ko,Ja,J5,Jh],[Jb,Jf,Jc,JB,Kp,Jd,Ja],[Jb,Jf,Jc,JB,Je,Ja],[Jb,Jf,Jc,JB,Jd,Jl,Jh],[Jb,Jf,Jc,JD,Je,Ja],[Jb,Jf,Jc,Kp,Jd,Ja,J5],[Jb,Jf,Jc,QH,Je,Ja],[Jb,Jf,Jc,Kq,Je,Ja],[Jb,Jf,Jc,Kg,Je,Ja,Jl],[Jb,Jf,Jc,KF,Ja,Jl],[Jb,Jf,Jc,Je,QJ,Ja],[Jb,Jf,Jc,Je,Q0,Ja],[Jb,Jf,Jc,Je,QK,Ja],[Jb,Jf,Jc,Je,Ja,Q4],[Jb,Jf,Jc,Je,Ja,J5],[Jb,Jf,Jc,Je,Ja,QN],[Jb,Jf,Jc,Je,Ja,JE],[Jb,Jf,Jc,Je,Ja,Xk],[Jb,Jf,Jc,Je,QN],[Jb,Jf,Jc,Kr,Ja],[Jb,Jf,Jc,JA,Ja],[Jb,Jf,Ka,Jd,Ja,Jt,Jh],[Jb,Jf,JB,J3,Jd,Ja,Jh],[Jb,Jf,JB,Js,Jd,Ja,Jh],[Jb,Jf,JB,Jd,Ja,Jt,Jh],[Jb,Jf,V9,Jd,Ja,Jh],[Jb,Jf,K2,Jd,Ja,Jh],[Jb,Jf,Kq,Jd,Ja,Jt,Jh],[Jb,Jf,Js,Je,J4,Ja],[Jb,Jf,Js,Je,Ja,Jl],[Jb,Jf,Js,Je,Ja,Kb],[Jb,Jf,Je,J4,Ja,Jt],[Jb,Jf,Je,Ja,JE],[Jb,Jf,Je,Ja,Jt,Kb],[Jb,Jf,Jd,JE,Jl,Jh],[Jb,Jc,JB,JD,Jd,Ja,Jh],[Jb,Jc,JB,Jd,Ja,Jl,Jh],[Jb,Jc,JD,Je,Ja],[Jb,Jc,JD,Jd,Ja,Jl,Jh],[Jb,Jc,0xddd0ddd0dd00dd00,Je,Ja,Jg],[Jb,Jc,J2,Je,Ja,Xo],[Jb,Jc,QG,Je,Ja,Jg],[Jb,Jc,K2,Je,Ja,Jg],[Jb,Jc,KQ,JA,Ja,Jg],[Jb,Jc,0xeee0eee0ee00ee00,Je,Ja,Jg],[Jb,Jc,Js,JA,Ja,Jg],[Jb,Jc,Je,0xfc54fc54cc44cc44,Ja,Jg],[Jb,Jc,Je,Ja,0xff0c0000ffcc0000],[Jb,Jc,Je,Ja,0xff54ff54ff44ff44,Jg],[Jb,Jc,Je,Ja,0xffa2ffa2ff22ff22,Jg],[Jb,Jc,Je,Ja,Xm,Jg],[Jb,Jc,JA,Ja,Jp,Jg],[Jb,Jc,JA,Ja,Jt,Jg],[Jb,J3,Je,Ja,Kb,Jg],[Jb,J2,Jd,Ja,JE,Jh],[QD,Jq,Jc,Je,Ja],[VR,Jf,Jc,Je,Ja],[Jq,Jf,Jc,Je,Ja],[Jq,Jf,Je,Ja],[Jq,Jf,Jd,Ja,Jl,Jh],[Jq,J2,Jd,Ja,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 424) (nx := stop_x_5) (decHints stop_P 557 [0x1c3f1023103bb2df,0x301b81882df01810,0xf26a2df329f332df,0xc0df176ff82df029,0xf982df17a2df010f,0xa2df0a82df10512d,0x12df192df982df1b,0x1f1aa2df01530102,0xfb82df65fca2df08,0xdf01df1df81fda2d,0xb4f292df0a6f1092,0xdf039f0b82df1301,0x9f202df10f7af782,0x35b93f015bf86f03,0x130303a82df10e9f,0x7f302df387f396f0,0x310101f7f992df08,0xfb5f102310128af0,0x2dfc62df9cf24c1d,0x03f260f2fb218018,0x130303b92df12420,0x1010f92df10f92df,0x103031c92df01010,0x12dbf1a2df1fc0df,0x121021212102360f,0x20212123412df212,0x201202021ef1df28,0x8010181010101031,0x1010102181023120,0xf4a2df10303d92df,0xdf5a2df10303e92d,0x2df49ff82df10732,0xf0192df3bf103009,0xdf32123292df8d1d,0x0992df5892df0792,0x6cf1015af0a62df1,0xf67f12c92df34bf0,0x382df23572df23b9,0xf2cb21eaf2eaf020,0x1202010c80df2022,0x010482df102058f2,0xa2df01098f101081,0xd62df0c1df010121,0x3a2df2102d62df02,0xf15b21102df002df,0x1010120101042fa8,0xa2df82120ebf1012,0x2df3c4faa2df49f3,0x2df38fe1f039f0da,0x31f2a1df10f7afaa,0xdf1240b424b7af94,0x2021232c80df3c80,0x40592df4772df010,0x0a92df300b0892df,0xc131401b01010b1a,0xb125f05e92df1340,0x7f0df20401024101,0xf0500b12a2df4080,0x05a2df1510537f0d,0x1ed3b2df14501b1a,0x0ed010ed010662df,0xd1dfec1df0662df1,0xf9b2df135ff62df0,0x2df2d1df1010602d,0xf10212104b2df207,0x0ab2df101b029b2d]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 670 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[0x000a000a00aa00aa,Jk,Jb,Jc,Je,Ja,Jg],[Qo,Jk,Jb,Jc,Je,Ja,Jg],[Qo,Jb,J9,Jd,Ja,Jg,Jh],[Q5,Jb,Jf,Jc,Jd,Ja,Jh],[Q7,Jb,Jc,Jd,Ja,K0,Jh],[Qp,Jb,Jf,Jd,Ja,Jh],[Qp,Jb,Jc,Je,Ja,Jg],[K5,Jk,Jb,Jc,Je,Ja,Jg],[K5,Jb,Jc,Je,Ja,Jg],[K5,Jb,Qd,Jd,Ja,Jg,Jh],[Jk,Jj,Jm,Jc,Jd,Jg,Jh],[Jk,Jj,JL,Jb,Jd,Ja,Jg,Jh],[Jk,Jj,Jb,Jf,Jd,Ja,Jh],[Jk,Jj,Jb,Jc,Je,Ja,Jg],[Jk,Qq,Jb,Jc,Je,Ja,Jg],[Jk,K6,Jb,Jc,Je,Ja,Jg],[Jk,JU,Jb,Jc,Je,Ja,Jg],[Jk,Jx,Jb,Jc,Je,Ja,Jg],[Jk,JO,Jb,Jc,Je,Ja,Jg],[Jk,Jn,Jb,Jf,Jc,Jd,Ja,Jh],[Jk,Jn,Jb,Jf,Jc,Jd,Jh],[Jk,Jy,Ji,Jc,Jd,Ja,Jg,Jh],[Jk,Jy,Jb,Jf,Jd,Ja,Jh],[Jk,Jy,Jb,Jc,Je,Ja,Jg],[Jk,JC,Ji,Jc,Jd,Ja,Jg,Jh],[Jk,JC,Jb,Jc,Jd,Ja,Jg,Jh],[Jk,JV,Jb,Jc,Jd,Ja,Jg,Jh],[Jk,JQ,Ji,Jc,Ja,Jg,Jh],[Jk,Jm,Jz,Jc,Jd,Ja,Jg,Jh],[Jk,Jm,JM,Jd,Ja,Jg,Jh],[Jk,Jm,Ji,Jc,Jd,Jg,Jh],[Jk,Jm,Jb,Jc,Je,Ja,Jg],[Jk,Jm,Jb,Jc,Je,Jg],[Jk,Jm,J7,Jc,Jd,Ja,Jh],[Jk,Jm,JI,Jc,Jd,Jg,Jh],[Jk,Jm,Jf,Jc,Jd,Ja,Jh],[Jk,Jm,Jc,Je,Ja,Jg],[Jk,Jm,J3,Jd,Ja,Jg,Jh],[Jk,JK,Jc,Jd,Ja,Jg,Jh],[Jk,Jz,Jb,Jc,Jd,Ja,Jg,Jh],[Jk,Jz,Jb,Jc,Jd,Jg,Jh],[Jk,Jz,Jc,Jd,Ja,Jg,Jh],[Jk,JX,Ji,Jc,Jd,Ja,Jg],[Jk,JL,Jb,Jc,Je,Ja,Jg],[Jk,JM,Jb,Jd,Ja,Jg,Jh],[Jk,Ji,Jb,Jc,Je,Ja,Jg],[Jk,Ji,Jf,Jc,Jd,Ja,Jh],[Jk,Ji,Jc,Je,Ja,Jg],[Jk,Ji,Jc,Jd,Jp,Jg,Jh],[Jk,Jr,Jc,Jd,Ja,Jg,Jh],[Jk,QB,Jc,Jd,Ja,Jg,Jh],[Jk,Jb,J7,Jc,Jd,Ja,Jh],[Jk,Jb,Ke,Jc,Jd,Ja,Jg,Jh],[Jk,Jb,JI,Jc,Je,Ja,Jg],[Jk,Jb,J9,Jf,Jd,Ja,Jh],[Jk,Jb,J9,Jc,Je,Ja,Jg],[Jk,Jb,Jf,Jc,Je,Ja],[Jk,Jb,Jf,Jc,Jd,Jl,Jh],[Jk,Jb,Jf,Qd,Jd,Ja,Jh],[Jk,Jb,Jf,Js,Jd,Ja,Jh],[Jk,Jb,Jf,Jd,Ja,Jt,Jh],[Jk,Jb,Jc,V1,Jd,Ja,Jh],[Jk,Jb,Jc,Qd,Je,Ja,Jg],[Jk,Jb,Jc,KD,Jd,Ja,Jh],[Jk,Jb,Jc,KE,Jd,Jg,Jh],[Jk,Jb,Jc,J2,Jd,Ja,Jh],[Jk,Jb,Jc,Qe,Jd,Ja,Jh],[Jk,Jb,Jc,Js,Je,Ja,Jg],[Jk,Jb,Jc,Je,Qm,Ja,Jg],[Jk,Jb,Jc,Je,Qn,Ja,Jg],[Jk,Jb,Jc,Je,Q3,Ja,Jg],[Jk,Jb,Jc,Je,Ja,Jp,Jg],[Jk,Jb,Jc,Je,Ja,Jt,Jg],[Jk,Jb,Jc,Je,Ja,Kb,Jg],[Jk,Jb,Jc,Je,Jp,Jg],[Jk,Jb,Jc,Jd,Ja,K0,Jh],[Jk,Jb,Jc,Jd,Ja,Xn,Jh],[Jk,Jb,Jc,Jd,JG,Jg,Jh],[Jk,Jb,J3,Jd,Ja,Jg,Jh],[Jk,Jq,Jc,Jd,Ja,Jg,Jh],[JN,Jo,Jb,Jc,Jd,Ja,Jh],[JN,Jn,Jb,Jc,Jd,Ja,Jh],[JN,Jm,Jb,Jf,Jc,Jd,Ja,Jh],[JN,Jb,Jf,Jc,Je,Ja],[JN,Jb,Jf,Js,Jd,Ja,Jh],[JN,Jb,Jf,Jd,Ja,Jt,Jh],[Jj,Jx,Jm,Jd,Ja,Jg,Jh],[Jj,Jx,Ji,Jb,Jd,Ja,Jg,Jh],[Jj,Jx,Ji,Jd,Ja,Jg,Jh],[Jj,Jx,Jr,Jb,Jd,Ja,Jg,Jh],[Jj,Jx,Jr,Jd,Ja,Jg,Jh],[Jj,Jx,Jb,Je,Ja,Jg],[Jj,Jx,Jq,Jd,Ja,Jg,Jh],[Jj,Jo,Jb,Jf,Jd,Ja,Jh],[Jj,Kc,Jb,Jd,Ja,Jg,Jh],[Jj,KL,Jb,Jd,Ja,Jg,Jh],[Jj,JO,Jr,Jb,Jd,Ja,Jg,Jh],[Jj,JO,Jr,Jd,Ja,Jg,Jh],[Jj,JO,Jb,Je,Ja,Jg],[Jj,JO,Jq,Jd,Ja,Jg,Jh],[Jj,Jn,Jb,Jf,Jd,Ja,Jh],[Jj,Jn,Jb,Jf,Jd,Jh],[Jj,J6,Jb,Jd,Ja,Jg,Jh],[Jj,Ki,Jr,Jb,Jc,Ja,Jg,Jh],[Jj,Ki,Jr,Jc,Ja,Jg,Jh],[Jj,JQ,Ji,Jb,Jc,Ja,Jg,Jh],[Jj,Jm,Jr,Jc,Jd,Ja,Jg,Jh],[Jj,Jm,Jb,Jf,Jd,Ja,Jh],[Jj,Jm,Jb,Jc,Je,Ja,Jg],[Jj,JR,Jb,Jc,Jd,Ja,Jg,Jh],[Jj,Kj,Jr,Jb,Jc,Jd,Ja,Jg],[Jj,Kj,Jr,Jc,Jd,Ja,Jg],[Jj,JX,Ji,Jb,Jc,Jd,Ja,Jg],[Jj,K9,Jb,Jd,Ja,Jg,Jh],[Jj,JL,Ji,Jb,Jd,Ja,Jg,Jh],[Jj,JL,Jb,Je,Ja,Jg],[Jj,KX,Jb,Jd,Ja,Jg,Jh],[Jj,Ji,Jr,Jc,Jd,Ja,Jg,Jh],[Jj,Ji,Jb,Jf,Jc,Jd,Ja,Jh],[Jj,Ji,Jb,Jf,Jd,Ja,Jh],[Jj,Ji,Jb,Jc,Je,Ja,Jg],[Jj,Ji,Jq,Jc,Jd,Ja,Jg,Jh],[Jj,Jr,Jb,Jf,Jd,Ja,Jh],[Jj,Jr,Jb,Jc,Je,Ja,Jg],[Jj,Jr,Jf,Jd,Ja,Jh],[Jj,Jr,Jc,Je,Ja,Jg],[Jj,Jb,Jq,Jf,Jd,Ja,Jh],[Jj,Jb,Jq,Jc,Je,Ja,Jg],[Jj,Jb,JI,Je,Ja,Jg],[Jj,Jb,Jf,Jc,Je,Ja],[Jj,Jb,Jf,Kg,Jd,Ja,Jh],[Jj,Jb,Jf,Je,Ja],[Jj,Jb,Jf,Jd,Ja,Jp,Jh],[Jj,Jb,Jf,Jd,Ja,Jl,Jh],[Jj,Jb,Jf,Jd,Jl,Jh],[Jj,Jb,Jc,Je,Ja,Jp,Jg],[Jj,Jb,KD,Jd,Ja,Jh],[Jj,Jb,KE,Jd,Ja,Jg,Jh],[Jj,Jb,J2,Jd,Ja,Jh],[Jj,Jq,Jf,Jd,Ja,Jh],[Jj,Jq,Jc,Je,Ja,Jg],[Va,Jb,Jf,Jc,Jd,Ja,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 670) (nx := stop_x_6) (decHints stop_P 1848 [0x230ab254f301b3df,0xabe7fb0f01230ab1,0x4f0307a4f88bd7f2,0xf04f321073df2080,0x2120313d80df490d,0x08018010fc323230,0xd4d10d3f1e0f18fd,0xc2a1f304d14c3f0e,0x9c123010170f2301,0x8073df2721023101,0xbc07c808020270f0,0xf2dd20401df25d01,0x028b286f0821eb1d,0x83c206211d8eb7c2,0x1f3296f08db10186,0x1d8bc2025d841c2a,0x34203041c031cab0,0x01c100f06c1c01c0,0x01c6c043021c0141,0xc3039e0df0ab1015,0xab5059e0df074f21,0xcab1c9e0df80f01c,0xcf03072018a3f301,0xbb1fd7f2ab2bf039,0xdf0972df23040f38,0x0805c2f308b20150,0x238b01bb6af150df,0x01252df381feb10f,0xb150df36a0df10f2,0xa2df020f30752f32,0x01ff0f0302b23038,0x0421f20420f9a2df,0x0f32d07d7f0f420f,0x01f30307cc303109,0x3c7f20537d30f0b0,0xfc7f72f016f950df,0xc04930391f05cc2d,0x0df052d2dfb31df8,0xa70df2c26fb4f0a7,0x0a70df048c5036f4,0x6f038c3d2dfc31df,0x6b20282f054d2df1,0x2023c2df5d2df08d,0x4f72f24f6b7c2430,0x92f207d2df9b2df4,0xdf2c8c591fa2f080,0x70dfbc8d2082fa70,0x2df02a70df0b24fa,0xf34f42072a2f028d,0x03403b31df0305a7,0x0b044f82382c31df,0x130313012532d30f,0x0455d03030203030,0x309b013df0326f05,0xf230ab376f1c3cc2,0x38c50bd200b3d320,0xb23530327302b0df,0x20ba0f273722cad6,0xf11f0b90f23f5fbd,0x0df6c20b373f8c30,0x043032b0df0bad2b,0x021a1f32303273bd,0x21f536f402b03b0f,0x08d2050231510120,0x8234b2b03024301c,0x2130013dfc0f6b2b,0x202302311b10104f,0x32c0f300f24321c0,0x31fc273df313dcad,0x63df1c0f20669f21,0x0f94f03013146f0e,0x3084f38b24f0ad3f,0xdb2f2052f81f59f2,0xb23823021380f201,0x6b238020103759f6,0x30302e83df03769f,0x201983df2094f6b2,0xa0df10f234f08d3f,0xb2b806b2b02b2f06,0x29f012670f2756f6,0x56f29f2069f32020,0x0c2f6b2b806b2b02,0xb2342b130b1f6b23,0xf272d2f4024040f6,0x2f4294f40204e93d,0x1cab1019ba0f08bd,0x92fa0f01c3ae0df0,0xae0df46f064f1cab,0xf1c03dae0dfab032,0x242e2f41c03d4af2,0x142a3df20d030120,0xf36dc1f20262f9d0,0xf0bd242f5f28b066,0x2013f63df0808073,0xf82a7fb0f0208c3f,0x28bd1f814f0ab0b2,0x00bab1c8ab0ab12a,0x81cabb7f2054f232,0x30130208f5f8bbd0,0x2a4f3230130d1f82,0x4b4f0246b5d7f020,0xf10396f86f403402,0xf03f31d6f3e0f38a,0x182df352dfc4f1e1,0xfa6f131f6b121232,0x21d0f5eb2df09d2d,0x3df01b6f31f203f1,0x0dfe43dfc43df1ca,0x6f23f1fc4f15b116,0x2f43df30c6fa6f1b,0xb1d50df2123d83df,0x53dfd43df10f1f16,0x2121d4f2e1f15b20,0x02070c6f6b2c90df,0x12f04b15b1df502f,0x05f72f4f70f6f202,0xdf208f04b10942df,0xfe4f141f21210a42,0x8fe9f43f0125f633,0xc1df1fbf610133f0,0x0df02f0205f12f0c,0x3f02121021b120d5,0x2df0b42df712df14,0x223fec79f19101d3,0x5f101ec18f1fb1df,0x15007f17f3bf51f1,0xa42df942df22f6b2,0xf0c72df25f16b161,0x7f04b1da1df2aa1d,0xf19a1df20d72df22,0x72df48f655f45f35,0x610155f27f37f01f,0x0250ebf161bea1df,0x2df2c90df0bc90df,0x2df37f1b11b01008,0x72df562df282df45,0x5f12ca1df023fbb5,0x1f153f228feb75f6,0xfe6f5bf13f552df6,0x2082df0238f53f47,0xa1df21d72dfc72df,0x104b85f101048f1a,0x9fdb10102b6bf41f,0x307bf35f1db41f18,0x0758ff6f04b595f1,0x3a1df99f32f011b2,0xf0c1df0432fdd2df,0xf7c251f0dd01bc1d,0xdfa5f0a1df028f68,0x0df05db2df99fed2,0x10f50df3c01060f5,0xdff50df05bc202f0,0xa1df6b90125700a1,0x4f10985f1010a5f3,0xf189fdb1010378fe,0x1306a1df45f1dbe4,0x517a1dff4f09595f,0x8a1df011b01fe2df,0x1e5f18bf04b92101,0xd08bf8a1df161014,0x501da1dfaa1df015,0x9f2db1db21ea1df0,0xbf0204b101309bfa,0xdca9f333df6b1dfa,0x0b0df23f2c1df120,0xec7a1dfdd4bec58f,0x5f3b1df92015fcbf,0x1df30bbfdd0b0df6,0x03df39bf433df07b,0x50152e70df09b0bb,0x071f95f14b1df016,0x005f12f28bfe70df,0xbbfe70dfabf50502,0xdf6b1df204b21030,0xbf101643df0107b1,0xf1ec78f14b2ddec6,0xf0109b1df132f2a9,0xf85f1608f101743d,0x9bf33f08f1023c71,0x3df9b1df27f199f2,0xf2a9f7bf171e0f64,0x3dfab1df6a1df132,0x9bf89f33f171ed74,0xdf0ab1df55f199f2,0x1026b1df10101643,0xdf11bf2dd0d50df0,0x1019c01743df0db1,0xc0601027b1df43f0,0xb1df101b1f50df23,0xf016152522f1616d,0x0843df343df1da3d,0x0141016102abf161,0xf021c1df101cbf01,0xfdc1dfdb1df13c1d,0x9b1df4dea3dfb53d,0x3c1df16109fab1df,0x1ddbfbbfec1ec07f,0x7c1df6c1df10a1df,0x24201ec1ec38f61f,0x63f2175f21bf2020,0x5bfa3dfc53dfdbf8,0xf68f23b1df3bf102,0xf1ec2153f210bb1d,0xcb1df17f1ec26c1d,0xf4c1df53f12a1df2,0x8a43df020b9f7c1d,0x12f50df208620120,0x152516180dbf8060,0x41fbf0b125102ebf,0x1925b1df1610b3df,0x4bf14b643dfcc1df,0x3dfdc1df1926b1df,0x27b1df43f1019c74,0xdf30dc1df37f1b10,0xc1df083402013490,15]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Ju,Jm,Jc,Jd,Ja,Jg,Jh],[Ju,Jm,Jc,Jd,Jg,Jh],[Ju,JL,Jb,Jd,Ja,Jg,Jh],[Ju,Ji,Jb,Jc,Jd,Ja,Jg,Jh],[Ju,Ji,Jc,Jd,Ja,Jg,Jh],[Ju,Jb,Jf,Jd,Ja,Jh],[Ju,Jb,Jc,Je,Ja,Jg],[Ju,Jq,Jc,Jd,Ja,Jg,Jh],[QP,Jb,Jc,Je,Ja,Jg],[Qi,Jb,Jc,Je,Ja,Jg],[Vf,Ji,Jb,Jc,Je,Ja,Jg],[Qq,Ji,Jb,Jc,Je,Ja,Jg],[Qq,Jb,Jf,Jc,Je,Ja],[KK,Jb,Jf,Jc,Je,Ja],[K6,Ji,Jb,Jc,Je,Ja,Jg],[K6,Jb,Jf,Jc,Je,Ja],[JU,Jx,Jb,Jc,Je,Ja,Jg],[JU,JO,Jb,Jc,Je,Ja,Jg],[JU,Jm,Jb,Jc,Je,Ja,Jg],[JU,Ji,Jb,Jc,Je,Ja,Jg],[JU,Jb,Jf,Jc,Je,Ja],[JU,Jb,Jc,Js,Je,Ja,Jg],[JU,Jb,Jc,Je,Ja,Jp,Jg],[JU,Jb,Jc,Je,Ja,Jt,Jg],[QS,Jb,Jc,Ja,Jg],[KV,Jn,Jb,Jf,Jc,Jd,Ja,Jh],[Qk,JC,Jb,Jd,Ja,Jg,Jh],[Qk,Ji,Jb,Jc,Je,Ja,Jg],[JJ,Jn,Jb,Jf,Jc,Jd,Ja,Jh],[JJ,Jb,Jf,Jc,Jd,Ja,Jh],[Vi,Jb,Jc,KD,Jd,Ja,Jh],[Vj,Jb,Jc,J2,Jd,Ja,Jh],[Jx,Jy,Jb,Je,Ja,Jg],[Jx,JC,Ji,Jd,Ja,Jg,Jh],[Jx,JC,Jb,Jd,Ja,Jg,Jh],[Jx,JQ,Ji,Jc,Ja,Jg,Jh],[Jx,Jm,Jc,Je,Ja,Jg],[Jx,JX,Ji,Jc,Jd,Ja,Jg],[Jx,JM,Jd,Ja,Jg,Jh],[Jx,Ji,Jb,Jc,Je,Ja,Jg],[Jx,Ji,Jc,Je,Ja,Jg],[Jx,Jb,J9,Jd,Ja,Jg,Jh],[Jx,Jb,Jc,Je,Ja,Kb,Jg],[Jx,Jb,Jd,Ja,JE,Jg,Jh],[Jx,Jq,Jd,Ja,Jg,Jh],[Jo,Jn,Jb,Jf,Jc,Jd,Ja,Jh],[Jo,Jy,Jb,Jf,Jd,Ja,Jh],[Jo,Jy,Jf,Jd,Ja,Jh],[Jo,Jm,Jf,Jc,Jd,Ja,Jh],[Jo,Ji,Jf,Jc,Jd,Ja,Jh],[Jo,Jb,Jf,Jc,Ko,Ja,Jh],[Jo,Jb,Jf,Jc,JB,Jd,Ja,Jh],[Jo,Jb,Jf,Jc,Kp,Jd,Ja],[Jo,Jb,Jf,Jc,Je,Ja],[Jo,Jb,Jf,Jc,Jd,Ja,J5,Jh],[Jo,Jb,Jf,Jc,Jd,Ja,Jl,Jh],[Jo,Jb,Jf,Js,Jd,Ja,Jh],[Jo,Jb,Jf,Jd,Ja,Jt,Jh],[Jo,Jb,Jc,Jd,Ja,Jl,Jh],[Kc,Jm,Jc,Jd,Ja,Jg,Jh],[Kc,Ji,Jc,Jd,Ja,Jg,Jh],[Kc,Jb,JI,Jc,Je,Ja,Jg],[Kc,Jb,Jf,Jc,Jd,Ja,Jh],[Kc,Jb,Jc,Je,Ja,Jg],[Kc,Jb,Jd,Ja,Jt,Jg,Jh],[Kv,Jb,Jf,Jc,Jd,Ja,Jh],[JO,JC,Jb,Jd,Ja,Jg,Jh],[JO,Ji,Jb,Jc,Je,Ja,Jg],[JO,Jb,Jc,Je,Ja,Kb,Jg],[Jn,Jy,Jb,Jf,Jd,Ja,Jh],[Jn,Jm,Jb,Jf,Jc,Jd,Ja,Jh],[Jn,JF,Jb,Jf,Jc,Jd,Ja,Jh],[Jn,Ji,Jb,Jf,Jc,Jd,Ja,Jh],[Jn,Ji,Jb,Jf,Jc,Jd,Jh],[Jn,Jb,KY,Jf,Jc,Jd,Ja,Jh],[Jn,Jb,Jf,Jc,Kg,Jd,Ja,Jh],[Jn,Jb,Jf,Jc,Je,Ja],[Jn,Jb,Jf,Jc,Jd,Ja,Jp,Jh],[Jn,Jb,Jf,Jc,Jd,Ja,Jl,Jh],[Jn,Jb,Jf,Js,Jd,Ja,Jh],[Jn,Jb,Jf,Jd,Ja,Jt,Jh],[Jn,Jb,Jc,Jd,Ja,Jl,Jh],[K8,Jb,Jf,Jc,Jd,Ja,Jh],[Vo,Jb,Jc,Jd,Ja,Jg,Jh],[J6,Jb,JI,Jd,Ja,Jg,Jh],[J6,Jb,Jd,Ja,Jg,Jh],[Vq,Jb,Jc,Je,Ja,Jg],[Vr,Jb,Jc,Jd,Ja,Jh],[Vs,Jb,Jf,Jc,Je,Ja],[Jy,JL,Jb,Je,Ja,Jg],[Jy,Ji,Jb,Jf,Jd,Ja,Jh],[Jy,Ji,Jb,Jc,Je,Ja,Jg],[Jy,Jb,Ke,Jf,Jd,Ja,Jh],[Jy,Jb,Ke,Jc,Je,Ja,Jg],[Jy,Jb,Jf,Jc,Je,Ja],[Jy,Jb,Jf,Je,Ja],[Jy,Jb,Jf,Jd,Ja,JE,Jh],[Jy,Jb,Jf,Jd,Ja,Jl,Jh],[Jy,Jb,Jc,Je,Ja,JE,Jg],[Jy,Jb,J2,Jd,Ja,Jh],[Jy,Jf,Kg,Jd,Ja,Jh],[JC,JQ,Ji,Jb,Jc,Ja,Jg,Jh],[JC,JQ,Jb,Jc,Ja,Jg,Jh],[JC,JX,Ji,Jb,Jc,Jd,Ja,Jg],[JC,JX,Jb,Jc,Jd,Ja,Jg],[JC,Ji,Jr,Jc,Jd,Ja,Jg,Jh],[JC,Ji,Jb,Jf,Jc,Jd,Ja,Jh],[JC,Ji,Jb,Jf,Jd,Ja,Jh],[JC,Ji,Jb,Jc,Je,Ja,Jg],[JC,Ji,Jc,Jd,Ja,Jp,Jg,Jh],[JC,Jb,Jf,Jd,Ja,Jh],[JC,Jb,Jc,Je,Ja,Jg],[JV,Ji,Jb,Jc,Jd,Ja,Jg,Jh],[JV,Ji,Jc,Jd,Ja,Jg,Jh],[JV,Jb,Jc,Jd,Ja,Jg,Jh],[Ki,Jr,Jb,Jc,Ja,Jg,Jh],[Ki,Jr,Jc,Ja,Jg,Jh],[JW,Ji,Jb,Jc,Ja,Jg],[JQ,Kt,Jb,Jc,Ja,Jg,Jh],[JQ,Ji,Jb,Jf,Jc,Ja,Jh],[JQ,Ji,Jc,Js,Ja,Jg,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 670) (nx := stop_x_6) (decHints stop_P 1790 [0xd1df40207021b3df,0x6d1df408077d1df5,0x0493bd1df408d1df,0x704d1df21cf0cf47,0x1df82ed1df89d1df,0xf0cf0e0f5e1df0fd,0x2490df1e1df2ed1d,0xd1df860e1dfd80df,0x2ed1df0cf1d1df0a,0xe1df66d1df5d1df9,0xd1df2d1df3e1df20,0xf08b22e1df7b67b3,0xafd1df1cf0ed6e1d,0x301df01214e1df06,0x2fd1df1cf0bd1df6,0x01df68d1df7d1df4,0x080d1df4202e1df3,0xab6e1df5e1df4074,0x9c0df3b101a7e1df,0xc0df0101427e1df0,0x0d29c0df3b8e1df9,0x171f6243dfce1df0,0xd2be1dfae1df011b,0x03df3083b601b106,0xb1030f3f3e03df05,0x09ba535ee1df30a9,0xf16103049b030305,0xdf1010101010863d,0xdf183df1cc0df803,0x303cd1f1df3cfe73,0xb1cd2f1df0f1df10,0x5703df533df09b09,0x014109b6c04309b0,0xf010101010109b6c,0x1410212df101e42d,0x4cf011b59f1df0a0,0x105052df101a0121,0x05010a5051011ba5,0x515188f050bbb2df,0x050a45050101b0ba,0xdf05503df35633df,0xf5a9b101ab59bd03,0xdf09b5cf0b04cfc9,0x16603df1015054f1,0x04f1dfd9f10763df,0x01614cd8f1df180f,0xad9f4c9f042d93df,0xb02041b10d1df051,0x04ab4205cf54ab0a,0xf1df1510171f0102,0x4fef1df03b1b1a08,0x2df3d90df6d90df1,0xe6f4002df031bb17,0x7e2df892df0ff1df,0x2df01102df3ac10b,0xce13df0bac23dfcf,0x3102df730023df5d,0xb272df0503202df0,0x02dffb1762dffb1b,0x13f6d0df98fa8f38,0x6d0df4c0df3302df,0x5302b12b93f30313,0x06cf323f98f2ba8f,0x30902df353015091,0x2df121bb1bb121bb,0xdfe82df45e2df0a0,0xdf32b03992df7512,0xc02df9711b501b02,0x07cf32b5b2df0db3,0xf078cf5c2dff6f03,0x3e2df7db3290df02,0x18cff4f030937cf0,0xf0ad23df01309c30,0xfe13df5b23df823d,0x2df130f13df3a01d,0x07a01df412df03c0,0xf79cb03df12f7302,0xff02df3b02dff33d,0xf2005f737cf0012d,0x219cf0121a01df4c,0x201b93df1b03b02a,0xf40101020112df10,0x3df40512df5caa3d,0xfb1bb0303e9f5c0b,0xf30fb1762dfb62df,0x96e2df13acf131fa,0x101882dfc82df2b0,0x1a12df03030332df,0xbb12df19422dff9f,0xfd12df1c12dfb8f2,0x209390df0522df57,0x03f122df4310104b,0x3c60df3130af51f0,0x822df2bd5f303132,0x22df315f722df1af,0xf473df2b14d0df46,0x03b12df0104b373d,0xdf2af79f03432df4,0xdf2a0df28b0dfb83,0x12df573df93f3373,0x2df10532df10301c,0x3df30910a0df5cc2,0xc03d12df0573df97,0x012af18f03632df5,0xf22df10c5f6bcf01,0xf6cf3cd2af0783df,0xc22dffc283dfd22d,0x1f9fbcf0101673df,0xf030622df301357f,0xdf3cf832df1c5f0a,0xf0acfc4f932dfe22,0x0df2101007f1232d,0xdf6b93f3473df2ab,0x101b32df03b8f973,0x773df260f12d22df,0xaf1d5f03160f1023,0xdf230913e22df90f,0x03ccf03031304b83,0xf298f091bcf1d1df,0xbb50df032df0c83d,0xaf322df722df0104,0xf232df01c0dfe1ff,0x70dffafccf10d50d,0xdfb32dfa8f432df2,0x93df0a8f893df532,0x2dfccf1632df8afa,0x122df1af822df3a1,0xbf1faf1222df0c8f,0x70df732dffaf17f3,0xfa32df1932df8af2,0x5132142df051028a,0x5121210242df0b6b,0x2014326e0df022f1,0x8b301010342df101,0x42df301216e0df62,0x2fdcf203142df022,0x1b120342df6e0df2,0x3f03143dcf6b2102,0xf842df1542df3139,0xb3fe2df10ecf742d,0x30b3f565f42df011,0xdc0bcf2df733df01,0x05f42df150d13df5,0x3f205050205152df,0xdfb52df10b2011b8,0x2df1bb13af303de2,0x52df13af3072dff6,0xf4ab2df06d0df106,0x1f952df31bb1172d,0xdf002df30fcf28f3,0x1bb7d0dfaf2dfbf2,0x0df3010c52df47f3,0xfb1fb1bb1272df66,0xfb5f67f3262df4af,0xf162df301e52df65,0xf313134f0dfb5f67,0x52df32b53462dff8,0xb162df4030802dfd,0x31030662df5bf31b,0x2df862df31bb3130,0xff1df0662df6cf30,0xfa62df9f2dfc52df,0x42f6e62dfcb15b5a,0xcbacf862df1fb1fb,0xfb1fb652df1d62df,0xf962dfd52dfe52df,0x72df142ffcf52f81,0x6f5afa62df0f1df3,0xb38f61f1e62dfcba,0x2262df3401fb1fbc,0x50bf3962df1bb75f,0xfba62df1fb0e0df1,0x90dfc62dfbb23031,0xaf31190df1601df4,0x1c0df952df462df4,0x1df2d1dfbb2121bb,0x62df190df601df3d,0x1e0df2af2df098fd,0xdfbb10fb5f370df1,0xe0dfbb42f2121a52,0x8fbb1e62df370df1,0x3af210e0dfbf2dfa,0xe0df05af6b53f67f,0x3f024772df01210c,0x72df06b141872df6,0x2df92e72df10b219,0xb695102507b152b7,0x0b3f0e5f48f72df7,0x482df014663df15b,0x83df383df0d60df1,0x10101463df563df6,0x37e83df348f2df0a,0xdf030304130c13df,0xf07e93df123df582,0x041d8f020f45923d,0x3dfd3f7582df420f,0x101263df0ff0df26,0xf1363dfc3f7782df,0x3df16782df10363d,0xaf6010106163df48,0xdf4d493dfa82df1a,0xf57ff9ff82df0782,0x2dfb82df1f0f582d,0x3df263df12101065,0xf215b12a82df1026,0x303a12df15b1693d,0xf10982df3af3af10,0xf2df010d82dfb82d,0x3fb3f363df363df8,0xdf1aa3dfa82df40c,0x2df13f82df010e82,0xb392df0304b37d19,0x057d292df034303d,0x2d192df130492df3,0x4303db692df03093,0x2df3052d292df02b,0x3692df392df13079,0x92df704b917a92df,0xb492df4b313dd03b,0x32be92df792df312,0xf3a92df0730c92df,0x9f0df53c09b0b03d,0xf102df03013cc90f,0x292df0192df1d92d,0xf0b02df73739f0df,0x0dfb92df590ff92d,0xf7592df07c92df9f,0x0310141f92dfe92d,0xf1019c140a2df193,0xf1cc09afc02df1b3,0x30304930a2dff42d,0xa2df1a2dfac5a2df,0xdf34a2df3a2df742,0xac4737a2df7ac6a2,0xdf09a2df98a2df30,0x0df0303042b01ba2,0x3101ca2dfdbac0dd,0xdbcd0dfdd0df07af,0xf0da2dfdd0df0101,0xb30f3af3fadbdd0d,0x2df192df0fa2df3a,0x7cf1b2df0780df29,0xf95f05430f32b2df,0xa2df3590b2df780d,0xf32b9050455c0dff,0x030492df4b300b2d,0xdf0258f03034b2df,0x4042a2df1a2df1b2,331215057631]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[JQ,Ji,Jc,Ja,Jp,Jg,Jh],[Vw,Jb,Jc,Je,Ja,Jg],[Jm,Jz,Jc,Jd,Ja,Jg,Jh],[Jm,JM,Jb,Je,Ja,Jg],[Jm,Ji,Jb,Jc,Je,Ja,Jg],[Jm,Ji,Jb,Jc,Je,Jg],[Jm,Jr,Jc,Jd,Ja,Jg,Jh],[Jm,Jb,J7,Jc,Je,Ja],[Jm,Jb,J1,Jf,Jc,Jd,Ja,Jh],[Jm,Jb,JI,Jc,Je,Ja,Jg],[Jm,Jb,Jf,Jc,Je,Ja],[Jm,Jb,Jf,Jc,Jd,Ja,Jl,Jh],[Jm,Jb,Jc,Je,Ja,Kb,Jg],[Jm,Jb,J3,Je,Ja,Jg],[Jm,Jf,Js,Jd,Ja,Jh],[Jm,Jc,Js,Je,Ja,Jg],[Jm,Jc,Je,Ja,Jp,Jg],[Jm,Jc,Jd,Ja,JG,Jg,Jh],[Kx,Jb,Jf,Jc,Jd,Ja,Jl,Jh],[JK,Jb,Jf,Jd,Ja,Jh],[JK,Jb,Jc,Je,Ja,Jg],[Vy,Jb,Jc,Je,Ja,Jg],[Jz,Ji,Jb,Jc,Jd,Ja,Jg,Jh],[Jz,Ji,Jb,Jc,Jd,Jg,Jh],[Jz,Ji,Jc,Jd,Ja,Jp,Jg,Jh],[Jz,Ji,Jc,Jd,Ja,Jg,Jh],[Jz,Jb,Jc,Jd,Ja,Jg,Jh],[Jz,Jb,Jc,Jd,Jg,Jh],[Jz,Jc,Jd,Ja,Jp,Jg,Jh],[Jz,Jc,Jd,Ja,Jg,Jh],[JR,Ji,Jb,Jc,Jd,Ja,Jg,Jh],[JR,Jb,Jc,Jd,Ja,Jg,Jh],[Kj,Jr,Jb,Jc,Jd,Ja,Jg],[Kj,Jr,Jc,Jd,Ja,Jg],[JX,Kt,Jb,Jc,Jd,Ja,Jg],[JX,Ji,Jb,Jf,Jc,Jd,Ja],[JX,Ji,Jc,Js,Jd,Ja,Jg],[JX,Ji,Jc,Jd,Ja,Jp,Jg],[VD,Jb,Jd,Ja,Jg,Jh],[K9,Jb,Jc,Je,Ja,Jg],[Kz,Jb,Jf,Jc,Jd,Ja,Jh],[Kt,Ji,Jb,Jc,Je,Ja,Jg],[Kt,Jb,Jc,Je,Ja,Jg],[Kt,Jb,KQ,Jd,Ja,Jg,Jh],[Kt,Jb,Jd,Ja,Jt,Jg,Jh],[J8,Jb,Jf,Jc,Je,Ja],[J8,Jb,Jf,Js,Jd,Ja,Jh],[J8,Jb,Jf,Jd,Ja,Jt,Jh],[J8,Jb,Jc,Jd,Ja,Jl,Jh],[JL,Ji,Jb,Jc,Je,Ja,Jg],[JL,Jb,Jf,Jc,Je,Ja],[JL,Jb,Js,Je,Ja,Jg],[JL,Jb,Je,Ja,Jt,Jg],[JL,Jb,Jd,Ja,JE,Jg,Jh],[JF,Jb,Jf,Jc,Jd,Ja,Jh],[KX,Ji,Jc,Jd,Ja,Jg,Jh],[KX,Jb,Jc,Je,Ja,Jg],[Qb,JM,Jb,Jd,Ja,Jh],[Qb,Jb,Jc,Jd,Ja,Jh],[JM,Ji,Jb,Jd,Ja,Jg,Jh],[JM,Jb,J7,Jd,Ja,Jh],[JM,Jb,Jf,Jd,Ja,Jh],[JM,Jb,Jc,Je,Ja,Jg],[JM,Jb,Je,Ja,Jg],[JM,Jq,Jd,Ja,Jg,Jh],[VL,Jb,Jc,Jd,Ja,Jh],[QA,Jb,Jc,Je,Ja,Jg],[VN,Jb,Jc,Je,Ja,Jg],[VO,Jb,Jc,Je,Ja,Jg],[Ji,Jr,Jc,Jd,Ja,Jg,Jh],[Ji,Jb,J7,Jc,Jd,Ja,Jh],[Ji,Jb,JI,Jf,Jc,Jd,Ja,Jh],[Ji,Jb,JI,Jc,Je,Ja,Jg],[Ji,Jb,J9,Jc,Jd,Ja,Jg,Jh],[Ji,Jb,Jf,Jc,Je,Ja],[Ji,Jb,Jf,Jc,Jd,Ja,Jl,Jh],[Ji,Jb,Jf,Jc,Jd,Jl,Jh],[Ji,Jb,Jf,KQ,Jd,Ja,Jh],[Ji,Jb,Jf,Js,Jd,Ja,Jh],[Ji,Jb,Jf,Jd,Ja,Jt,Jh],[Ji,Jb,Jc,KD,Jd,Ja,Jh],[Ji,Jb,Jc,KE,Jd,Jg,Jh],[Ji,Jb,Jc,J2,Jd,Ja,Jh],[Ji,Jb,Jc,V5,Jd,Ja,Jh],[Ji,Jb,Jc,K2,Jd,Ja,Jg,Jh],[Ji,Jb,Jc,Xa,Jd,Ja,Jh],[Ji,Jb,Jc,KQ,Je,Ja,Jg],[Ji,Jb,Jc,Qe,Jd,Ja,Jh],[Ji,Jb,Jc,Js,Je,Ja,Jg],[Ji,Jb,Jc,Je,JA,Ja,Jg],[Ji,Jb,Jc,Je,Qn,Ja,Jg],[Ji,Jb,Jc,Je,Q3,Ja,Jg],[Ji,Jb,Jc,Je,Ja,Jp,Jg],[Ji,Jb,Jc,Je,Ja,Jt,Jg],[Ji,Jb,Jc,Je,Ja,Kb,Jg],[Ji,Jb,Jc,Je,Jp,Jg],[Ji,Jb,Jc,Jd,Ja,JG,Jg,Jh],[Ji,Jb,Jc,Jd,Ja,JE,Jg,Jh],[Ji,Jb,Jc,Jd,Ja,K0,Jh],[Ji,Jb,Jc,Jd,JG,Jg,Jh],[Ji,Jb,Jc,JA,Ja,Jg],[Ji,Jb,J3,Jd,Ja,Jg,Jh],[Ji,Jq,Jc,Jd,Ja,Jg,Jh],[Ji,QF,Jc,Jd,Ja,Jg,Jh],[Ji,Jf,Jc,Kg,Jd,Ja,Jh],[Ji,Jf,Jc,Jd,Ja,Jp,Jh],[Ji,Jf,Js,Jd,Ja,Jh],[Ji,Jc,K3,Jd,Ja,Jg,Jh],[Ji,Jc,Js,Je,Ja,Jg],[Ji,Jc,Je,Ja,Jp,Jg],[Ji,Jc,Jd,Ja,JG,Jg,Jh],[Jr,Jb,Jf,Jc,Jd,Ja,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 670) (nx := stop_x_6) (decHints stop_P 1454 [0xdf452b2df021b3df,0x53df4a3df46303b2,0x2df8d2df02462f0e,0x04d2df5950df0bcc,0x70df003df069b2df,0x0f5f591f0103df47,0x3df5dc003df233df,0xc501c2df45073fc0,0x0205cb2df8c0a408,0xdf04b9101b070107,0x03dfd53df097fdb2,0x1093f0582fc03df1,0xf542df01e3fc63df,0x1060fb2df1bf2c2d,0x42df20101b0b1565,0xf873df050508d501,0x3df060ef2df1993d,0x24f4c2df0af0dc20,0x6f0c2dffb2df097f,0x21a93df0a1dffcfb,0xdf94068f2122df31,0xb10a519a3df4b0c2,0xe5f045020101b0a0,0x53df4a50df233df0,0x90df070e0f4a2f0d,0xdf0952df22c2df03,0x0ed4c2df6d1df5d1,0x1df7d1df4c2df407,0x7020473f060f5f8d,0xf3121a93df5c2df0,0x05e0df2a1df2222d,0xd3f0b50df46c2df9,0xdf7c2df34f322df0,0xc2df4a52dfd4f5e0,0xe0dfa0c3f0a50df8,0x0a0a08c2df4a7f02,0xf034b7f0953df45b,0x303dc2df03047a0d,0x30d2df04ec2df949,0x57a0df5592df2530,0xc2df0b360df3b2df,0x521d2df0b5fc2dfa,0xf0950df050950df0,0x0950df0950df2d2d,0x2df6d2df8253d2df,0xf527a0dfbc2df209,0xf950df2360df950d,0xf360df7a0df95d2d,0x704b952390387d2d,0xf90571cd2dfbd2df,0x790df05274b0790d,0x2df0ed2df4bdd2df,0xf03030ad0df091ba,0x101ca2dfdb70ad0d,0x1301e2df3dbbd0df,0xfdb0e2dfad0df010,0x73093fa2df07ad0d,0x2df93030b2df0705,0xdf03032e2df03079,0xf3a2df1b2df947a1,0xf2e2df5c05c04a2d,0xdf5c52b2df049d1d,0xe5f045e2df050ac2,0xdf0403df105b01b0,0xe2df17d0df0358a1,0x139e2df15bae2dfb,0x08e2dfae2dfbe2df,0xe23df0b9af242df3,0xf0b13130f2df030a,0xb1a3f1535073fa2d,0x31f2df1030310a13,0x0520f2df057e2df0,0xf1051f2df01fe2df,0xe2df583df1aaf1c5,0x2df103032f2df108,0x216e2df033f2df5f,0x7f2df0103039e2df,0xfaf12f2dfad1df01,0x01ee2df01ae2df21,0xf1013f2df01f60df,0x2dfce2dfbe2df18a,0xf60df1f60df1037f,0x6f2df5f2df14f2df,0x3130303050713013,0x101aaf18bf030301,0x1df45e2df0101010,0x1b0e60df1f2df0bd,0x0df38f2df40e60df,0xab2df2b3102b1349,0xbbf2dfc40dfdc0df,0xf2df3ca1dfaf2df2,0xf2df0504b30202c9,0xf2df0c40df08b01c,0x2df01c40dfea1dfc,0xf2df101df2df01ff,0xdf1003df0504950e,0x203df10161e0f103,0xf2df770df06010ed,0xdf770df01018cf0e,0x1018cf303df01203,0x03df4df2df770df0,0xf40770df1b0126f0,0x03df101303dfff2d,0x1017c0dfab03b104,0xbb2df030503df33b,0xdf7c0df01017c0df,0x3df0607c0df3b603,0x1703df0144e2df5a,0xd0410d903df03410,0xb2b12b0db3ac1419,0x049b03df3ac3234d,0xfdd204b1c03df053,0x151565065132f03d,0xdf53c33df20583f5,0x3df5050b3c502242,0xbad013df304b10f0,0x01316cfb73df3138,0x92dfb92df06913df,0x3df213df00a2df1c,0x0b2df013883df181,0xf7622df833df30cd,0xf582df0a33dfa13d,0x313df3dc0ad3933d,0x52df613df413df30,0x13dff03df0d52dfe,0xf1df513dfbbfabfb,0x19d2df60f12a8f14,0x0df67f32822df60f,0x13413df903b1df66,0x3b33df21afad2df3,0xdf660df67f3d5f02,0x713df613df32b113,0xbdd030307304b910,0x3048a2df9913df32,0x2a13df0cf0303020,0xd2df4b998ff83df1,0x0702722df0dd2dfb,0xdf04f0dfb5f660df,0x304b1313050ddb13,0x0504b930d13df0b5,0x3704b131302e13df,0x1305f13df5b1df02,0x304023df95304b13,0x0302304b130123df,0x9af0f2df032223df,0x87ff93df323df010,0x0913df3050207373,0xc02223df87f03c05,0x2df72423df434045,0x3df523df49a2df5a,0xf05a13df4042071a,0x1c0b423dfb60df1c,0xd33dff3f0a9ba101,0xb9b0b03a9b3f02df,0x3f0bf3f213df09b0,0xb2dfa9b03df3f0bf,0xe1df4549b3d04ab6,0x2df903df0309b727,0xdf50201418b2df7b,0xf3be1dfae1df0623,0xff23df020dc0723d,0x042d2dfdc2df7a3d,0x1f2df05242c04bd2,0xfcd2df8a3df033df,0x0702070560dfed2d,0xf0a0b13df560df05,0x560df050f03cef1d,0x0df0a9b1012a23df,0x9b043df0b0a9b2fe,0xfe0df513df09b0b0,0xf133dfbd0fe0df0b,0xb9da0df3d2dfec2d,0xdf204823df230304,0xc3012b09923dfc13,0x23df07309a23df3a,0xdf323df176f11f3b,0xa1d92df202df3f93,0xf3f3f1c2dfcb2df5,0x8f012dfe33df523d,0xdf133dff23dfa9bd,0x0b3cb2df511f3143,0x3f4b1df033df0b9b,0x50495f3f0b813dff,0xdf4020497233df47,0xdf030495433df333,0x0c60df3030313733,0xbe92df833df92cbf,0xdf2405d2dffc2df4,0x3933df07772df262,0xdf744b2df6a2dfac,0x33df23acc01df2e2,0xd1dfac3462df4afb,0xdf06b5050a33df7e,0xfd33df07a2df7c33,0xdf1b2dfee1dfe33d,0xf7a33dfb60df7b60,0x25b60dfc9f20fd1d,0xb2df143df0bf92df,0xd2df1d2df0d2df02,0xa0df7072057d2df6,0x5cf043df0b933dfd,0xf805b2df28bd2c24,0x4b143f33df723e2d,0x0343df1010230710]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[Jr,Jb,Jc,Je,Ja,Jg],[Jr,Jb,Jc,Jd,Ja,JG,Jg,Jh],[Jr,Jq,Jc,Jd,Ja,Jg,Jh],[Jr,Jf,Jc,Jd,Ja,Jh],[Jr,Jc,Je,Ja,Jg],[Jr,Jc,Jd,Ja,JG,Jg,Jh],[Jr,Jc,Jd,Ja,Jp,Jg,Jh],[JS,Jb,Jf,Jc,Jd,Ja,Jh],[JS,Jf,Jc,Jd,Ja,Jh],[JT,Jb,Jf,Jc,Jd,Ja,Jl,Jh],[JT,Jb,Jf,Jc,Jd,Ja,Jh],[QB,Jb,Jc,Je,Ja,Jg],[K1,Jb,Jc,Je,Ja,Jg],[Jb,QD,Jc,Jd,Ja,Jh],[Jb,Jq,Jf,Jd,Ja,Jh],[Jb,Jq,Jc,Je,Ja,Jg],[Jb,J7,Jc,Je,Ja],[Jb,J7,J3,Jd,Ja,Jh],[Jb,VT,Jc,Je,Ja,Jg],[Jb,VU,Jc,Je,Ja,Jg],[Jb,Ke,Jf,Jc,Jd,Ja,Jh],[Jb,Ke,Jc,Je,Ja,Jg],[Jb,Ke,Jc,Jd,Ja,JE,Jg,Jh],[Jb,QE,Jf,Jc,Jd,Ja,Jh],[Jb,QE,Jf,Jc,Jd,Jh],[Jb,QF,Jc,Je,Ja,Jg],[Jb,VV,Jc,Jd,Ja,Jh],[Jb,KP,Jc,Je,Ja,Jg],[Jb,VX,Jc,Je,Ja,Jg],[Jb,0xc8c8c8c888888888,Jc,Je,Ja,Jg],[Jb,J1,Jf,Jc,Je,Ja],[Jb,J1,Jf,Jc,Jd,Ja,Jp,Jh],[Jb,J1,Jf,Js,Jd,Ja,Jh],[Jb,J1,Jf,Jd,Ja,Jt,Jh],[Jb,J1,Jc,Jd,Ja,Jl,Jh],[Jb,JI,Jf,Jc,Je,Ja],[Jb,JI,Jc,K3,Je,Ja,Jg],[Jb,JI,Jc,Je,Ja,Jp,Jg],[Jb,JI,Je,Ja,Jt,Jg],[Jb,J9,Jf,Jd,Ja,Jh],[Jb,J9,Jc,Je,Ja,Jg],[Jb,J9,Jd,Ja,Jt,Jg,Jh],[Jb,Km,Jc,Je,Ja,Jg],[Jb,V0,Jc,Je,Ja,Jg],[Jb,Jf,Jc,Ka,Jd,Ja,Jh],[Jb,Jf,Jc,JB,Jd,Ja,Jh],[Jb,Jf,Jc,JD,Jd,Ja,Jh],[Jb,Jf,Jc,QH,Jd,Ja,Jh],[Jb,Jf,Jc,Kq,Jd,Ja,Jh],[Jb,Jf,Jc,Kg,Je,Ja],[Jb,Jf,Jc,Kg,Jd,Ja,Jl,Jh],[Jb,Jf,Jc,KG,Ja,Jl,Jh],[Jb,Jf,Jc,Je,Qn,Ja],[Jb,Jf,Jc,Je,J4,Ja],[Jb,Jf,Jc,Je,Ja,Jp],[Jb,Jf,Jc,Je,Ja,Jl],[Jb,Jf,Jc,Je,Ja,Kb],[Jb,Jf,Jc,Jd,Ja,J5,Jh],[Jb,Jf,Jc,Jd,Ja,QN,Jh],[Jb,Jf,Jc,Jd,Ja,JE,Jh],[Jb,Jf,Jc,Jd,Ja,Xk,Jh],[Jb,Jf,Jc,Jd,Ja,KJ,Jl],[Jb,Jf,Jc,Jd,QN,Jh],[Jb,Jf,Js,Je,Ja],[Jb,Jf,Js,Jd,Ja,Jl,Jh],[Jb,Jf,Je,Ja,Jt],[Jb,Jf,Jd,Ja,JE,Jh],[Jb,Jc,KD,Je,Ja],[Jb,Jc,KE,Je,Ja,Jg],[Jb,Jc,JD,Jd,Ja,Jh],[Jb,Jc,J2,Je,Ja],[Jb,Jc,J2,Jd,Ja,Xo,Jh],[Jb,Jc,QI,Je,Ja,Jg],[Jb,Jc,K2,Jd,Ja,Jg,Jh],[Jb,Jc,K3,Je,Ja,Jg],[Jb,Jc,Qe,Je,Ja],[Jb,Jc,Js,Je,Ja,Kb,Jg],[Jb,Jc,Je,0xf300f30033003300,Ja,Jg],[Jb,Jc,Je,0xf500f50055005500,Ja,Jg],[Jb,Jc,Je,Q0,Ja,Jg],[Jb,Jc,Je,Q1,Ja,Jg],[Jb,Jc,Je,Q2,Ja],[Jb,Jc,Je,Ja,0xff0aff0affaaffaa,Jg],[Jb,Jc,Je,Ja,0xff0cff0cffccffcc,Jg],[Jb,Jc,Je,Ja,JG,Jg],[Jb,Jc,Je,Ja,JE,Jg],[Jb,Jc,Je,Ja,QO,Jg],[Jb,Jc,Je,Ja,Jp,Kb,Jg],[Jb,Jc,Je,Ja,K0],[Jb,Jc,Je,Ja,Jt,Kb,Jg],[Jb,Jc,QX,Ja,Jg],[Jb,Jc,JA,Ja,Jg],[Jb,J3,Je,Ja,Jg],[QD,Jq,Jc,Jd,Ja,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 670) (nx := stop_x_6) (decHints stop_P 1346 [0xb543df101011b3df,0x443dfa3aba2df013,0x3db1db171cb0df06,0x0a1f3a43df0b03df,0xdf0101cb0dfdb2df,0x0df1b010343dfcb0,0x91443df02704b2cb,0x43df101b10701010,0x4b7da2df17743df6,0xb17843df170e2df1,0xdfca2dfdbb43df1d,0xdfdb2df7943dfb03,0x43dfcb0df7171cb0,0xfaccb0df1bdb1db8,0x943df821e2df807a,0x38a43df09c2df4b2,0x43df1302b1420314,0xdfd43df1eb2df23f,0xf23aa2dff43dfc43,0xf053dffd2df1eb2d,0xf2c8f0312a8fe43d,0x2b153df5a0dfcb1d,0x4c0df3453df353df,0xf23553df23412b13,0x53df32bbb1df5a0d,0xfb0f0d30df010a02,0x8c0df0a3b101d30d,0xf0a3b112df753df0,0x0df0101454f3853d,0x148c0df0b653df8c,0x333dfd32df0a53df,0xfc53df1060c5f86f,0x3dfe9fb53df0562d,0xdf460a0e5f496f43,0x3df0b53df405ba53,0x482dfef2df136fc0,0x3df050101010197f,0x7ff53df01533dfd5,0x33df0405b063df4f,0x071043b048b0a016,0x21f0a5163df10101,0x01010121f450708b,0xdfdf0df0101df0df,0xdf0df0df1b010163,0xf1010101363df263,0x0463df101410563d,0xf14648b0b3f733df,0x212dfd42df10663d,0xf171f0174f0d03df,0x6a3df14763df052d,0xf01010863df382df,0xcf101bc0df10bc0d,0xb2df963df3a63dfe,0xfd63df142f109f1f,0x63df1e3f6af8b63d,0x42dfe3f2c2df3139,0xdfe3f121e3f1bb1c,0xf742df0a63df10e1,0xdfe3f1bb17c2dfe3,0xb63df1e3f10bf282,0x2121312842df1e3f,0x01d63df6b21182df,0x102f03df16342df1,0x210a3f201610109f,0xdf972df202050120,0xf2df1de0df202de0,0xdf610bf0250dcf21,0x1b60b0bff72dfe72,0x3df1d3f102310365,0x013df9cf1a3f10e6,0x3dff63df10c3f102,0x61060f63df1810e6,0x20b83f042df10101,0xf3183f173df10a10,0xf2b490df229f3c2d,0xf32b310eb1df983d,0x10882dfb83df273d,0xf0d6f1793df01530,0x62dfd6f893df773d,0xf2ec1df1a83df017,0xf32a0dffb1dfc83d,0x0673df93f2a0df93,0x0fa93dfc63df049f,0x90c1df049f172dfd,0x34873df4b035b93f,0xf3a73df1c1df0130,0xf2b4c0df272df387,0xf32b3412c1dff83d,0x33dff82df010b73d,0x2dfc73df30c5f048,0x3df3c1df0960df86,0x0128af031fc1dfa7,0x4f2df1c73df90231,0x113df982df2732df,0xc1df2fb2180153df,0xd73df60f10e90df4,0xdf1cd1010124b202,0x3df832df8e1dff73,0x84f313df0a03df09,0x083df393df372df1,0x740df933df09e1df,0xf010962df2963df0,0xf108b4d06dbf872d,0xdfe22dfc73df5f2d,0xfb82df1193df2932,0x613df413df60f160,0xdf353df0c2df59f2,0x15b06c2dffc20253,0x2df5afa62dfd63df,0xc1df15b15af42fa6,0x2160f025b27c1df6,0x160f1cdd73df60f1,0xd293dfcf1dfdf1df,0x10653df102513dfc,0x3c82df201cd593df,0x21b62df282021212,0x010283df6b212020,0x80101810383df101,0x0218102312483df0,0xa32df6f2df583df1,0x453df713dfd82df2,0x0f05bb9f2fb215b0,0x3df1010192d73df6,0x06aafbcf02f2df68,0x2df94fa33dfa13df,0x1df093df06c5f64c,0xff1f193dfa63df1f,0x293df02e1df6d62d,0xdf231ccf7f2dfd9f,0xfaf020553df23b33,0x203e1df2bb21faf2,0x93df6b26202d80df,0xf232df3f2df04201,0xdf08c2df6b2fb13d,0xf5bb63df2f1df393,0x3df0642f6e62dfc6,0xdf01609f68f1df59,0x2c13df02c13df332,0x2dff62df693df219,0x142f672df15b2107,0x1493dfa80df001df,0x2fd13df902df0108,0x150101042f1ebf6c,0xb1f2e13df50a3f20,0x120fbffbf6e80df0,0x0e80df0be80df015,0xf793df9bc1df049f,0xdf4b602dfd0fa93d,0xdf0c5f1e82df6993,0x3df1cc1df640ff13,0x0df121010a02dfc9,0xf1021232d80df3d8,0x508b20a50102c93d,0x0124150151206420,0x93dfe83df4054502,0xdf4048b06c33df0e,0x2010141416d2f423,0xf2293df10753df10,0x1b104101b1010a3d,0x2f4a8be2fa04a051,0xc0df010101013bae,0xdf3ba3ba3bf73dfa,0x02cf20903df50ac0,0xf60510c1f2623df5,0x23df01b10511b183,0xab01b11b13b666f7,0x03a3df1083b03b04,0x3dfb23df823df05b,0x43df5c2df0d7f2f3,0xc2df0120943df9c4,0x209f1df206f80df5,0xdf0f80df1bf1df01,0xdf512df8f2df0f80,0x48b20a923df02923,0x483dfc3f01010101,0x3f1b0101010493df,0x043df0b01b11b10c,0xf0dfa020853df0b0,0xfa23df047f0dfa27,0x2015b10106fd01d1,0x1a02593df16173df,0x2bfd23df01b101a8,0x1a3df11b13b601b1,0xf7a3dff3f3b412df,0x2df8a3df11c2df76,0x0f3f3bf3f883df15,0xf06a50dfb4f233df,0xf1eda50df88f9a3d,799903121197]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[VR,Jf,Jc,Jd,Ja,Jh],[Jq,Jf,Jc,Jd,Ja,Jh],[Jq,Jf,Jd,Ja,Jh],[Jq,Jc,Je,Ja,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 670) (nx := stop_x_6) (decHints stop_P 44 [0xa3df0e0f0101b3df,0x2df1da3df0e0f01c,0x3dff32dfe32df9ff,0x2dffa3df15e1df33,0xa3df180dfb01df57,0xf433dfe9f303df0e,0xd0101ba3dfed6e1d,0x1b010ea3dfda3dfe,237]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 473 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[Qo,Jk,Jb,Jc,Jd,Ja,Jg,Jh],[Qp,Jb,Jc,Jd,Ja,Jg,Jh],[K5,Jk,Jb,Jc,Jd,Ja,Jg,Jh],[K5,Jb,Jc,Jd,Ja,Jg,Jh],[Jk,Jj,Jb,Jc,Jd,Ja,Jg,Jh],[Jk,Jx,Jb,Jc,Jd,Ja,Jg,Jh],[Jk,JO,Jb,Jc,Jd,Ja,Jg,Jh],[Jk,Jy,Jb,Jc,Jd,Ja,Jg,Jh],[Jk,Jm,Jb,Jc,Jd,Ja,Jg,Jh],[Jk,Jm,Jb,Jc,Jd,Jg,Jh],[Jk,Jm,Jc,Jd,Ja,Jg,Jh],[Jk,JL,Jb,Jc,Jd,Ja,Jg,Jh],[Jk,Ji,Jb,Jc,Jd,Ja,Jg,Jh],[Jk,Ji,Jc,Jd,Ja,Jg,Jh],[Jk,Jb,JI,Jc,Jd,Ja,Jg,Jh],[Jk,Jb,J9,Jc,Jd,Ja,Jg,Jh],[Jk,Jb,Jf,Jc,Jd,Ja,Jh],[Jk,Jb,Jc,Qd,Jd,Ja,Jg,Jh],[Jk,Jb,Jc,Js,Jd,Ja,Jg,Jh],[Jk,Jb,Jc,Je,Ja,Jg],[Jk,Jb,Jc,Jd,Ja,Jp,Jg,Jh],[Jk,Jb,Jc,Jd,Ja,Jt,Jg,Jh],[Jk,Jb,Jc,Jd,Jp,Jg,Jh],[JN,Jb,Jf,Jc,Jd,Ja,Jh],[Jj,Jx,Jb,Jd,Ja,Jg,Jh],[Jj,JO,Jb,Jd,Ja,Jg,Jh],[Jj,Jm,Jb,Jc,Jd,Ja,Jg,Jh],[Jj,JL,Jb,Jd,Ja,Jg,Jh],[Jj,Ji,Jb,Jc,Jd,Ja,Jg,Jh],[Jj,Jr,Jb,Jc,Jd,Ja,Jg,Jh],[Jj,Jr,Jc,Jd,Ja,Jg,Jh],[Jj,Jb,Jq,Jc,Jd,Ja,Jg,Jh],[Jj,Jb,JI,Jd,Ja,Jg,Jh],[Jj,Jb,Jf,Jc,Jd,Ja,Jh],[Jj,Jb,Jf,Jd,Ja,Jh],[Jj,Jb,Jc,Je,Ja,Jg],[Jj,Jb,Jc,Jd,Ja,Jp,Jg,Jh],[Jj,Jq,Jc,Jd,Ja,Jg,Jh],[Ju,Jb,Jc,Jd,Ja,Jg,Jh],[Qq,Jb,Jc,Je,Ja,Jg],[K6,Jb,Jc,Je,Ja,Jg],[JU,Jb,Jc,Je,Ja,Jg],[Qk,Ji,Jb,Jc,Jd,Ja,Jg,Jh],[Jx,Jy,Jb,Jd,Ja,Jg,Jh],[Jx,Jm,Jc,Jd,Ja,Jg,Jh],[Jx,Ji,Jb,Jc,Jd,Ja,Jg,Jh],[Jx,Ji,Jc,Jd,Ja,Jg,Jh],[Jx,Jb,Jc,Je,Ja,Jg],[Jo,Jb,Jf,Jc,Jd,Ja,Jh],[Kc,Jb,JI,Jc,Jd,Ja,Jg,Jh],[Kc,Jb,Jc,Jd,Ja,Jg,Jh],[JO,Ji,Jb,Jc,Jd,Ja,Jg,Jh],[JO,Jb,Jc,Je,Ja,Jg],[Jn,Jb,Jf,Jc,Jd,Ja,Jh],[Vq,Jb,Jc,Jd,Ja,Jg,Jh],[Vs,Jb,Jf,Jc,Jd,Ja,Jh],[Jy,JL,Jb,Jd,Ja,Jg,Jh],[Jy,Ji,Jb,Jc,Jd,Ja,Jg,Jh],[Jy,Jb,Ke,Jc,Jd,Ja,Jg,Jh],[Jy,Jb,Jf,Jc,Jd,Ja,Jh],[Jy,Jb,Jf,Jd,Ja,Jh],[Jy,Jb,Jc,Je,Ja,Jg],[Jy,Jb,Jc,Jd,Ja,JE,Jg,Jh],[JC,Ji,Jb,Jc,Jd,Ja,Jg,Jh],[JC,Jb,Jc,Jd,Ja,Jg,Jh],[JQ,Ji,Jb,Jc,Ja,Jg,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 473) (nx := stop_x_7) (decHints stop_P 1491 [0xab32c11f013ce2df,0xb273fd7f2b8be7f2,0xf0e0ffc08fd2072a,0x2302bd30eb0d14d3,0x31019c17c823215d,0x8683c206213bc102,0x26d82bd3276f0821,0x3f3000f826c81d20,0x2c6b3fbf2072018a,0x6f2b8bb2fe7f2ab3,0xf81f6b230ab273f5,0x308b206a0df04f1d,0x150df10f0806b94f,0x4b0f2047d9cf030f,0x32dfc7f90f2d47d0,0xc26f2bf0b70df054,0x048c50a1f4b70df2,0xdfb31df0b70df82f,0x72f8d0b70df8c532,0x8732dfc12dfc31df,0x2c8c591fa7f08020,0x1d92f20b24fb70df,0x3fcf0df9a2fb70df,0x2b013031301834f7,0x344f6d0302b02030,0xab32c01f23054af0,0x2b7d23ab2b73f2b0,0xf2c5b0df38c503d2,0xf5f3d273729d4b0d,0xf73f8c562f2ccc23,0x0df216f4b0df5b0d,0xa0f4b0df2c6bad5b,0x2f2050236b152058,0x304af54f6b26b439,0x20230236b11bfd21,0xd321f6b236f36b43,0x4d6b2df313c20dfa,0xdf136f206c0f2131,0x3970df4bef0df1b2,0xb8ba2f0ad32d46f0,0x84f23f0f20f74f22,0x64f970dfef0df96c,0x20490df01265d272,0x059f490df2c0f320,0x02043d2df6b7269f,0xdb1f08bc2f4246f3,0xfc669fbc7cdca0f9,0xf3b40fab2b2df21f,0xb740dfd1ff2fab04,0xfab90f81fb1f44f8,0xd1ff2fa0f9d80fd2,0xfe2fab8b34f8d82f,0x8b10f00fc1f54f14,0x5f28b52f66fab64f,0xf2f8273f03d246bf,0x208d3f2013b2df20,0x0ab084f82b7f11f0,0x2ab28ba4fc1f822c,0x1f02bf5f8b3d073f,0xdf192df18e2df01d,0xfb4f15b1260df292,0x7fc4f86f196f2303,0xfdc1dfc6f91e6f6f,0x658f195f616d4fb6,0xd50dfe1f02a6f31f,0x5cff4f6f1fd50df6,0x2f61623f13ff6f91,0x90df02507bf161b2,0xdf015f41fc90df6c,0x601bf050af33f932,0xd2e1f0101bf3c010,0x5f151f043f1bf051,0xd017f3bf1610141e,0x082df055f304bf16,0xdf0fa0df5b5f325f,0xa0df16501523c080,0xf3c080df071f08ff,0x0a6f31f217f71f07,0x45f080df35f50502,0x2df01027f3cfa0df,0x71f12f16b6f101c8,0xfb6f171f79f1023c,0x37f13f133f225fd4,0x4f171e0fc82df28f,0xf18f133f225f05fd,0x01c82df065f47f23,0x010255fc6f01019c,0x5bf101b11bf23c06,0x161525d0f162638f,0xf982df19e2df061f,0x1610235f1616d82d,0xdf892df32f5bf75f,0x6119f47f37f0dae2,0xf45f2f0dfd6f53f1,0x85f1f70df43f6c48,0xdf2f0dfe4f02f89f,0xf99f38fbc163ff70,0x5f28febbe2df992d,0xdf61fe82dfa82df6,0x671f3b13b171fd40,0x171f1f1f64bf109f,0xf51f00f6bf27f71f,0x75f09f41f661f109,0x009f1b71f171f63f,0xf20862012092df02,0x6bf8248f8060121b,0x5fc6f1019cc82df1,0x299f32ff6f1b1025,0xfa5f0e0f8a1df08b,0x3a1df7b401df6a78,0x1df68f5c278fa5f0,0x7b66a1df401df62a,0x63ba7b401df7a1df,0xd2dfcd2df6a2df3b,0xca1df4c3b0a90df8,0x1dfa90df010180f4,0xc92df3ba90df3bda,0x2dfdd2df3bad52df,0x0a9f4c3b0f90df7d,0x01014c3bf90df14f,0x90df3b4c9bff90df,0x3b6c52dfd92df3bf,0xb1df1990dfa5a2df,0x7b1df4b1df3babf6,0xb4c990df3b1df52f,0x0df5b1dfbbfcbf13,0xdf013990df4c3b99,0xdcb62df0ba32c152,0xdf9305a53cd62df5,0xdfcb1df050750bb1,0xdfcc1df5c6cf4042,0x1f077c1df2af01c1,0x1309c30390dfdbfe,0xf5d72df6af0a32c0,0xc62df2bc01dfb62d,0xf03c1df9302a2b3c,0x31fac3020707c01d,0x882dfac9cb5fb9f7,0xc01df04c1df2c1df,0xfebf7aca6f6c1df7,0xdf3b6f40df67c01d,0xc2dfed2df64c64e2,0x1df60d2dfc5f65be,0xfdbf81febfb9f01c,0xfabfbc1df0f1f6c5,0x40df69d1df0101c5,0xdf3cd3d1df8a0df6,0xf4d3c2df7d1dfeb1,0xdfe50df7b2df4d1d,0xdf9d1df0101cd5d1,0x2d1df2b0d1df1fc1,0xd1df1c5f1d1df030,0xf0ec1dfb4fbd1df8,0xdf8a0df9d6f1ad1d,0xf21212016d1dfe50,0x0ed1df16b7e0dfd0,0xe0df628b30011df1,0xcf021cf2b121a3f7,0x7e0dfd0f1e1df230,0xdfa3f011df1fd1df,0xb3f50a3f7e0df0e1,0x0b152df182df0130,0x1df9500ba62df5dc,0xdf0502074f0df03e,0xb252df3a2df654e1,0x42f642fd40df6a63,0x2f10f4e1df0dc2df,0x2fbbf5e1df041f64,0xbe1dfeb1dfdb1df4,0x052df8e1dfab1df0,0x1dfbb15b2f1df3cf,0x70df10f0dfcaf61f,0xdfbbec1dfce1df1d,0xdf0f0df6e1df10f1,0x20fee1dfae1df9e1,0x42fd70df7e1dff0f,0xdfbb86f2f1df3cf1,0x0df1bbe4f02f11f1,0xf0e5f42cfd70df0f,0xd9f144a2df15b0b3,0xc2df0070df1a60df,0x2a2df1a2df8c2df4,0x42df0a9f1df10101,0x73d2dfe62df88f4f,0x47d0497d45b72df0,0xdfd3f7cf1dfbf1df,0xdf1df100a2df10a2,0x92df5c2df16ef1df,0xaf6ff1df010107be,0xdf0dcc2df102df1b,0xd1dffc1df98f9df1,0xdf202df12dbf1df0,0x2df880dfd01df6e1,0xb0a0f40df88f0600,0xf302dfd9f0a03b03,0xf92dfef1dfebfd2d,0xdf41c1df688f1aaf,0x1dfaaf010190fcf1,0x0aaf1b010002dfff,0xf0a2df0a2dff42df,0x02df102df10d3fb3,0xdfb5f3a02df07303,0xc9afaf0df53c05c0,0xdfbb1df7301301fc,0xf0df0a8f602df5c0,0x73902df802df9afa,0xdf5cc8cf02c1df73,0x0dfc02dfaf0dfb02,0x1019c1417cf9af5c,0x01f09af3c1df1b3f,0x012dff02df3e1df1,0x2df3ab62f3e9fa2c,0x680dfa8f602df071,0xf4c1dff9f0a1b0df,0xdf08f05462f3a12d,0x000a680df0acf680]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[Jm,JM,Jb,Jd,Ja,Jg,Jh],[Jm,Ji,Jb,Jc,Jd,Ja,Jg,Jh],[Jm,Ji,Jb,Jc,Jd,Jg,Jh],[Jm,Jb,J7,Jc,Jd,Ja,Jh],[Jm,Jb,JI,Jc,Jd,Ja,Jg,Jh],[Jm,Jb,Jf,Jc,Jd,Ja,Jh],[Jm,Jb,Jc,Je,Ja,Jg],[Jm,Jb,J3,Jd,Ja,Jg,Jh],[Jm,Jc,Js,Jd,Ja,Jg,Jh],[Jm,Jc,Jd,Ja,Jp,Jg,Jh],[JK,Jb,Jc,Jd,Ja,Jg,Jh],[JX,Ji,Jb,Jc,Jd,Ja,Jg],[K9,Jb,Jc,Jd,Ja,Jg,Jh],[Kt,Ji,Jb,Jc,Jd,Ja,Jg,Jh],[Kt,Jb,Jc,Jd,Ja,Jg,Jh],[J8,Jb,Jf,Jc,Jd,Ja,Jh],[JL,Ji,Jb,Jc,Jd,Ja,Jg,Jh],[JL,Jb,Jf,Jc,Jd,Ja,Jh],[JL,Jb,Jc,Je,Ja,Jg],[JL,Jb,Js,Jd,Ja,Jg,Jh],[JL,Jb,Jd,Ja,Jt,Jg,Jh],[KX,Jb,Jc,Jd,Ja,Jg,Jh],[JM,Jb,Jc,Jd,Ja,Jg,Jh],[JM,Jb,Jd,Ja,Jg,Jh],[Ji,Jb,JI,Jc,Jd,Ja,Jg,Jh],[Ji,Jb,Jf,Jc,Jd,Ja,Jh],[Ji,Jb,Jc,KQ,Jd,Ja,Jg,Jh],[Ji,Jb,Jc,Js,Jd,Ja,Jg,Jh],[Ji,Jb,Jc,Je,Ja,Jg],[Ji,Jb,Jc,Jd,Ja,Jp,Jg,Jh],[Ji,Jb,Jc,Jd,Ja,Jt,Jg,Jh],[Ji,Jb,Jc,Jd,Jp,Jg,Jh],[Ji,Jc,Js,Jd,Ja,Jg,Jh],[Ji,Jc,Jd,Ja,Jp,Jg,Jh],[Jr,Jb,Jc,Jd,Ja,Jg,Jh],[Jr,Jc,Jd,Ja,Jg,Jh],[QB,Jb,Jc,Jd,Ja,Jg,Jh],[Jb,Jq,Jc,Jd,Ja,Jg,Jh],[Jb,J7,Jc,Jd,Ja,Jh],[Jb,Ke,Jc,Jd,Ja,Jg,Jh],[Jb,QF,Jc,Jd,Ja,Jg,Jh],[Jb,J1,Jf,Jc,Jd,Ja,Jh],[Jb,JI,Jf,Jc,Jd,Ja,Jh],[Jb,JI,Jc,K3,Jd,Ja,Jg,Jh],[Jb,JI,Jc,Je,Ja,Jg],[Jb,JI,Jc,Jd,Ja,Jp,Jg,Jh],[Jb,JI,Jd,Ja,Jt,Jg,Jh],[Jb,J9,Jc,Jd,Ja,Jg,Jh],[Jb,Km,Jc,Jd,Ja,Jg,Jh],[Jb,Jf,Jc,Kg,Jd,Ja,Jh],[Jb,Jf,Jc,Je,Ja],[Jb,Jf,Jc,Jd,Ja,Jp,Jh],[Jb,Jf,Jc,Jd,Ja,Jl,Jh],[Jb,Jf,Js,Jd,Ja,Jh],[Jb,Jf,Jd,Ja,Jt,Jh],[Jb,Jc,KD,Jd,Ja,Jh],[Jb,Jc,KE,Jd,Ja,Jg,Jh],[Jb,Jc,J2,Jd,Ja,Jh],[Jb,Jc,QI,Jd,Ja,Jg,Jh],[Jb,Jc,K3,Jd,Ja,Jg,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 473) (nx := stop_x_7) (decHints stop_P 1230 [0x0df552df060ce2df,0x12df91f0652df487,0x552dff72df0f5f4d,0x8c504973f567f4dc,0x7fb8f048c9a457f0,0xf67f652dfb92df09,0x1565106122df0524,0x92f500cf20101b0b,0xb2df322df05051bf,0xf060452df1fc2df8,0x2df1d1df0c20df3a,0xdf222df097fa2f82,0xdf43f7e1df96f522,0xfd9f0740dfc8f422,0x2df0606e2df6722d,0xb03b0a952dffcfd1,0xdf97fdcb8f57fa03,0xfdbf1af0a92df122,0x34f8d82fc8fb8f57,0xf97f51f322df097f,0xf3b1df622df0422d,0x50dff72df0e5f097,0x722dfa7f0b92df4b,0x2df4070e0f0b50df,0xf5f1af2a1df68f82,0x0b50df473fc8f060,0xf4b7f05e0dfa0d3f,0x3e9fa3ce22dfd22d,0xf802df9ccf3ab16f,0x580df0a3b0df902d,0xf32df6c1dfe32df0,0x80df07f0505c16f3,0xb01b0e5f05d32df5,0x42df3bf0b52df105,0x0a32c39af1cf3051,0x1313542df03a53c5,0x53507ccf31712df5,0x0a161a3f1342df0b,0xcfecf103031a15b1,0x6c2df1baf1640dfd,0x0303842df10242df,0x742df942dfa42df1,0x9130303050713013,0x1b42df17f03012b0,0x42df101010101baf,0xb03b0a0aaf88f06c,0xbc10e2df0dcf1a03,0x42df6d60df142df0,0x0df44fb42df88f0d,0xdf04bf1e42df01d6,0x0df1b010c42dfd60,0xdf3a1df4042df0d6,0x2df0f60dfecf0d42,0xf08b010f60df1be4,0x2df22f152df07d0d,0x06010e0f07d0df25,0x7c1df0452df870df,0xfcf13af870df0101,0xf01017c1dfa52df0,0x52df5c1352df870d,0x52dfe5fe01df26f5,0x5065132e5f870df9,0x383f51583f515156,0xc5021cf53582df20,0x62df0b162df50353,0xb2df313b20dfad32,0x6762df0131eb1dfa,0x02df1c02dfb02df0,0x0df4bcdacf6b0dff,0xf282df3cdd32df76,0x0482df862df72d1d,0xdc0ad3382dfbf1df,0xe1df662df562df2b,0x2df162df97ae1df9,0x0df6b0df45f35f96,0xf542df032462df76,0x737074c0df09109a,0x3c050762df305020,0x72df0f62df4c0df0,0x075c49cf112df920,0xdfa5f45862df4042,0xa0f9d272df0dc172,0x6072dfdcf342df8b,0xdfa012df7cfcb1df,0xf5e2df3be72df372,0x7fb8f57f4ce9fa8b,0xd8f272dfb42dfdc9,0xf5afacf1dfebfb9f,0xdf972df672dfca1d,0xdcb8f57fa0f9d782,0xdf262dfa9f572dfa,0x2dfdc4e1df27f772,0x2dc4b1df872dfa46,0x3d20432df032df49,0xecf95242c672df04,0x660df932df832df0,0xf660df0507020707,0xc772df02c0a0962d,0xc72df660df0d5f03,0xdfbcf43d93cacaac,0x212dfac972df0532,0xfe32df7c60df0f9f,0xf778fac482dfc60d,0x0df8cf257c60dfd8,0x2df232df0a12df9b,0xa0df732df632df33,0x0df7072f32dff5fe,0xf5f9b0df9382dfea,0xdf10183d2c2782df,0xb82dfa3a412df170,0x1aa32df9cbb0df06,0x92df0b5f3170df17,0x19cbb0df0af0bd30,0xdf1982dfbb0df010,0xcbb0dfa82df9c170,0x5f512df170df1719,0xcbb0df0af7f82dfb,0xfbb0df7171b32df9,0x82df9c170df1d82d,0x0df010a09cbb0dfe,0x5a0df592df11f05a,0xf476f082dfdc1df0,0x405b792df460a0e5,0x1f67f0992df892df,0x40df8f1df452df1a,0xf8f0df670df91014,0x50708bb0f0a5a92d,0x0df0701df101b0f4,0xdfff0df0101b3fff,0x92dfb3f701df1e92,0xf182df0b3fff0dff,0x013a2df47b48b0b3,0x2df2baa2df2e1df1,0x1caf119f1222df9a,0x08a2dfba2dfca2df,0x102162df16fd1df1,0x3f20da2df161619f,0xdf7afdcf7af1210a,0xd9f0e1dfed1df4d2,0xdf262df83f183f16,0x160df322df54ffa2,0x3b13b183f09f61f1,0x0b2df61160df683f,0xfda2df160df661f1,0x050160df1b83f183,0xdf06bee0df4f1df2,0xf2ecf10ee0df2fa2,0xfc9f60bf02501e1d,0x1b0b2df0bf60bf5c,0x24affbf1a3f10168,0xb2df3b2df10d3f10,0xdf101610602b2df1,0x04282df98f0104b2,0xe1dfcb2df30640df,0xf9b2df53f0a60dfc,0xdf742dfbb2df0a1d,0x2df9f1df6d1dfbb2,0x2dfff1df9c2df6c4,0xdfda1dfeb2dfcd00,0x422df64f0c2df462,0xdfea1dffb2dfcd5b,0xf62cff7f1c2df8a2,0xf75fbc2dfda2df9b,0xf05b1df2c2dfcd63,0x29a2df0740df382d,0x0648f4cf010ee1df,0xdf10b20df0c2df0d,0x1df8d1dfcb2dfa42,0xdf202df1ac2df2bd,0x4f2662df562dfe90,0x492df392df522df7,0x2df15b0c22df4d20,0xcaf3cf2f1df3cfca,0x289f85f15b12f1df,0x0dfdb2dfcd21025b,0xc2df6b11c2df5be9,0x9d1df0842df5bcd7,0x482df862df07bbaf,0xf6640df6822df46f,0xf1df03fac2dfaa2d,0x9c2df7b66a1df7b0,0x962dfad1df0942df,0xfe90dfd22df7b84f,0xcaf61f1dfc4fba2d,0x17b19fbc2df7b67b,0x7b94fa62dffb1df0,0xdc2df7b61caf17bf,0xf2b62df50a3f2015,0x95f95f608b0df0b2,0xfec2df7b67b8b0df,0x0640df16cf7b8b0d,0xdf158f7b56fc62df,0x0d2df7b60c1df1d2,0x24156420508b20a5,0xf07b52d2df7b67b1,0x004d2df48b06582d]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[Jb,Jc,Qe,Jd,Ja,Jh],[Jb,Jc,Js,Je,Ja,Jg],[Jb,Jc,Je,Qn,Ja,Jg],[Jb,Jc,Je,Q3,Ja,Jg],[Jb,Jc,Je,Ja,Jp,Jg],[Jb,Jc,Je,Ja,Jt,Jg],[Jb,Jc,Je,Ja,Kb,Jg],[Jb,Jc,Jd,Ja,JG,Jg,Jh],[Jb,Jc,Jd,Ja,JE,Jg,Jh],[Jb,Jc,Jd,Ja,QO,Jg,Jh],[Jb,Jc,Jd,Ja,K0,Jh],[Jb,J3,Jd,Ja,Jg,Jh],[Jq,Jc,Jd,Ja,Jg,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 473) (nx := stop_x_7) (decHints stop_P 268 [0xbc2f172df40ce2df,0xdf5d2df7b65c1417,0xd8f272df46aafd42,0xc2df960df61afb1f,0xa1df2d2df63b6a09,0xd2df05d2df960df7,0x3b4c0960df6b1df6,0xa2df3b4cd2f45afa,0xeb2dfb90df010167,0x9a1df9d2df3b4c3b,0x12df6e52df0b90df,0xc1f0dfe2f0572dfb,0xdfaa1dfad2df3b64,0xdf672df0bd2df1f0,0x8fd1ff2f782df972,0x2df0740dfc8f97fc,0xf6eb064b2df6bffa,0xf1e2df00c2df740d,0x2f43b0a03b0a7b1d,0x42df6740dfd1f8bf,0x6592dfc1f772df0e,0xf5b0b2df65be22df,0xc6acbf3e2df0bc2d,0x09f65b9b1df63b64,0xd2df12e2df5b65b6,0xf872df4c3bbc1df6,0xdf3b622df66f1e2d,0xdf17b0dff22df692,0x63b5b2df5e1df3e2,0xfa3b4c2c2df7b0df,0x2dfd72df6af67b0d,0xcb82df2af0e7f288,0x0df2af0120f82df9,0xb0df8ed2df7b60ab,0xdfcc1dff42df07ba,0xc8b20ab72df02b72,0xc2dfd3f010101015,0x80df101df1cc2df5,0x0dfd3f6b41fd2dfb,0xf01b181b0e2df0b8,0xf5b670f01a4fc72d,0xbff72df5c7b12e2d,0x7bb50df6e2df7b62,0x082dfdc1dfa52df0,0x15c7e2dfe0f8a1df,0xae2df9e2dfe0f010,0xbe2df280df901df1,672005647]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 139 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[Jk,Jb,Jc,Jd,Ja,Jg,Jh],[Jj,Jb,Jc,Jd,Ja,Jg,Jh],[Jx,Jb,Jc,Jd,Ja,Jg,Jh],[JO,Jb,Jc,Jd,Ja,Jg,Jh],[Jy,Jb,Jc,Jd,Ja,Jg,Jh],[Jm,Jb,Jc,Jd,Ja,Jg,Jh],[JL,Jb,Jc,Jd,Ja,Jg,Jh],[Ji,Jb,Jc,Jd,Ja,Jg,Jh],[Jb,JI,Jc,Jd,Ja,Jg,Jh],[Jb,Jf,Jc,Jd,Ja,Jh],[Jb,Jc,Js,Jd,Ja,Jg,Jh],[Jb,Jc,Je,Ja,Jg],[Jb,Jc,Jd,Ja,Jp,Jg,Jh],[Jb,Jc,Jd,Ja,Jt,Jg,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 139) (nx := stop_x_8) (decHints stop_P 472 [0xdfdc20df00f6c32f,0xdf3bf14f04f681f4,0x0df840df2df0f801,0x7c0d10f6dc70dfb2,0xc2df0f00f6c801df,0xfc70dfb20df1d5db,0xdfeb70f7d80f801d,0x801dfc70df52fb20,0x0dfb20df20fc70df,0x8f12fa7f82f4d1c7,0x8de4f02f8c91ffc5,0xdf19f68e0dfd40df,0x8e0df1cc662f1470,0xf19f30f70f34f72f,0x4f19f01f68d1470d,0xf470df8e0df192f2,0xf40df6470df19fa2,0x37f85f64c7b77f7b,0xc65b628f640df65b,0x26f0dad9d044f7b4,0xdfa0f7bcc60640df,0x40df631f33f7b640,0x1f07b55fcaf6cafd,0xb0f7b01f60cafeba,0xdff40df64f07bcaf,0xffc89f69f36f0211,0x4f1980dfbaf08fc0,0x01017c74f5c44f66,0xf211df184f46fbaf,0x0980dfbaf59f980d,0x666f36f0840dfa4f,0xfb6fa6fc2f06095f,0xfc20df40fb1f201d,0x0570df05fd2f440d,0xca4f40fb1f26fd1f,0x0fe2f0440df1d5db,0xf201df9f2f440df3,0x70df440dfc1f570d,0xf1111dfbaf64f065,0x0df2bf04d16bf0b4,0xf64f0c4f6f40df07,0x01f40df070df6d96,0xf7f070df062f1e1f,0xdf03ff40df111df1,0x0df00f6cf40df070,0xf16f6c6fb4f76fb2,0xf4c56fdb0dfb2f94,0xfc20df440df40fb1,0xfd6f96f4ce7f860d,0x6fdb0df74fad9d41,0xfb1f00f6cf6f23fe,0xb0df860dfc20df40,0x0dfa1f72f13fd4fd,0xfdb0df860dff1fc2,0x60dfc20dfd0f860d,0x11fbd65f15fb4f18,0x18fd4fd40df1636f,0x6f0df260dfe2f80f,0x60df6d40df19f8d1,0xdf68d107f66f0df2,0xf0dfd40df151f260,0x6f6f0df260df79f6,0x45f6f7f21f3d4bf8,0xf25ff1f77f84f46f,0x43f77f890dff2f52,0x7f890df54f90f35f,0xf92f24f27f7b51f7,0xafc4f622f890df77,0xd1f10f41fd6f47bb,0xb7f47f645fa60df6,0x38f7b67b5bfa60df,0xa0f38f03f7ba60df,0x3fd0fc7f61f4c59f,0xf75f4c77fc1f20f5,0xb0fa2f63f79fb31d,0xc31df48f4c22f77f,0xf0ff6f23fe6f077f,0x0dfa4f440dfa4f2d,0xfc0617f34f18f084,0xff01df925f840df6,0xdb20dff0f53f480d,0x840df480df840df2,0x7d13f0e1f7b480df,0x0df07f65bd7f6f4f,0xf7be90df4c627fe9,0xbfe90df65b619f63,5983335]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 14 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Jb,Jc,Jd,Ja,Jg,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 14) (nx := stop_x_9) (decHints stop_P 21 [0xc77f70ffd1deb80f,0x77f890df0d04f6c7,0x890df5d4dfc00fbc,470450829183]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 15628142642345410798
def wit : Circuit := ⟨[⟨.or, [0,1]⟩,⟨.and, [0,3]⟩,⟨.and, [1,4]⟩,⟨.or, [8,3]⟩,⟨.not, [0]⟩,⟨.or, [10,8]⟩,⟨.and, [2,5]⟩,⟨.or, [7,12]⟩,⟨.and, [11,13]⟩,⟨.not, [9]⟩,⟨.or, [14,15]⟩,⟨.or, [6,3]⟩,⟨.and, [16,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 10) (p2 := 46) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_132927__k13

theorem PEqualNP.Outside.V_meta_132927__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15628142642345410798 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15628142642345410798 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132927__k13.upper, PEqualNP.Outside.V_meta_132927__k13.lower⟩
