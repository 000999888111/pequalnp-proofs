import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128012__k12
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

def w0 : Nat := 0xaa000000aa

def w1 : Nat := 0xfc000000fc

def w2 : Nat := 0x20200000202

def w3 : Nat := 0xa0a00000a0a

def w4 : Nat := 0xfaa00000faa

def w5 : Nat := 0x222200002222

def w6 : Nat := 0x33aa000033aa

def w7 : Nat := 0xa8a80000a8a8

def w8 : Nat := 0xaaaa0000aaaa

def w9 : Nat := 0xeeee0000eeee

def w10 : Nat := 0xfafa0000fafa

def w11 : Nat := 0xfcfc0000fcfc

def w12 : Nat := 0xfefe0000fefe

def w13 : Nat := 0xff000000ff00

def w14 : Nat := 0xffaa0000ffaa

def w15 : Nat := 0xffcc0000ffcc

def w16 : Nat := 0xfff00000fff0

def w17 : Nat := 0xfffc0000fffc

def w18 : Nat := 0x2000200020002

def w19 : Nat := 0xa000a000a000a

def w20 : Nat := 0x22002200220022

def w21 : Nat := 0xa800a800a800a8

def w22 : Nat := 0xaa00aa00aa00aa

def w23 : Nat := 0xaaffaa00aaffaa

def w24 : Nat := 0xee00ee00ee00ee

def w25 : Nat := 0xfa00fa00fa00fa

def w26 : Nat := 0xfc00fc00fc00fc

def w27 : Nat := 0xfe00fe00fe00fe

def w28 : Nat := 0xff00aa00ff00aa

def w29 : Nat := 0xff00cc00ff00cc

def w30 : Nat := 0xff00f000ff00f0

def w31 : Nat := 0xff00fc00ff00fc

def w32 : Nat := 0x202020202020202

def w33 : Nat := 0x2aa02aa02aa02aa

def w34 : Nat := 0x300030003000300

def w35 : Nat := 0x302030203020302

def w36 : Nat := 0x303020203030202

def w37 : Nat := 0x303030003030300

def w38 : Nat := 0x3aa03aa03aa03aa

def w39 : Nat := 0x3fc03fc03fc03fc

def w40 : Nat := 0x80a080a080a080a

def w41 : Nat := 0xa000a000a000a00

def w42 : Nat := 0xa080a080a080a08

def w43 : Nat := 0xa0a000a0a0a000a

def w44 : Nat := 0xa0a08080a0a0808

def w45 : Nat := 0xa0a0a000a0a0a00

def w46 : Nat := 0xa0a0a0a0a0a0a0a

def w47 : Nat := 0xa0aff0a0a0aff0a

def w48 : Nat := 0xc0c0e0e0c0c0e0e

def w49 : Nat := 0xc0c0f0c0c0c0f0c

def w50 : Nat := 0xc0e0c0e0c0e0c0e

def w51 : Nat := 0xd0c0d0c0d0c0d0c

def w52 : Nat := 0xe0c0e0c0e0c0e0c

def w53 : Nat := 0xe0e0e0e0e0e0e0e

def w54 : Nat := 0xf000f000f000f00

def w55 : Nat := 0xf000f0a0f000f0a

def w56 : Nat := 0xf00afaa0f00afaa

def w57 : Nat := 0xf020f020f020f02

def w58 : Nat := 0xf0a0f0a0f0a0f0a

def w59 : Nat := 0xf0c0f0c0f0c0f0c

def w60 : Nat := 0xf0f000a0f0f000a

def w61 : Nat := 0xf0f02020f0f0202

def w62 : Nat := 0xf0f03000f0f0300

def w63 : Nat := 0xf0f05000f0f0500

def w64 : Nat := 0xf0f0a000f0f0a00

def w65 : Nat := 0xf0f0a0a0f0f0a0a

def w66 : Nat := 0xf0f0c0c0f0f0c0c

def w67 : Nat := 0xf0f0f000f0f0f00

def w68 : Nat := 0xf0f0f0c0f0f0f0c

def w69 : Nat := 0xfaa0faa0faa0faa

def w70 : Nat := 0x2022202220222022

def w71 : Nat := 0x2200220022002200

def w72 : Nat := 0x2220222022202220

def w73 : Nat := 0x2222002222220022

def w74 : Nat := 0x2222202022222020

def w75 : Nat := 0x2222220022222200

def w76 : Nat := 0x2222222222222222

def w77 : Nat := 0x2222ff222222ff22

def w78 : Nat := 0x2f222f222f222f22

def w79 : Nat := 0x3030301030303010

def w80 : Nat := 0x3030303030303030

def w81 : Nat := 0x3030303230303032

def w82 : Nat := 0x303030ba303030ba

def w83 : Nat := 0x3030323230303232

def w84 : Nat := 0x3030333030303330

def w85 : Nat := 0x3032303230323032

def w86 : Nat := 0x3130313031303130

def w87 : Nat := 0x3230323032303230

def w88 : Nat := 0x3232323232323232

def w89 : Nat := 0x3300330033003300

def w90 : Nat := 0x3300332233003322

def w91 : Nat := 0x3300bbaa3300bbaa

def w92 : Nat := 0x3302330233023302

def w93 : Nat := 0x3322332233223322

def w94 : Nat := 0x3330333033303330

def w95 : Nat := 0x3333000033330000

def w96 : Nat := 0x3333002233330022

def w97 : Nat := 0x3333020233330202

def w98 : Nat := 0x3333030033330300

def w99 : Nat := 0x3333101033331010

def w100 : Nat := 0x3333110033331100

def w101 : Nat := 0x3333220033332200

def w102 : Nat := 0x3333222233332222

def w103 : Nat := 0x3333300033333000

def w104 : Nat := 0x3333303033333030

def w105 : Nat := 0x3333330033333300

def w106 : Nat := 0x3333333033333330

def w107 : Nat := 0x33aa33aa33aa33aa

def w108 : Nat := 0x3b0a3b0a3b0a3b0a

def w109 : Nat := 0x5454545454545454

def w110 : Nat := 0x5476547654765476

def w111 : Nat := 0x54fc54fc54fc54fc

def w112 : Nat := 0x5500550055005500

def w113 : Nat := 0x5544554455445544

def w114 : Nat := 0x5550555055505550

def w115 : Nat := 0x5555444455554444

def w116 : Nat := 0x5555505055555050

def w117 : Nat := 0x5555550055555500

def w118 : Nat := 0x55fc55fc55fc55fc

def w119 : Nat := 0x55ff44cc55ff44cc

def w120 : Nat := 0x55ff50f055ff50f0

def w121 : Nat := 0x5656565656565656

def w122 : Nat := 0x8888888888888888

def w123 : Nat := 0x888888aa888888aa

def w124 : Nat := 0x88888a8a88888a8a

def w125 : Nat := 0x8888aa888888aa88

def w126 : Nat := 0x8888aaaa8888aaaa

def w127 : Nat := 0x888a888a888a888a

def w128 : Nat := 0x88aa88aa88aa88aa

def w129 : Nat := 0x8a888a888a888a88

def w130 : Nat := 0x8a8a8a8a8a8a8a8a

def w131 : Nat := 0xa0a0a0aaa0a0a0aa

def w132 : Nat := 0xa0a0a2a2a0a0a2a2

def w133 : Nat := 0xa0a0aaa0a0a0aaa0

def w134 : Nat := 0xa0a2a0a2a0a2a0a2

def w135 : Nat := 0xa0aaa0aaa0aaa0aa

def w136 : Nat := 0xa2a0a2a0a2a0a2a0

def w137 : Nat := 0xa8a8a8a8a8a8a8a8

def w138 : Nat := 0xa8a8a8aaa8a8a8aa

def w139 : Nat := 0xa8aaa8aaa8aaa8aa

def w140 : Nat := 0xa8fca8fca8fca8fc

def w141 : Nat := 0xaa00aa00aa00aa00

def w142 : Nat := 0xaa00aa0aaa00aa0a

def w143 : Nat := 0xaa00aa22aa00aa22

def w144 : Nat := 0xaa00af00aa00af00

def w145 : Nat := 0xaa00bb00aa00bb00

def w146 : Nat := 0xaa02aa02aa02aa02

def w147 : Nat := 0xaa88aa88aa88aa88

def w148 : Nat := 0xaaa0aaa0aaa0aaa0

def w149 : Nat := 0xaaa8aaa8aaa8aaa8

def w150 : Nat := 0xaaaa000aaaaa000a

def w151 : Nat := 0xaaaa0022aaaa0022

def w152 : Nat := 0xaaaa00aaaaaa00aa

def w153 : Nat := 0xaaaa0202aaaa0202

def w154 : Nat := 0xaaaa0a00aaaa0a00

def w155 : Nat := 0xaaaa2200aaaa2200

def w156 : Nat := 0xaaaa8888aaaa8888

def w157 : Nat := 0xaaaaa0a0aaaaa0a0

def w158 : Nat := 0xaaaaa8a8aaaaa8a8

def w159 : Nat := 0xaaaaaa00aaaaaa00

def w160 : Nat := 0xaaaaaa02aaaaaa02

def w161 : Nat := 0xaaaaaa88aaaaaa88

def w162 : Nat := 0xaaaaaaa0aaaaaaa0

def w163 : Nat := 0xaaaaaaaaaaaaaaaa

def w164 : Nat := 0xaaff88ccaaff88cc

def w165 : Nat := 0xaaffa0f0aaffa0f0

def w166 : Nat := 0xab00ab00ab00ab00

def w167 : Nat := 0xab88ab88ab88ab88

def w168 : Nat := 0xabaaabaaabaaabaa

def w169 : Nat := 0xc8fac8fac8fac8fa

def w170 : Nat := 0xcccccccccccccccc

def w171 : Nat := 0xcccccceeccccccee

def w172 : Nat := 0xcccccececccccece

def w173 : Nat := 0xcccceeeecccceeee

def w174 : Nat := 0xccccfefeccccfefe

def w175 : Nat := 0xccccffccccccffcc

def w176 : Nat := 0xccccffeeccccffee

def w177 : Nat := 0xccccfffcccccfffc

def w178 : Nat := 0xccceccceccceccce

def w179 : Nat := 0xcceecceecceeccee

def w180 : Nat := 0xccfeccfeccfeccfe

def w181 : Nat := 0xccff88aaccff88aa

def w182 : Nat := 0xccffc0f0ccffc0f0

def w183 : Nat := 0xccffcceeccffccee

def w184 : Nat := 0xccffccfcccffccfc

def w185 : Nat := 0xcececccecececcce

def w186 : Nat := 0xcececececececece

def w187 : Nat := 0xcfcccfcccfcccfcc

def w188 : Nat := 0xcfcecfcecfcecfce

def w189 : Nat := 0xcfcfcececfcfcece

def w190 : Nat := 0xcfcfcfcccfcfcfcc

def w191 : Nat := 0xdcdcdcdcdcdcdcdc

def w192 : Nat := 0xdd00dd00dd00dd00

def w193 : Nat := 0xdd22dd22dd22dd22

def w194 : Nat := 0xddccddccddccddcc

def w195 : Nat := 0xddd0ddd0ddd0ddd0

def w196 : Nat := 0xddddd0d0ddddd0d0

def w197 : Nat := 0xdddddd00dddddd00

def w198 : Nat := 0xe0eee0eee0eee0ee

def w199 : Nat := 0xeceeeceeeceeecee

def w200 : Nat := 0xeecceecceecceecc

def w201 : Nat := 0xeee0eee0eee0eee0

def w202 : Nat := 0xeeeceeeceeeceeec

def w203 : Nat := 0xeeee00eeeeee00ee

def w204 : Nat := 0xeeeecceeeeeeccee

def w205 : Nat := 0xeeeee0e0eeeee0e0

def w206 : Nat := 0xeeeeececeeeeecec

def w207 : Nat := 0xeeeeee00eeeeee00

def w208 : Nat := 0xeeeeeecceeeeeecc

def w209 : Nat := 0xeeeeeeeeeeeeeeee

def w210 : Nat := 0xf0f0f0f0f0f0f0f0

def w211 : Nat := 0xf0f0f0faf0f0f0fa

def w212 : Nat := 0xf0f0f2f2f0f0f2f2

def w213 : Nat := 0xf0f0fafaf0f0fafa

def w214 : Nat := 0xf0f0fefef0f0fefe

def w215 : Nat := 0xf0f0fff0f0f0fff0

def w216 : Nat := 0xf0f0fffaf0f0fffa

def w217 : Nat := 0xf0f0fffcf0f0fffc

def w218 : Nat := 0xf0f2f0f2f0f2f0f2

def w219 : Nat := 0xf0faf0faf0faf0fa

def w220 : Nat := 0xf0fef0fef0fef0fe

def w221 : Nat := 0xf0ffa0aaf0ffa0aa

def w222 : Nat := 0xf0ffc0ccf0ffc0cc

def w223 : Nat := 0xf0fff0faf0fff0fa

def w224 : Nat := 0xf0fff0fcf0fff0fc

def w225 : Nat := 0xf2f2f2f2f2f2f2f2

def w226 : Nat := 0xf3f0f3f0f3f0f3f0

def w227 : Nat := 0xf3f2f3f2f3f2f3f2

def w228 : Nat := 0xf3f3f2f2f3f3f2f2

def w229 : Nat := 0xf3f3f3f0f3f3f3f0

def w230 : Nat := 0xf500f500f500f500

def w231 : Nat := 0xf50af50af50af50a

def w232 : Nat := 0xf5c4f5c4f5c4f5c4

def w233 : Nat := 0xf5f0f5f0f5f0f5f0

def w234 : Nat := 0xf5f5c4c4f5f5c4c4

def w235 : Nat := 0xf5f5f500f5f5f500

def w236 : Nat := 0xf8f8f8faf8f8f8fa

def w237 : Nat := 0xf8faf8faf8faf8fa

def w238 : Nat := 0xfac8fac8fac8fac8

def w239 : Nat := 0xfaf0faf0faf0faf0

def w240 : Nat := 0xfaf8faf8faf8faf8

def w241 : Nat := 0xfafa00fafafa00fa

def w242 : Nat := 0xfafac8c8fafac8c8

def w243 : Nat := 0xfafaf0fafafaf0fa

def w244 : Nat := 0xfafaf8f8fafaf8f8

def w245 : Nat := 0xfafafa00fafafa00

def w246 : Nat := 0xfafafaf0fafafaf0

def w247 : Nat := 0xfafafafafafafafa

def w248 : Nat := 0xfc00fc00fc00fc00

def w249 : Nat := 0xfc54fc54fc54fc54

def w250 : Nat := 0xfca8fca8fca8fca8

def w251 : Nat := 0xfcccfcccfcccfccc

def w252 : Nat := 0xfcfc00fcfcfc00fc

def w253 : Nat := 0xfcfc5454fcfc5454

def w254 : Nat := 0xfcfca8a8fcfca8a8

def w255 : Nat := 0xfcfcfc00fcfcfc00

def w256 : Nat := 0xfcfcfc54fcfcfc54

def w257 : Nat := 0xfcfcfcfcfcfcfcfc

def w258 : Nat := 0xfcfcfcfefcfcfcfe

def w259 : Nat := 0xfcfcfefefcfcfefe

def w260 : Nat := 0xfcfcfffcfcfcfffc

def w261 : Nat := 0xfcfefcfefcfefcfe

def w262 : Nat := 0xfd00fd00fd00fd00

def w263 : Nat := 0xfdfcfdfcfdfcfdfc

def w264 : Nat := 0xfe22fe22fe22fe22

def w265 : Nat := 0xfefcfefcfefcfefc

def w266 : Nat := 0xfefefefefefefefe

def w267 : Nat := 0xff005500ff005500

def w268 : Nat := 0xff00cc00ff00cc00

def w269 : Nat := 0xff00f000ff00f000

def w270 : Nat := 0xff00ff00ff00ff00

def w271 : Nat := 0xff00ff02ff00ff02

def w272 : Nat := 0xff00ffaaff00ffaa

def w273 : Nat := 0xff00fffcff00fffc

def w274 : Nat := 0xff02ff02ff02ff02

def w275 : Nat := 0xff03ff02ff03ff02

def w276 : Nat := 0xff0aff0aff0aff0a

def w277 : Nat := 0xff22ff22ff22ff22

def w278 : Nat := 0xff54ff54ff54ff54

def w279 : Nat := 0xff55cc44ff55cc44

def w280 : Nat := 0xff55f050ff55f050

def w281 : Nat := 0xff55ff44ff55ff44

def w282 : Nat := 0xff55ff50ff55ff50

def w283 : Nat := 0xffa8ffa8ffa8ffa8

def w284 : Nat := 0xffaacc88ffaacc88

def w285 : Nat := 0xffaaf0a0ffaaf0a0

def w286 : Nat := 0xffaaffaaffaaffaa

def w287 : Nat := 0xffcc5544ffcc5544

def w288 : Nat := 0xffccaa88ffccaa88

def w289 : Nat := 0xffccf0c0ffccf0c0

def w290 : Nat := 0xffccffccffccffcc

def w291 : Nat := 0xfff05550fff05550

def w292 : Nat := 0xfff0aaa0fff0aaa0

def w293 : Nat := 0xfff0ccc0fff0ccc0

def w294 : Nat := 0xfff0fff0fff0fff0

def w295 : Nat := 0xfffcfffcfffcfffc

def w296 : Nat := 0xffff0000ffff0000

def w297 : Nat := 0xffff00aaffff00aa

def w298 : Nat := 0xffff00fcffff00fc

def w299 : Nat := 0xffff0202ffff0202

def w300 : Nat := 0xffff0300ffff0300

def w301 : Nat := 0xffff0a0affff0a0a

def w302 : Nat := 0xffff0f00ffff0f00

def w303 : Nat := 0xffff2222ffff2222

def w304 : Nat := 0xffff3300ffff3300

def w305 : Nat := 0xffff5454ffff5454

def w306 : Nat := 0xffff5500ffff5500

def w307 : Nat := 0xffffa8a8ffffa8a8

def w308 : Nat := 0xffffaa00ffffaa00

def w309 : Nat := 0xffffaaaaffffaaaa

def w310 : Nat := 0xffffccccffffcccc

def w311 : Nat := 0xfffff0f0fffff0f0

def w312 : Nat := 0xfffffc00fffffc00

def w313 : Nat := 0xfffffc54fffffc54

def w314 : Nat := 0xfffffcfcfffffcfc

def w315 : Nat := 0xffffff00ffffff00

def w316 : Nat := 0xffffffccffffffcc

def w317 : Nat := 0xfffffff0fffffff0

def w318 : Nat := 0xfffffffcfffffffc

def w319 : Nat := 0xffffffff00000000

def n17_T : Nat := 0xd8d8d8d8d8d8d8d8
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[3,4,6,7],[0,1,2,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [8,16,64,0x80]
def n17_QM : List Nat := [1,2,4,32]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 15 4 4 16 0x1111 0xffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d2_0 : List (List Nat) := [[w163,w170,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2_0 : LevelN true n17_T 2 n17_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n17_cfg (LevelN_nil true n17_T 1) rfl rfl (by decide +kernel)
def n17_d2 : List (List Nat) := n17_d2_0
theorem n17_l2 : LevelN true n17_T 2 n17_d2 := n17_l2_0
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 1 = n17_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 3 :=
  lowSearch n17_B n17_l2 (by decide +kernel)

def n21_T : Nat := 0xfbe0fbe0fbe0fbe0
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n21_B n17_B n17_L (by decide +kernel)
def n21_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[5,6,7,8,9,11,12,13,14,15],[0,1,2,3,4,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [32,64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def n21_QM : List Nat := [1,2,4,8,16,0x400]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d4_0 : List (List Nat) := [[w163,w170,w210,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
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

def n40_T : Nat := 0xb8b8b8b8b8b8b8b8
def n40_R : List Nat := [0,1,2]
def n40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := []
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by simp [n40_Z]
def n40_C : List (Nat × List (Nat × Nat × Nat)) := []
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[3,4,5,7],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [8,16,32,0x80]
def n40_QM : List Nat := [1,2,4,64]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 0 0 15 4 4 16 0x1111 0xffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d2_0 : List (List Nat) := [[w163,w170,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2_0 : LevelN true n40_T 2 n40_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n40_cfg (LevelN_nil true n40_T 1) rfl rfl (by decide +kernel)
def n40_d2 : List (List Nat) := n40_d2_0
theorem n40_l2 : LevelN true n40_T 2 n40_d2 := n40_l2_0
def n40_x2 := toC16 n40_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len2 : 1 = n40_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 3 :=
  lowSearch n40_B n40_l2 (by decide +kernel)

def n41_T : Nat := 0x7e7e7e7e7e7e7e7e
def n41_R : List Nat := [0,1,2]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,16,32,64]
def n41_QM : List Nat := [1,0x80]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 3 6 2 4 0x555 0xfff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d2_0 : List (List Nat) := [[w122,w209,w210],[w163,w170,w225],[w130,w170,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2_0 : LevelN true n41_T 2 n41_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n41_cfg (LevelN_nil true n41_T 1) rfl rfl (by decide +kernel)
def n41_d2 : List (List Nat) := n41_d2_0
theorem n41_l2 : LevelN true n41_T 2 n41_d2 := n41_l2_0
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 3 = n41_d2.length := by decide +kernel
def n41_d3_0 : List (List Nat) := [[w122,w163,w170,w210],[w163,w170,w209,w210],[w46,w163,w170,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 3) (nx := n41_x2) (hintWords 16 16 [0xb400]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 3 = n41_d3.length := by decide +kernel
def n41_d4_0 : List (List Nat) := [[w163,w170,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 :=
  levelStep_fast (nl := 3) (nx := n41_x3) (hintWords 32 12 [0x8a1497088359420]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4 : List (List Nat) := n41_d4_0
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := n41_l4_0
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 1 = n41_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 5 :=
  lowSearch n41_B n41_l4 (by decide +kernel)

def n43_T : Nat := 0x4c7e4c7e4c7e4c7e
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xff,5,[0,1,2],false) :=
  mkSlice (w := 0) n43_B n41_B n41_L (by decide +kernel)
def n43_Z : List SliceD := [(0xff,5,[0,1,2],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n43_s0
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[1,2,3,4,5,6,10,11,14],[0,7,8,9,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,4,8,16,32,64,0x400,0x800,0x4000]
def n43_QM : List Nat := [1,0x80,0x100,0x200,0x1000,0x2000,0x8000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 13 13 127 9 7 128 0x102040810204081 0x7fffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d5_0 : List (List Nat) := [[w163,w170,w210,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5_0 : LevelN true n43_T 5 n43_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xcba9000087654321,0]) n43_cfg (LevelN_nil true n43_T 4) rfl rfl (by decide +kernel)
def n43_d5 : List (List Nat) := n43_d5_0
theorem n43_l5 : LevelN true n43_T 5 n43_d5 := n43_l5_0
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 1 = n43_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 6 :=
  lowSearch n43_B n43_l5 (by decide +kernel)

def n44_T : Nat := 0x4e4e4e4e4e4e4e4e
def n44_R : List Nat := [0,1,2]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,2,3,6],[0,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,8,64]
def n44_QM : List Nat := [1,16,32,0x80]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 0 15 4 4 16 0x1111 0xffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d2_0 : List (List Nat) := [[w163,w170,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l2_0 : LevelN true n44_T 2 n44_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n44_cfg (LevelN_nil true n44_T 1) rfl rfl (by decide +kernel)
def n44_d2 : List (List Nat) := n44_d2_0
theorem n44_l2 : LevelN true n44_T 2 n44_d2 := n44_l2_0
def n44_x2 := toC16 n44_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len2 : 1 = n44_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 3 :=
  lowSearch n44_B n44_l2 (by decide +kernel)

def n45_T : Nat := 0x447e447e447e447e
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xff,5,[0,1,2],false) :=
  mkSlice (w := 0) n45_B n41_B n41_L (by decide +kernel)
def n45_Z : List SliceD := [(0xff,5,[0,1,2],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n45_s0
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[1,2,3,4,5,6,10,14],[0,7,8,9,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,4,8,16,32,64,0x400,0x4000]
def n45_QM : List Nat := [1,0x80,0x100,0x200,0x800,0x1000,0x2000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 13 13 255 8 8 256 0x101010101010101 0xffffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d5_0 : List (List Nat) := [[w163,w170,w210,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_0 : LevelN true n45_T 5 n45_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xcba9000087654321,0]) n45_cfg (LevelN_nil true n45_T 4) rfl rfl (by decide +kernel)
def n45_d5 : List (List Nat) := n45_d5_0
theorem n45_l5 : LevelN true n45_T 5 n45_d5 := n45_l5_0
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 1 = n45_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 6 :=
  lowSearch n45_B n45_l5 (by decide +kernel)

def n48_T : Nat := 0x7474747474747474
def n48_R : List Nat := [0,1,2]
def n48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
def n48_Z : List SliceD := []
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by simp [n48_Z]
def n48_C : List (Nat × List (Nat × Nat × Nat)) := []
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[2,4,5,6],[0,1,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [4,16,32,64]
def n48_QM : List Nat := [1,2,8,0x80]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 0 0 15 4 4 16 0x1111 0xffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d2_0 : List (List Nat) := [[w163,w170,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l2_0 : LevelN true n48_T 2 n48_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n48_cfg (LevelN_nil true n48_T 1) rfl rfl (by decide +kernel)
def n48_d2 : List (List Nat) := n48_d2_0
theorem n48_l2 : LevelN true n48_T 2 n48_d2 := n48_l2_0
def n48_x2 := toC16 n48_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len2 : 1 = n48_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 3 :=
  lowSearch n48_B n48_l2 (by decide +kernel)

def n49_T : Nat := 0x74fe74fe74fe74fe
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n49_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n49_B n48_B n48_L (by decide +kernel)
def n49_Z : List SliceD := [(0xf0f,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n49_s0
  · exact n49_s1
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[[]],[1,2,3,4,5,6,7,10,12,13,14],[0,8,9,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,4,8,16,32,64,0x80,0x400,0x1000,0x2000,0x4000]
def n49_QM : List Nat := [1,0x100,0x200,0x800,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d3_0 : List (List Nat) := [[w141,w163,w170,w210],[w163,w170,w257,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3_0 : LevelN true n49_T 3 n49_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
def n49_d3 : List (List Nat) := n49_d3_0
theorem n49_l3 : LevelN true n49_T 3 n49_d3 := n49_l3_0
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 2 = n49_d3.length := by decide +kernel
def n49_d4_0 : List (List Nat) := [[w163,w170,w210,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 2) (nx := n49_x3) (hintWords 4 32 [0x72]) n49_cfg n49_l3 n49_len3 rfl (by decide +kernel)
def n49_d4 : List (List Nat) := n49_d4_0
theorem n49_l4 : LevelN true n49_T 4 n49_d4 := n49_l4_0
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 1 = n49_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 5 :=
  lowSearch n49_B n49_l4 (by decide +kernel)

def n51_T : Nat := 0xaba8aba8aba8aba8
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n51_B n40_B n40_L (by decide +kernel)
def n51_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[3,5,7,8,9,11,13,15],[0,1,2,4,6,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [8,32,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n51_QM : List Nat := [1,2,4,16,64,0x400,0x1000,0x4000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d3_0 : List (List Nat) := [[w163,w170,w210,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3_0 : LevelN true n51_T 3 n51_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_d3 : List (List Nat) := n51_d3_0
theorem n51_l3 : LevelN true n51_T 3 n51_d3 := n51_l3_0
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 1 = n51_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 4 :=
  lowSearch n51_B n51_l3 (by decide +kernel)

def n52_T : Nat := 0x57fe57fe57fe57fe
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n52_B n41_B n41_L (by decide +kernel)
def n52_Z : List SliceD := [(0x3333,5,[0,2,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n52_s0
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[1,2,3,4,5,6,7,8,9,10,12,14],[0,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x1000,0x4000]
def n52_QM : List Nat := [1,0x800,0x2000,0x8000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 13 13 15 12 4 16 0x111111111111 0xffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d5_0 : List (List Nat) := [[w163,w170,w210,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5_0 : LevelN true n52_T 5 n52_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x876543210000,0xcba9000000000]) n52_cfg (LevelN_nil true n52_T 4) rfl rfl (by decide +kernel)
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

def n53_T : Nat := 0x5474547454745474
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
def n53_Z : List SliceD := []
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by simp [n53_Z]
def n53_C : List (Nat × List (Nat × Nat × Nat)) := []
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[2,4,5,6,10,12,14],[0,1,3,7,8,9,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [4,16,32,64,0x400,0x1000,0x4000]
def n53_QM : List Nat := [1,2,8,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d3_0 : List (List Nat) := [[w163,w170,w210,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l3_0 : LevelN true n53_T 3 n53_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n53_cfg (LevelN_nil true n53_T 2) rfl rfl (by decide +kernel)
def n53_d3 : List (List Nat) := n53_d3_0
theorem n53_l3 : LevelN true n53_T 3 n53_d3 := n53_l3_0
def n53_x3 := toC16 n53_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len3 : 1 = n53_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 4 :=
  lowSearch n53_B n53_l3 (by decide +kernel)

def n54_T : Nat := 0x547457fe547457fe
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xaaaaaaaa,5,[1,2,3,4],true) :=
  mkSlice (w := 1) n54_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n54_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n54_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n54_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s4 : SliceProp true n54_R n54_T (0xff00ff00,4,[0,1,2,4],true) :=
  mkSlice (w := 8) n54_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s5 : SliceProp true n54_R n54_T (0xffff,6,[0,1,2,3],false) :=
  mkSlice (w := 0) n54_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s6 : SliceProp true n54_R n54_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n54_B n53_B n53_L (by decide +kernel)
def n54_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],true),(0x33333333,6,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],true),(0xffff,6,[0,1,2,3],false),(0xffff0000,4,[0,1,2,3],false)]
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
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(1,[(0,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(1,[(0,0,3)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(1,[(3,0,3)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(3,1,3)]),(1,[(0,2,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(1,[(3,2,3)]),(2,[]),(3,[]),(0,[]),(2,[(2,0,2)]),(5,[]),(5,[(2,0,3)]),(2,[(1,0,1)]),(5,[(1,0,1)]),(4,[]),(6,[]),(2,[(2,0,2),(1,1,4)]),(5,[(2,0,3),(1,1,4)]),(2,[(2,0,1)]),(1,[(2,0,1),(2,2,4)]),(1,[(2,0,1),(1,2,4)]),(0,[(1,0,1)]),(4,[(1,1,2)]),(2,[(2,0,1),(1,2,4)]),(2,[(0,1,2)]),(2,[(2,1,2)]),(5,[(1,1,2)]),(5,[(2,0,1)]),(5,[(2,0,1),(1,1,2)]),(5,[(1,1,2),(2,0,1)]),(2,[(0,0,1)]),(5,[(1,1,2),(1,0,4)]),(1,[(3,0,3),(1,2,4)]),(1,[(0,0,1),(1,3,4)]),(1,[(3,0,3),(2,2,4)]),(5,[(3,0,3),(1,1,4)]),(3,[(1,0,2)]),(2,[(3,0,2)]),(2,[(0,0,2)]),(5,[(1,0,2)]),(3,[(1,1,2)]),(5,[(1,0,2),(1,1,2)]),(1,[(2,1,2),(1,0,4)]),(0,[(3,0,1)]),(2,[(1,0,2)]),(2,[(2,0,3)]),(2,[(1,0,3)]),(5,[(2,0,3),(1,2,4)]),(2,[(0,0,3),(1,1,4)]),(3,[(2,0,2)]),(2,[(2,2,3)]),(5,[(2,0,2)]),(2,[(3,0,3)]),(5,[(1,1,2),(2,0,4)]),(2,[(0,0,3)]),(2,[(1,2,3)]),(1,[(2,1,2),(2,0,4)]),(5,[(2,0,2),(1,1,2)]),(2,[(0,0,3),(1,2,4)]),(2,[(0,0,3),(2,2,4)]),(5,[(3,0,3),(1,2,4)]),(5,[(0,0,3)]),(5,[(1,1,2),(0,0,3)]),(1,[(3,1,3),(1,2,4)]),(5,[(3,0,3)]),(3,[(2,0,3)]),(1,[(3,0,1),(2,2,4)]),(5,[(0,0,3),(1,1,2)]),(3,[(3,1,2)]),(5,[(3,1,2)]),(2,[(3,0,3),(2,2,4)]),(5,[(1,0,3)]),(1,[(3,1,2),(1,0,4)]),(2,[(1,0,2),(3,3,4)]),(5,[(1,1,2),(1,0,3)]),(1,[(1,0,2),(3,3,4)]),(5,[(1,0,3),(1,1,2)]),(1,[(1,0,2),(0,3,4)]),(1,[(3,1,3),(2,2,4)]),(1,[(3,1,2),(2,0,4)]),(5,[(2,0,3),(1,1,2)]),(2,[(2,0,2),(2,1,4)]),(1,[(3,0,1),(1,2,4)]),(1,[(1,0,2),(0,0,2)]),(2,[(3,0,3),(1,2,4)]),(5,[(1,0,3),(0,0,3)]),(5,[(1,1,2),(3,0,3)]),(5,[(3,0,3),(1,1,2)]),(1,[(3,1,3),(1,0,4)]),(1,[(3,1,3),(2,0,4)]),(1,[(3,0,1),(1,3,4)]),(5,[(1,1,2),(0,0,4)]),(5,[(1,1,2),(3,0,4)]),(1,[(3,2,3),(2,0,4)]),(2,[(2,0,3),(2,2,3)]),(2,[(2,0,1),(2,2,4)]),(2,[(3,0,1),(1,2,4)]),(2,[(3,0,1),(2,2,4)]),(2,[(3,0,1),(1,3,4)]),(2,[(3,0,1)]),(2,[(1,1,2)]),(5,[(1,1,2),(1,1,3)]),(5,[(1,1,2),(1,2,3)]),(5,[(1,1,2),(1,3,4)]),(5,[(1,1,2),(3,2,3)]),(5,[(1,1,2),(2,3,4)]),(5,[(3,2,3),(1,1,2)]),(5,[(3,1,2),(1,1,2)]),(1,[(0,1,2),(1,3,4)]),(2,[(0,1,2),(1,3,4)]),(2,[(3,1,2)]),(2,[(3,1,2),(1,0,4)]),(2,[(3,1,2),(2,0,4)]),(2,[(1,1,3)]),(2,[(3,1,3)]),(2,[(2,1,3)]),(5,[(1,1,3),(1,1,2)]),(5,[(1,1,2),(2,1,3)]),(5,[(1,1,2),(0,3,4)]),(1,[(2,1,2),(1,3,4)]),(5,[(1,1,2),(3,3,4)]),(5,[(1,1,3)]),(5,[(2,1,3)]),(5,[(3,1,3)]),(5,[(0,1,3)]),(5,[(0,0,1)]),(5,[(2,1,2)]),(2,[(1,1,3),(1,2,3)]),(5,[(1,2,3)]),(2,[(3,2,3)]),(2,[(0,2,3)]),(5,[(3,2,3)]),(5,[(0,0,2)]),(5,[(2,2,3)]),(3,[(0,0,3)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[[]],[1,2,3,4,5,7,8,9,10,12,14,18,20,21,26,28],[0,11,13,15,16,17,19,23,24,25,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,4,8,16,32,0x80,0x100,0x200,0x400,0x1000,0x4000,0x40000,0x100000,0x200000,0x4000000,0x10000000]
def n54_QM : List Nat := [1,0x800,0x2000,0x8000,0x10000,0x20000,0x80000,0x800000,0x1000000,0x2000000,0x8000000,0x20000000,0x80000000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 154 154 8191 16 13 8192 0x8004002001000800400200100080040020010008004002001 0xffffffffffffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d3_0 : List (List Nat) := [[w110,w257,w270,w296],[w95,w163,w256,w270],[w163,w257,w290,w313],[w22,w167,w257,w296],[w8,w13,w147,w257],[w126,w166,w257,w296],[w95,w160,w257,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_0 : LevelN true n54_T 3 n54_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n54_cfg (LevelN_nil true n54_T 2) rfl rfl (by decide +kernel)
def n54_d3 : List (List Nat) := n54_d3_0
theorem n54_l3 : LevelN true n54_T 3 n54_d3 := n54_l3_0
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 7 = n54_d3.length := by decide +kernel
def n54_d4_0 : List (List Nat) := [[w76,w163,w257,w274,w296],[w76,w163,w257,w262,w296],[w137,w170,w210,w274,w296],[w163,w186,w210,w262,w296],[w163,w170,w193,w210,w296],[w141,w163,w257,w277,w296],[w137,w257,w270,w277,w296],[w109,w257,w270,w277,w296],[w163,w248,w257,w277,w296],[w20,w137,w257,w270,w296],[w20,w109,w257,w270,w296],[w13,w20,w163,w257,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 7) (nx := n54_x3) (hintWords 256 8 [0x9a]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_1 : List (List Nat) := [[w72,w163,w257,w270,w296],[w78,w163,w257,w270,w296],[w70,w163,w257,w270,w296],[w74,w163,w257,w270,w296],[w163,w196,w257,w270,w296],[w76,w137,w191,w270,w296],[w163,w257,w264,w270,w296],[w76,w163,w257,w270,w312],[w76,w149,w257,w270,w296],[w76,w139,w257,w270,w296],[w76,w158,w257,w270,w296],[w75,w163,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_1 : LevelN true n54_T 4 n54_d4_1 :=
  levelStep_fast (nl := 7) (nx := n54_x3) (hintWords 2 64 []) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_2 : List (List Nat) := [[w163,w197,w257,w270,w296],[w76,w159,w257,w270,w296],[w77,w163,w257,w270,w296],[w73,w163,w257,w270,w296],[w67,w141,w170,w247,w296],[w88,w137,w257,w270,w296],[w147,w247,w257,w270,w296],[w163,w238,w257,w270,w296],[w137,w186,w257,w270,w296],[w109,w186,w257,w270,w296],[w163,w170,w210,w231,w296],[w163,w178,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_2 : LevelN true n54_T 4 n54_d4_2 :=
  levelStep_fast (nl := 7) (nx := n54_x3) (hintWords 64 10 [51]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_3 : List (List Nat) := [[w163,w178,w261,w270,w296],[w163,w172,w257,w270,w296],[w46,w147,w257,w270,w296],[w163,w185,w210,w270,w296],[w163,w200,w257,w296,w315],[w163,w200,w210,w310,w315],[w87,w163,w257,w270,w296],[w163,w257,w290,w296,w308],[w101,w163,w257,w270,w296],[w94,w141,w163,w257,w296],[w118,w163,w170,w210,w296],[w111,w163,w257,w290,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_3 : LevelN true n54_T 4 n54_d4_3 :=
  levelStep_fast (nl := 7) (nx := n54_x3) (hintWords 128 9 [75]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_4 : List (List Nat) := [[w118,w163,w170,w257,w296],[w105,w141,w163,w257,w296],[w14,w137,w170,w210,w270],[w163,w188,w257,w270,w296],[w93,w137,w257,w270,w296],[w14,w137,w170,w257,w270],[w93,w163,w248,w257,w296],[w26,w93,w163,w257,w296],[w38,w163,w170,w257,w296],[w14,w163,w170,w248,w257],[w14,w26,w163,w170,w257],[w163,w176,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_4 : LevelN true n54_T 4 n54_d4_4 :=
  levelStep_fast (nl := 7) (nx := n54_x3) (hintWords 64 10 [45]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_5 : List (List Nat) := [[w14,w163,w176,w257,w270],[w80,w163,w179,w296,w315],[w13,w80,w163,w179,w296],[w85,w163,w257,w270,w296],[w163,w257,w290,w296,w297],[w96,w163,w257,w270,w296],[w163,w171,w257,w270,w296],[w80,w163,w171,w270,w296],[w163,w170,w258,w270,w296],[w163,w171,w258,w270,w296],[w79,w163,w171,w270,w296],[w81,w163,w170,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_5 : LevelN true n54_T 4 n54_d4_5 :=
  levelStep_fast (nl := 7) (nx := n54_x3) (hintWords 2 64 []) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_6 : List (List Nat) := [[w163,w170,w256,w270,w296],[w82,w163,w170,w270,w296],[w163,w210,w249,w290,w296],[w22,w94,w163,w257,w296],[w22,w163,w187,w257,w296],[w163,w249,w257,w290,w296],[w163,w170,w257,w270,w313],[w22,w137,w257,w290,w296],[w22,w109,w257,w290,w296],[w22,w105,w163,w257,w296],[w22,w163,w175,w257,w296],[w6,w22,w163,w170,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_6 : LevelN true n54_T 4 n54_d4_6 :=
  levelStep_fast (nl := 7) (nx := n54_x3) (hintWords 256 8 [0x9d9c9c9b29]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_7 : List (List Nat) := [[w4,w22,w163,w170,w210],[w26,w163,w194,w257,w296],[w86,w163,w257,w270,w296],[w100,w163,w257,w270,w296],[w163,w189,w257,w270,w296],[w102,w137,w257,w270,w296],[w147,w257,w270,w296,w309],[w163,w257,w270,w288,w296],[w163,w170,w257,w275,w296],[w137,w173,w210,w270,w296],[w137,w173,w257,w270,w296],[w109,w173,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_7 : LevelN true n54_T 4 n54_d4_7 :=
  levelStep_fast (nl := 7) (nx := n54_x3) (hintWords 32 12 [20]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_8 : List (List Nat) := [[w137,w170,w213,w270,w296],[w83,w163,w257,w270,w296],[w8,w104,w163,w257,w270],[w137,w170,w259,w270,w296],[w163,w170,w257,w271,w296],[w163,w257,w270,w287,w296],[w8,w147,w257,w270,w296],[w8,w13,w163,w257,w290],[w8,w163,w175,w257,w270],[w8,w13,w147,w170,w210],[w121,w170,w210,w270,w296],[w109,w170,w210,w274,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_8 : LevelN true n54_T 4 n54_d4_8 :=
  levelStep_fast (nl := 7) (nx := n54_x3) (hintWords 256 8 [0x9e9e9e700014]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_9 : List (List Nat) := [[w163,w257,w290,w311,w315],[w163,w257,w270,w289,w296],[w163,w210,w257,w290,w312],[w163,w210,w255,w290,w296],[w127,w163,w257,w270,w296],[w94,w163,w248,w257,w296],[w26,w94,w163,w257,w296],[w106,w163,w257,w270,w296],[w129,w163,w257,w270,w296],[w26,w163,w187,w257,w296],[w124,w163,w257,w270,w296],[w11,w104,w163,w257,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_9 : LevelN true n54_T 4 n54_d4_9 :=
  levelStep_fast (nl := 7) (nx := n54_x3) (hintWords 32 12 [0x252]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_10 : List (List Nat) := [[w104,w163,w257,w270,w315],[w39,w163,w170,w210,w296],[w26,w168,w170,w210,w296],[w163,w190,w257,w270,w296],[w138,w170,w210,w270,w296],[w84,w163,w257,w270,w296],[w137,w170,w257,w274,w296],[w121,w170,w257,w270,w296],[w147,w257,w266,w270,w296],[w163,w186,w257,w274,w296],[w163,w186,w257,w262,w296],[w109,w170,w257,w274,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_10 : LevelN true n54_T 4 n54_d4_10 :=
  levelStep_fast (nl := 7) (nx := n54_x3) (hintWords 256 8 [0x9a1414]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_11 : List (List Nat) := [[w95,w163,w257,w274,w296],[w95,w163,w257,w262,w296],[w32,w147,w257,w270,w296],[w95,w163,w257,w278,w296],[w95,w163,w166,w257,w296],[w163,w257,w270,w290,w305],[w99,w163,w257,w270,w305],[w163,w167,w257,w270,w296],[w147,w163,w257,w296,w315],[w13,w147,w163,w257,w296],[w33,w163,w257,w290,w296],[w163,w257,w290,w296,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_11 : LevelN true n54_T 4 n54_d4_11 :=
  levelStep_fast (nl := 7) (nx := n54_x3) (hintWords 256 8 [0x9e9d9f294b]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_12 : List (List Nat) := [[w163,w257,w290,w312],[w146,w163,w257,w290,w296],[w163,w257,w290,w296,w298],[w163,w257,w290,w314,w315],[w159,w163,w257,w290,w296],[w163,w255,w257,w290,w296],[w152,w163,w257,w290,w296],[w163,w252,w257,w290,w296],[w103,w163,w257,w270,w312],[w39,w163,w170,w257,w296],[w105,w163,w248,w257,w296],[w160,w170,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_12 : LevelN true n54_T 4 n54_d4_12 :=
  levelStep_fast (nl := 7) (nx := n54_x3) (hintWords 256 8 [0xa0297f7f12]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_13 : List (List Nat) := [[w26,w168,w170,w257,w296],[w26,w105,w163,w257,w296],[w26,w163,w175,w257,w296],[w95,w168,w257,w270,w296],[w70,w139,w257,w270,w296],[w95,w139,w257,w270,w296],[w123,w163,w257,w270,w296],[w138,w170,w257,w270,w296],[w125,w163,w257,w270,w296],[w80,w163,w204,w270,w296],[w163,w170,w236,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_13 : LevelN true n54_T 4 n54_d4_13 :=
  levelStep_fast (nl := 7) (nx := n54_x3) (hintWords 2 64 []) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4 : List (List Nat) := (((n54_d4_0 ++ (n54_d4_1 ++ n54_d4_2)) ++ ((n54_d4_3 ++ n54_d4_4) ++ (n54_d4_5 ++ n54_d4_6))) ++ ((n54_d4_7 ++ (n54_d4_8 ++ n54_d4_9)) ++ ((n54_d4_10 ++ n54_d4_11) ++ (n54_d4_12 ++ n54_d4_13))))
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := (LevelN_append (LevelN_append (LevelN_append n54_l4_0 (LevelN_append n54_l4_1 n54_l4_2)) (LevelN_append (LevelN_append n54_l4_3 n54_l4_4) (LevelN_append n54_l4_5 n54_l4_6))) (LevelN_append (LevelN_append n54_l4_7 (LevelN_append n54_l4_8 n54_l4_9)) (LevelN_append (LevelN_append n54_l4_10 n54_l4_11) (LevelN_append n54_l4_12 n54_l4_13))))
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 167 = n54_d4.length := by decide +kernel
def n54_d5_0 : List (List Nat) := [[w163,w170,w210,w220,w270,w296],[w24,w54,w163,w170,w210,w296],[w13,w24,w163,w170,w210,w296],[w163,w170,w210,w214,w270,w296],[w94,w163,w209,w210,w270,w296],[w163,w170,w201,w210,w270,w296],[w163,w170,w198,w210,w270,w296],[w163,w170,w205,w210,w270,w296],[w159,w170,w209,w210,w270,w296],[w105,w163,w209,w210,w270,w296],[w163,w170,w207,w210,w270,w296],[w163,w170,w203,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_0 : LevelN true n54_T 5 n54_d5_0 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 64 10 [0x923]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_1 : List (List Nat) := [[w32,w163,w170,w225,w270,w296],[w76,w163,w225,w257,w270,w296],[w46,w163,w170,w225,w270,w296],[w76,w163,w186,w210,w270,w296],[w76,w163,w170,w210,w274,w296],[w76,w163,w170,w210,w262,w296],[w32,w76,w163,w257,w270,w296],[w32,w137,w170,w210,w270,w296],[w32,w163,w186,w210,w270,w296],[w32,w163,w170,w210,w274,w296],[w163,w170,w210,w274,w296],[w32,w163,w170,w210,w262,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_1 : LevelN true n54_T 5 n54_d5_1 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0x9a01019b9a000000,0x269c9d009c00259b,0x279d2727]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_2 : List (List Nat) := [[w76,w163,w200,w210,w270,w296],[w71,w163,w170,w210,w277,w296],[w71,w76,w163,w257,w270,w296],[w76,w163,w257,w270,w277,w296],[w141,w163,w170,w210,w277,w296],[w163,w210,w257,w270,w277,w296],[w163,w257,w270,w277,w296],[w57,w163,w170,w210,w270,w296],[w76,w163,w179,w210,w270,w296],[w20,w163,w170,w192,w210,w296],[w20,w76,w163,w257,w270,w296],[w163,w170,w210,w218,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_2 : LevelN true n54_T 5 n54_d5_2 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0x192a9f2907079e00,0x29a20000299fa1a0,0x272d2d29072c2b,0x29059e]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_3 : List (List Nat) := [[w20,w163,w210,w257,w270,w296],[w20,w163,w257,w270,w296],[w13,w20,w163,w170,w210,w296],[w76,w163,w192,w257,w270,w296],[w76,w163,w257,w270,w296,w303],[w61,w163,w170,w210,w270,w296],[w76,w163,w173,w210,w270,w296],[w5,w76,w163,w257,w270,w296],[w163,w170,w210,w212,w270,w296],[w46,w76,w163,w257,w270,w296],[w76,w141,w163,w257,w270,w296],[w22,w76,w163,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_3 : LevelN true n54_T 5 n54_d5_3 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0x629191905291919,0x6a5a529a4a32d2d,0x12f0909001a210c,0x2900079f07001900]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_4 : List (List Nat) := [[w8,w76,w163,w257,w270,w296],[w76,w137,w210,w257,w270,w296],[w76,w109,w210,w257,w270,w296],[w76,w163,w257,w270,w294,w296],[w54,w76,w163,w257,w270,w296],[w76,w163,w257,w270,w296,w311],[w76,w163,w191,w257,w270,w296],[w76,w137,w163,w257,w270,w296],[w76,w137,w257,w270,w296],[w76,w109,w257,w270,w296],[w76,w163,w248,w257,w270,w296],[w76,w163,w257,w270,w295,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_4 : LevelN true n54_T 5 n54_d5_4 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0xa92da8a7a62d0900,0x1ab04002519aa,0xa0ab280000282831,0x28a4a128020428a3,0xa225ac2828282801,0x28ae28a62fad]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_5 : List (List Nat) := [[w26,w76,w163,w257,w270,w296],[w34,w76,w163,w257,w270,w296],[w76,w163,w257,w270,w296,w314],[w11,w76,w163,w257,w270,w296],[w76,w163,w257,w270,w296,w315],[w13,w76,w163,w257,w270,w296],[w72,w163,w170,w210,w270,w296],[w163,w170,w195,w210,w270,w296],[w78,w163,w170,w210,w270,w296],[w70,w163,w170,w210,w270,w296],[w74,w163,w170,w210,w270,w296],[w163,w170,w196,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_5 : LevelN true n54_T 5 n54_d5_5 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0x2daf28a828292c19,0xb129253228b028a9,0xa7a6a5b5b428b3b2,0xaaa934a8]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_6 : List (List Nat) := [[w75,w163,w170,w210,w270,w296],[w163,w170,w197,w210,w270,w296],[w76,w159,w170,w210,w270,w296],[w77,w163,w170,w210,w270,w296],[w73,w163,w170,w210,w270,w296],[w76,w163,w175,w210,w270,w296],[w141,w170,w247,w257,w270,w296],[w141,w170,w210,w247,w290,w296],[w141,w170,w210,w247,w296,w315],[w137,w170,w247,w257,w270,w296],[w88,w163,w257,w270,w296],[w163,w247,w257,w270,w290,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_6 : LevelN true n54_T 5 n54_d5_6 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0xb5b435b30033b2b1,0x2900000000b7b636,0x293bb828b72d2d29,0x29b9]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_7 : List (List Nat) := [[w25,w163,w170,w257,w270,w296],[w10,w163,w170,w257,w270,w296],[w32,w88,w163,w170,w270,w296],[w147,w170,w210,w247,w270,w296],[w163,w170,w210,w238,w270,w296],[w163,w169,w170,w210,w270,w296],[w25,w89,w163,w170,w210,w296],[w163,w170,w210,w242,w270,w296],[w163,w170,w180,w210,w270,w296],[w13,w25,w163,w170,w210,w296],[w163,w170,w174,w210,w270,w296],[w159,w170,w210,w247,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_7 : LevelN true n54_T 5 n54_d5_7 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0x3c00322929003d,0x3223b9b83e]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_8 : List (List Nat) := [[w67,w163,w170,w247,w270,w296],[w163,w170,w210,w245,w270,w296],[w163,w170,w210,w241,w270,w296],[w46,w163,w186,w257,w270,w296],[w163,w186,w257,w270,w296],[w89,w163,w186,w210,w270,w296],[w163,w186,w210,w270,w296,w310],[w46,w163,w170,w210,w274,w296],[w46,w163,w170,w210,w262,w296],[w46,w163,w170,w239,w270,w296],[w41,w163,w170,w210,w276,w296],[w46,w141,w170,w210,w276,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_8 : LevelN true n54_T 5 n54_d5_8 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0xbbba0103b642,0x269d43232d2d2929,0xbc00]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_9 : List (List Nat) := [[w141,w163,w170,w210,w276,w296],[w163,w170,w257,w270,w276,w296],[w92,w163,w170,w210,w270,w296],[w13,w163,w170,w210,w276,w296],[w46,w163,w178,w210,w270,w296],[w46,w163,w170,w219,w270,w296],[w19,w163,w170,w210,w230,w296],[w163,w170,w178,w210,w270,w296],[w163,w178,w210,w270,w296],[w19,w163,w170,w257,w270,w296],[w163,w170,w257,w270,w296,w301],[w97,w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_9 : LevelN true n54_T 5 n54_d5_9 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0xbdbc260045272927,0x480000bd23be0023,72]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_10 : List (List Nat) := [[w46,w163,w170,w213,w270,w296],[w163,w170,w172,w210,w270,w296],[w3,w163,w170,w257,w270,w296],[w46,w141,w170,w210,w290,w296],[w46,w141,w170,w210,w296,w315],[w46,w137,w170,w257,w270,w296],[w46,w109,w170,w257,w270,w296],[w46,w163,w257,w270,w290,w296],[w42,w163,w170,w210,w270,w296],[w163,w170,w210,w232,w270,w296],[w46,w147,w170,w210,w270,w296],[w108,w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_10 : LevelN true n54_T 5 n54_d5_10 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0x4a0000bf00bf00,0x44c04bc029bbba]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_11 : List (List Nat) := [[w40,w163,w170,w210,w270,w296],[w44,w163,w170,w210,w270,w296],[w163,w170,w210,w234,w270,w296],[w45,w163,w170,w210,w270,w296],[w163,w170,w210,w235,w270,w296],[w46,w159,w170,w210,w270,w296],[w47,w163,w170,w210,w270,w296],[w43,w163,w170,w210,w270,w296],[w46,w163,w170,w215,w270,w296],[w163,w200,w210,w257,w270,w296],[w163,w200,w257,w270,w296],[w163,w200,w210,w270,w296,w310]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_11 : LevelN true n54_T 5 n54_d5_11 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0xc14421194d4323,0x1907051919444f4e,0x1d3bc22d2d000019,0xc3]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_12 : List (List Nat) := [[w163,w170,w210,w265,w270,w296],[w52,w163,w170,w210,w270,w296],[w163,w170,w200,w210,w296,w315],[w163,w170,w239,w257,w270,w296],[w87,w163,w170,w210,w270,w296],[w163,w170,w239,w270,w296,w311],[w163,w170,w257,w270,w296,w308],[w80,w163,w170,w270,w296,w308],[w163,w170,w210,w290,w296,w308],[w101,w163,w170,w210,w270,w296],[w64,w163,w170,w210,w270,w296],[w141,w163,w170,w210,w272,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_12 : LevelN true n54_T 5 n54_d5_12 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0xc51dc40000c4c3c2,0x1b52c6c5c60051]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_13 : List (List Nat) := [[w111,w163,w170,w210,w270,w296],[w141,w163,w210,w257,w290,w296],[w141,w163,w170,w257,w294,w296],[w141,w163,w170,w210,w295,w296],[w163,w170,w257,w265,w270,w296],[w111,w163,w170,w257,w270,w296],[w141,w163,w257,w290,w296],[w141,w163,w170,w257,w295,w296],[w141,w163,w170,w257,w296,w315],[w80,w141,w163,w170,w296,w315],[w59,w141,w163,w170,w210,w296],[w141,w163,w170,w210,w296,w316]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_13 : LevelN true n54_T 5 n54_d5_13 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0x551900c4c8c75500,0xc5083bc93b073bc9,0xcb56c2c7ca3b]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_14 : List (List Nat) := [[w15,w141,w163,w170,w210,w296],[w119,w163,w170,w210,w270,w296],[w141,w163,w170,w210,w310,w315],[w94,w141,w163,w170,w210,w296],[w141,w163,w170,w210,w296,w317],[w16,w141,w163,w170,w210,w296],[w120,w163,w170,w210,w270,w296],[w141,w163,w170,w210,w311,w315],[w105,w141,w163,w170,w210,w296],[w67,w141,w163,w170,w210,w296],[w137,w170,w210,w270,w286,w296],[w93,w163,w210,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_14 : LevelN true n54_T 5 n54_d5_14 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0x4a591bc71bc3351b,0x1919ccb64acb1b]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_15 : List (List Nat) := [[w58,w163,w170,w257,w270,w296],[w163,w170,w210,w250,w270,w296],[w35,w163,w170,w210,w270,w296],[w14,w163,w170,w210,w257,w270],[w137,w170,w257,w270,w286,w296],[w93,w163,w257,w270,w296],[w163,w170,w248,w257,w286,w296],[w26,w163,w170,w257,w286,w296],[w163,w170,w250,w257,w270,w296],[w35,w163,w170,w257,w270,w296],[w14,w163,w170,w257,w270,w296],[w14,w163,w170,w257,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_15 : LevelN true n54_T 5 n54_d5_15 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0x5c1bcc275b0000cd,0x19190000cfce2154,0x282828ce2d2d0706,0xd4d127d3d2d0d1d0,0x5e00d527cd5b1900,0x2828cf285e5ed65f,0xd4d35e295c5e28]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_16 : List (List Nat) := [[w14,w80,w163,w170,w270,w296],[w14,w80,w163,w170,w270],[w163,w170,w210,w227,w270,w296],[w163,w170,w210,w270,w284,w296],[w163,w170,w188,w210,w270,w296],[w163,w170,w210,w270,w285,w296],[w163,w170,w176,w210,w270,w296],[w163,w170,w210,w216,w270,w296],[w14,w163,w170,w176,w210,w270],[w14,w163,w170,w210,w216,w270],[w22,w80,w163,w179,w270,w296],[w80,w163,w179,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_16 : LevelN true n54_T 5 n54_d5_16 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0xcd603e3e5e5c5c5c,0x5c615ed560221d00,0x2323232300215ad6,0xd8d72323]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_17 : List (List Nat) := [[w163,w170,w210,w261,w270,w296],[w50,w163,w170,w210,w270,w296],[w163,w170,w179,w210,w296,w315],[w13,w163,w170,w179,w210,w296],[w163,w170,w219,w257,w270,w296],[w85,w163,w170,w210,w270,w296],[w163,w170,w257,w270,w296,w297],[w80,w163,w170,w270,w296,w297],[w163,w170,w210,w290,w296,w297],[w89,w163,w170,w210,w296,w297],[w96,w163,w170,w210,w270,w296],[w60,w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_17 : LevelN true n54_T 5 n54_d5_17 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0xd900d824d7232362,0xdbdadb00dad90000,97]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_18 : List (List Nat) := [[w163,w170,w171,w210,w270,w296],[w163,w171,w210,w270,w296],[w163,w170,w210,w211,w270,w296],[w163,w170,w211,w270,w296],[w0,w163,w170,w257,w270,w296],[w0,w80,w163,w170,w270,w296],[w0,w89,w163,w170,w210,w296],[w8,w13,w22,w163,w170,w210],[w163,w170,w210,w249,w270,w296],[w22,w137,w170,w210,w270,w296],[w22,w163,w210,w257,w290,w296],[w22,w163,w170,w257,w294,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_18 : LevelN true n54_T 5 n54_d5_18 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0xe1dee0df19dedddc,0x19e36329e2de00dc,0xe419641b0000dd,0xe565e4621d2265]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_19 : List (List Nat) := [[w22,w54,w163,w170,w257,w296],[w21,w163,w170,w257,w270,w296],[w163,w170,w257,w261,w270,w296],[w18,w163,w170,w257,w270,w296],[w163,w170,w249,w257,w270,w296],[w22,w137,w170,w257,w270,w296],[w22,w109,w170,w257,w270,w296],[w22,w163,w257,w290,w296],[w22,w163,w170,w257,w295,w296],[w22,w34,w163,w170,w257,w296],[w22,w163,w170,w257,w296,w315],[w13,w22,w163,w170,w257,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_19 : LevelN true n54_T 5 n54_d5_19 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0xbdd92362291900e6,0x2de865e764001927,0x53bea3ba4e9a362,0xeae929da0000e729,0x29e628d2e5652929,0xa5eceb6333]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_20 : List (List Nat) := [[w22,w80,w163,w170,w296,w315],[w13,w22,w80,w163,w170,w296],[w22,w59,w163,w170,w210,w296],[w15,w22,w163,w170,w210,w296],[w22,w107,w163,w170,w210,w296],[w22,w163,w170,w210,w226,w296],[w22,w163,w170,w210,w296,w304],[w163,w170,w210,w270,w279,w296],[w22,w163,w170,w210,w310,w315],[w22,w94,w163,w170,w210,w296],[w16,w22,w163,w170,w210,w296],[w22,w69,w163,w170,w210,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_20 : LevelN true n54_T 5 n54_d5_20 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0xe50033ed66d833d7,0xee]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_21 : List (List Nat) := [[w22,w163,w170,w187,w210,w296],[w22,w163,w170,w210,w296,w302],[w163,w170,w210,w270,w280,w296],[w22,w163,w170,w210,w311,w315],[w22,w105,w163,w170,w210,w296],[w22,w67,w163,w170,w210,w296],[w22,w23,w163,w170,w210,w296],[w22,w163,w170,w175,w210,w296],[w22,w163,w170,w210,w215,w296],[w163,w194,w210,w257,w270,w296],[w163,w194,w257,w270,w296],[w163,w170,w210,w263,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_21 : LevelN true n54_T 5 n54_d5_21 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0xec1b684aeb1967e6,0x1928280000191945,0x26ef3b2d2d000019]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_22 : List (List Nat) := [[w51,w163,w170,w210,w270,w296],[w163,w170,w233,w257,w270,w296],[w86,w163,w170,w210,w270,w296],[w163,w170,w257,w270,w296,w306],[w80,w163,w170,w270,w296,w306],[w100,w163,w170,w210,w270,w296],[w63,w163,w170,w210,w270,w296],[w140,w163,w170,w210,w270,w296],[w26,w112,w163,w170,w210,w296],[w163,w170,w257,w263,w270,w296],[w140,w163,w170,w257,w270,w296],[w26,w112,w163,w170,w257,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_22 : LevelN true n54_T 5 n54_d5_22 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0xf1f10069f00000f0,0xca190026f0c80052,0xef]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_23 : List (List Nat) := [[w163,w164,w170,w210,w270,w296],[w163,w165,w170,w210,w270,w296],[w137,w170,w210,w270,w296,w309],[w102,w163,w210,w257,w270,w296],[w65,w163,w170,w257,w270,w296],[w163,w170,w210,w254,w270,w296],[w36,w163,w170,w210,w270,w296],[w137,w170,w257,w270,w296,w309],[w163,w257,w270,w290,w296,w309],[w102,w163,w257,w270,w296],[w163,w170,w254,w257,w270,w296],[w36,w163,w170,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_23 : LevelN true n54_T 5 n54_d5_23 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0x1a216b0000f21919,0x29f5293bf4f3,0x28f3000029291919,0x3bf6f26b1900282f]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_24 : List (List Nat) := [[w28,w163,w170,w257,w270,w296],[w28,w80,w163,w170,w270,w296],[w147,w170,w210,w270,w296,w309],[w102,w163,w210,w270,w290,w296],[w163,w170,w210,w270,w288,w296],[w163,w170,w181,w210,w270,w296],[w28,w89,w163,w170,w210,w296],[w163,w170,w210,w228,w270,w296],[w65,w163,w170,w270,w294,w296],[w163,w170,w210,w270,w292,w296],[w163,w170,w210,w221,w270,w296],[w28,w54,w163,w170,w210,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_24 : LevelN true n54_T 5 n54_d5_24 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0x4ff536f4292900]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_25 : List (List Nat) := [[w163,w170,w189,w210,w270,w296],[w163,w170,w183,w210,w270,w296],[w163,w170,w210,w223,w270,w296],[w8,w163,w173,w257,w270,w296],[w163,w173,w210,w257,w270,w296],[w163,w173,w257,w270,w296],[w89,w163,w173,w210,w270,w296],[w163,w170,w210,w259,w270,w296],[w48,w163,w170,w210,w270,w296],[w163,w170,w213,w257,w270,w296],[w83,w163,w170,w210,w270,w296],[w54,w163,w170,w213,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_25 : LevelN true n54_T 5 n54_d5_25 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0x1919f70b001400f2,0x29291919f9f8090b,0xfbfa6c240000,0x42fb14]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_26 : List (List Nat) := [[w163,w170,w257,w270,w272,w296],[w80,w163,w170,w270,w272,w296],[w90,w163,w170,w210,w270,w296],[w163,w170,w210,w270,w272,w310],[w55,w163,w170,w210,w270,w296],[w163,w170,w210,w270,w272,w311],[w163,w170,w210,w253,w270,w296],[w8,w137,w170,w210,w270,w296],[w8,w163,w170,w257,w270,w311],[w7,w163,w170,w257,w270,w296],[w163,w170,w257,w259,w270,w296],[w2,w163,w170,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_26 : LevelN true n54_T 5 n54_d5_26 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 256 8 [0x6c6d005e5e5d0029,0x6e0019fc6d12faf7,0x3bfebffb6cfd]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_27 : List (List Nat) := [[w163,w170,w253,w257,w270,w296],[w8,w137,w170,w257,w270,w296],[w8,w109,w170,w257,w270,w296],[w8,w163,w257,w270,w290,w296],[w8,w163,w170,w257,w270,w314],[w8,w13,w163,w170,w257,w270],[w8,w13,w80,w163,w170,w270],[w163,w170,w210,w270,w287,w296],[w8,w147,w170,w210,w270,w296],[w8,w13,w163,w170,w210,w290],[w91,w163,w170,w210,w270,w296],[w8,w66,w163,w170,w210,w270]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_27 : LevelN true n54_T 5 n54_d5_27 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x3f5f06c369bc3200,0xa4523b378b5f26e,0x3f0da1216c0600ff,0x1c000ff2f406045e,0xbc0080c0e0700]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_28 : List (List Nat) := [[w163,w170,w210,w270,w291,w296],[w56,w163,w170,w210,w270,w296],[w8,w104,w163,w170,w210,w270],[w8,w163,w170,w175,w210,w270],[w8,w163,w170,w210,w215,w270],[w137,w170,w210,w266,w270,w296],[w163,w170,w210,w257,w274,w296],[w163,w170,w210,w257,w262,w296],[w32,w109,w170,w210,w270,w296],[w163,w170,w210,w257,w278,w296],[w163,w166,w170,w210,w257,w296],[w163,w170,w210,w257,w270,w305]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_28 : LevelN true n54_T 5 n54_d5_28 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x415390438c09f85c,0x1d0507382c10e42a,0x75]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_29 : List (List Nat) := [[w147,w163,w210,w257,w270,w296],[w59,w163,w257,w270,w290,w296],[w163,w257,w270,w290,w296,w311],[w163,w210,w248,w257,w290,w296],[w26,w163,w210,w257,w290,w296],[w163,w210,w257,w290,w296,w315],[w13,w163,w210,w257,w290,w296],[w148,w163,w170,w257,w270,w296],[w94,w163,w257,w270,w294,w296],[w94,w163,w257,w270,w296],[w163,w170,w248,w257,w294,w296],[w26,w163,w170,w257,w294,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_29 : LevelN true n54_T 5 n54_d5_29 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0xa60e2d833017019,0x2124a3c4189508,0x10a532988a45,0x42dcac7168b41e0e,0x86002170c]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_30 : List (List Nat) := [[w163,w170,w257,w270,w296,w317],[w16,w163,w170,w257,w270,w296],[w135,w163,w170,w257,w270,w296],[w163,w187,w257,w270,w296],[w163,w170,w257,w270,w296,w302],[w26,w54,w163,w170,w257,w296],[w157,w163,w170,w257,w270,w296],[w104,w163,w257,w270,w296,w311],[w104,w163,w257,w270,w296],[w11,w163,w170,w257,w270,w311],[w163,w170,w257,w270,w311,w315],[w30,w163,w170,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_30 : LevelN true n54_T 5 n54_d5_30 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x2a000003d0021a00,0xe61daa21c62,0x1ee1e3b168b40000,0x24a90043cf800,0x52290000220a9,0x444fcfc3f0002412,0x44a0d1100048fd12,0x14800fe12]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_31 : List (List Nat) := [[w163,w170,w210,w257,w270,w312],[w163,w170,w210,w248,w295,w296],[w149,w163,w170,w210,w270,w296],[w26,w34,w163,w170,w210,w296],[w146,w163,w170,w210,w270,w296],[w13,w26,w163,w170,w210,w296],[w168,w170,w210,w257,w270,w296],[w139,w170,w210,w257,w270,w296],[w158,w163,w170,w210,w270,w296],[w153,w163,w170,w210,w270,w296],[w105,w163,w210,w257,w270,w296],[w67,w163,w170,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_31 : LevelN true n54_T 5 n54_d5_31 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x2084f1489c4e1080,0x22a190ca0e281a,82]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_32 : List (List Nat) := [[w163,w170,w210,w255,w270,w296],[w37,w163,w170,w210,w270,w296],[w163,w175,w210,w257,w270,w296],[w163,w170,w215,w257,w270,w296],[w163,w170,w210,w260,w270,w296],[w163,w170,w210,w252,w270,w296],[w32,w137,w170,w257,w270,w296],[w163,w170,w257,w270,w283,w296],[w163,w170,w257,w270,w296,w307],[w137,w170,w257,w266,w270,w296],[w137,w163,w257,w270,w290,w296],[w163,w257,w266,w270,w290,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_32 : LevelN true n54_T 5 n54_d5_32 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x64a5160d9fc0109,0x18434610045c3419,0xd102008c2e80000,0xc4523b5bc650a00,0xec523b8d28dd219,41]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_33 : List (List Nat) := [[w27,w163,w170,w257,w270,w296],[w12,w163,w170,w257,w270,w296],[w32,w163,w186,w257,w270,w296],[w32,w163,w170,w257,w274,w296],[w163,w170,w257,w270,w274,w296],[w163,w170,w257,w274,w296],[w32,w163,w170,w257,w262,w296],[w163,w170,w257,w262,w296],[w163,w170,w257,w270,w296,w299],[w32,w109,w170,w257,w270,w296],[w32,w163,w257,w270,w290,w296],[w163,w170,w257,w270,w278,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_33 : LevelN true n54_T 5 n54_d5_33 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x2e86400190a45200,0xa44d1b8c4723600,0x476309a138005227,0x4723c27138a45427,0x9876721326c4c27,0x2ee3248001223e26,0xa6403b148ec531d,0xee65]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_34 : List (List Nat) := [[w163,w170,w257,w278,w296],[w163,w166,w170,w257,w296],[w163,w170,w257,w270,w296,w305],[w163,w170,w257,w270,w305],[w109,w163,w257,w270,w290,w296],[w147,w163,w257,w270,w290,w296],[w147,w163,w257,w270,w296],[w113,w163,w257,w270,w290,w296],[w163,w248,w257,w290,w296],[w26,w163,w257,w290,w296],[w163,w251,w257,w270,w290,w296],[w163,w257,w270,w290,w296,w314]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_34 : LevelN true n54_T 5 n54_d5_34 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x194ca29399945065,0x15476282a8ec5121,0xde6d91154e855,0x1b64675368a0da85,0x48e4a771d8a6486d,0xa4520002a91d478,0x761881c5229,0x3d05229904685a2d,0xa40a050049e4d00,0xec203b078ee503b,0xee56291d8ee5529,0xec522996000000d,0xee5a193b8a4000d,0x148ec5a29]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_35 : List (List Nat) := [[w11,w163,w257,w270,w290,w296],[w163,w257,w290,w296,w315],[w13,w163,w257,w290,w296],[w15,w163,w257,w270,w290,w296],[w33,w163,w170,w257,w270,w296],[w163,w170,w257,w270,w296,w312],[w163,w170,w257,w270,w312],[w163,w170,w248,w257,w295,w296],[w163,w170,w248,w257,w296,w315],[w149,w163,w170,w257,w270,w296],[w94,w163,w257,w270,w295,w296],[w26,w163,w170,w257,w295,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_35 : LevelN true n54_T 5 n54_d5_35 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x4b853263e1dc523b,0xa65e87969289429,0x2c00168a45a78,0xee603b1d85c5a00,0x2964e161d8551131,0x5c5a2d229160278,0x4a04c25000a42a00,0x2b4fe8500224ff29,0x1fcff2a1d9fd007f,0x4d1124a99c2e647f,0x2180057298002d,0x10c]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_36 : List (List Nat) := [[w163,w170,w257,w270,w296,w318],[w17,w163,w170,w257,w270,w296],[w146,w163,w170,w257,w270,w296],[w163,w170,w257,w270,w296,w298],[w1,w163,w170,w257,w270,w296],[w26,w34,w163,w170,w257,w296],[w26,w163,w170,w257,w296,w315],[w13,w26,w163,w170,w257,w296],[w168,w170,w257,w270,w296],[w139,w163,w170,w257,w270,w296],[w139,w170,w257,w270,w296],[w163,w170,w257,w270,w296,w300]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_36 : LevelN true n54_T 5 n54_d5_36 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x9c001f3d000f50d,0xa10a00454b2564b,0x4da668b148003335,0x116713745948950f,0x16c5028140a0505b,0x4d877392d96c7682,0x18a7462579895000,0xf93b311887683,0x7c]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_37 : List (List Nat) := [[w158,w163,w170,w257,w270,w296],[w104,w163,w257,w270,w296,w314],[w11,w163,w170,w257,w270,w314],[w163,w170,w257,w270,w314,w315],[w31,w163,w170,w257,w270,w296],[w153,w163,w170,w257,w270,w296],[w163,w170,w257,w270,w273,w296],[w159,w163,w170,w257,w270,w296],[w105,w163,w257,w270,w296,w315],[w105,w163,w257,w270,w296],[w163,w170,w255,w257,w270,w296],[w37,w163,w170,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_37 : LevelN true n54_T 5 n54_d5_37 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x4a2200092c15200,0xfe12894b62200,0xee48128005229,0xb4ad2e59ac4007a,0x5832199e2c40016,0x4de68eb658000018,0x4f4507f44cbc3200,0xa515]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_38 : List (List Nat) := [[w152,w163,w170,w257,w270,w296],[w163,w175,w257,w270,w296],[w163,w170,w257,w260,w270,w296],[w163,w170,w252,w257,w270,w296],[w80,w159,w163,w170,w270,w296],[w80,w152,w163,w170,w270,w296],[w163,w170,w210,w240,w270,w296],[w147,w163,w170,w210,w296,w315],[w13,w147,w163,w170,w210,w296],[w134,w163,w170,w210,w270,w296],[w163,w170,w210,w290,w311,w315],[w163,w170,w210,w270,w289,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_38 : LevelN true n54_T 5 n54_d5_38 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x3b076b59f4c16a00,0xc8660487,0xee2e871dce07600,0x498013f988640061,0x1070941a4f03]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_39 : List (List Nat) := [[w159,w163,w170,w210,w290,w296],[w152,w163,w170,w210,w290,w296],[w161,w163,w170,w210,w270,w296],[w68,w163,w170,w210,w270,w296],[w151,w163,w170,w210,w270,w296],[w163,w170,w210,w217,w270,w296],[w163,w170,w210,w237,w270,w296],[w128,w163,w170,w210,w296,w315],[w136,w163,w170,w210,w270,w296],[w155,w163,w170,w210,w270,w296],[w62,w163,w170,w210,w270,w296],[w163,w170,w182,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_39 : LevelN true n54_T 5 n54_d5_39 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x5231186612e]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_40 : List (List Nat) := [[w89,w163,w170,w210,w311,w315],[w89,w159,w163,w170,w210,w296],[w163,w170,w210,w244,w270,w296],[w163,w170,w210,w281,w296,w310],[w145,w163,w170,w210,w296,w310],[w163,w170,w210,w270,w293,w296],[w163,w170,w210,w222,w270,w296],[w132,w163,w170,w210,w270,w296],[w66,w163,w170,w210,w270,w315],[w159,w163,w170,w210,w270,w310],[w143,w163,w170,w210,w270,w296],[w163,w170,w210,w224,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_40 : LevelN true n54_T 5 n54_d5_40 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 32 12 [26]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_41 : List (List Nat) := [[w163,w170,w202,w210,w270,w296],[w127,w163,w170,w210,w270,w296],[w162,w163,w170,w210,w270,w296],[w106,w163,w170,w210,w270,w296],[w150,w163,w170,w210,w270,w296],[w163,w170,w177,w210,w270,w296],[w163,w170,w199,w210,w270,w296],[w129,w163,w170,w210,w270,w296],[w163,w170,w187,w270,w295,w296],[w154,w163,w170,w210,w270,w296],[w98,w163,w170,w210,w270,w296],[w163,w170,w206,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_41 : LevelN true n54_T 5 n54_d5_41 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x188f50d004280023,0x10cf8002bc380023]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_42 : List (List Nat) := [[w163,w170,w210,w282,w296,w311],[w144,w163,w170,w210,w296,w311],[w124,w163,w170,w210,w270,w296],[w104,w163,w170,w210,w270,w315],[w159,w163,w170,w210,w270,w311],[w142,w163,w170,w210,w270,w296],[w163,w170,w184,w210,w270,w296],[w163,w170,w208,w210,w270,w296],[w163,w170,w210,w246,w270,w296],[w123,w163,w170,w210,w270,w296],[w163,w170,w210,w229,w270,w296],[w131,w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_42 : LevelN true n54_T 5 n54_d5_42 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x4f033401244a2000,66]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_43 : List (List Nat) := [[w163,w170,w190,w210,w270,w296],[w163,w170,w204,w210,w270,w296],[w163,w170,w210,w243,w270,w296],[w125,w163,w170,w210,w270,w296],[w49,w163,w170,w210,w270,w296],[w133,w163,w170,w210,w270,w296],[w84,w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_43 : LevelN true n54_T 5 n54_d5_43 :=
  levelStep_fast (nl := 167) (nx := n54_x4) (hintWords 512 7 [0x50013e9f8500115,0x117]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5 : List (List Nat) := (((((n54_d5_0 ++ n54_d5_1) ++ (n54_d5_2 ++ (n54_d5_3 ++ n54_d5_4))) ++ ((n54_d5_5 ++ (n54_d5_6 ++ n54_d5_7)) ++ (n54_d5_8 ++ (n54_d5_9 ++ n54_d5_10)))) ++ (((n54_d5_11 ++ n54_d5_12) ++ (n54_d5_13 ++ (n54_d5_14 ++ n54_d5_15))) ++ ((n54_d5_16 ++ (n54_d5_17 ++ n54_d5_18)) ++ (n54_d5_19 ++ (n54_d5_20 ++ n54_d5_21))))) ++ ((((n54_d5_22 ++ n54_d5_23) ++ (n54_d5_24 ++ (n54_d5_25 ++ n54_d5_26))) ++ ((n54_d5_27 ++ (n54_d5_28 ++ n54_d5_29)) ++ (n54_d5_30 ++ (n54_d5_31 ++ n54_d5_32)))) ++ (((n54_d5_33 ++ n54_d5_34) ++ (n54_d5_35 ++ (n54_d5_36 ++ n54_d5_37))) ++ ((n54_d5_38 ++ (n54_d5_39 ++ n54_d5_40)) ++ (n54_d5_41 ++ (n54_d5_42 ++ n54_d5_43))))))
theorem n54_l5 : LevelN true n54_T 5 n54_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n54_l5_0 n54_l5_1) (LevelN_append n54_l5_2 (LevelN_append n54_l5_3 n54_l5_4))) (LevelN_append (LevelN_append n54_l5_5 (LevelN_append n54_l5_6 n54_l5_7)) (LevelN_append n54_l5_8 (LevelN_append n54_l5_9 n54_l5_10)))) (LevelN_append (LevelN_append (LevelN_append n54_l5_11 n54_l5_12) (LevelN_append n54_l5_13 (LevelN_append n54_l5_14 n54_l5_15))) (LevelN_append (LevelN_append n54_l5_16 (LevelN_append n54_l5_17 n54_l5_18)) (LevelN_append n54_l5_19 (LevelN_append n54_l5_20 n54_l5_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n54_l5_22 n54_l5_23) (LevelN_append n54_l5_24 (LevelN_append n54_l5_25 n54_l5_26))) (LevelN_append (LevelN_append n54_l5_27 (LevelN_append n54_l5_28 n54_l5_29)) (LevelN_append n54_l5_30 (LevelN_append n54_l5_31 n54_l5_32)))) (LevelN_append (LevelN_append (LevelN_append n54_l5_33 n54_l5_34) (LevelN_append n54_l5_35 (LevelN_append n54_l5_36 n54_l5_37))) (LevelN_append (LevelN_append n54_l5_38 (LevelN_append n54_l5_39 n54_l5_40)) (LevelN_append n54_l5_41 (LevelN_append n54_l5_42 n54_l5_43))))))
def n54_x5 := toC16 n54_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len5 : 523 = n54_d5.length := by decide +kernel
def n54_d6_0 : List (List Nat) := [[w22,w163,w170,w210,w270,w296],[w53,w163,w170,w210,w270,w296],[w24,w163,w170,w210,w270,w296],[w9,w163,w170,w210,w270,w296],[w163,w170,w209,w210,w270,w294,w296],[w54,w163,w170,w209,w210,w270,w296],[w163,w170,w209,w210,w270,w296,w311],[w163,w170,w209,w210,w270,w296,w315],[w13,w163,w170,w209,w210,w270,w296],[w76,w163,w170,w210,w225,w270,w296],[w163,w170,w210,w225,w270,w296],[w32,w76,w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_0 : LevelN true n54_T 6 n54_d6_0 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 256 8 [0x1c1900070700051a,0x1d1e1e1d061b191c,0x70707071b1b1b1a,0x10000031e1e1c1c,0x211a021b00030300,0x1b031d22221d1a21,0x500000703031f1b,0x19219a1900070700,0x1b1b1d21221d061b,0x9c219b2107070707,0xb0b000900000b,0x1a21211a19229d19,0xb0b0b0b201b0a1b,0x211a9e0022202022,0xa01b1b1a1b211b9f,0x1b221ba1221d9b1a,0x1ba4211aa3001ba2,0x9c1aa51b1b1a1b21,0x1ba704a625221d,0x20204000200a825,0x211aa60302000200,0x1011d22221d1a21,0xac25a6abaaa9]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_1 : List (List Nat) := [[w32,w163,w170,w210,w270,w296],[w71,w76,w163,w170,w210,w270,w296],[w76,w163,w170,w210,w270,w277,w296],[w163,w170,w210,w270,w277,w296],[w20,w76,w163,w170,w210,w270,w296],[w20,w163,w170,w210,w270,w296],[w76,w163,w170,w192,w210,w270,w296],[w76,w163,w170,w210,w270,w296,w303],[w163,w170,w210,w270,w296,w303],[w5,w76,w163,w170,w210,w270,w296],[w5,w163,w170,w210,w270,w296],[w46,w76,w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_1 : LevelN true n54_T 6 n54_d6_1 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 256 8 [0xaf1a02a603ae01ad,0x221d1a1ab121b021,0x707030325281d22,0xb50821b3b41ab3b2,0xb7060800060021b6,0x60006060606b8,0x7b91921192a2a06,0xba05051d22211d21,0x1907210521bcbb21,0x21221d06211921bd,0xc0210707bfbe071d,0xc20c222ec1bb1a06,0xa0a0c000a00222e,0x2e220a000a000a0a,0x211a211ac3192219,0xc52e22c40909220b,0x1922c6190b220922,0xb0b0a221a21211a,0x19a800a901000003,0xc7]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_2 : List (List Nat) := [[w76,w141,w163,w170,w210,w270,w296],[w22,w76,w163,w170,w210,w270,w296],[w8,w76,w163,w170,w210,w270,w296],[w76,w163,w210,w257,w270,w296],[w76,w163,w257,w270,w296],[w76,w163,w170,w210,w270,w294,w296],[w54,w76,w163,w170,w210,w270,w296],[w76,w163,w170,w210,w270,w296,w311],[w76,w163,w170,w210,w270,w296,w315],[w13,w76,w163,w170,w210,w270,w296],[w141,w170,w210,w247,w270,w296],[w163,w170,w247,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_2 : LevelN true n54_T 6 n54_d6_2 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 256 8 [0xb21ab600070005,0x2100ba05000007c8,0xc40900000bc91a,0x1919250000ca1d22,0x19251b191925aca7,0xc728252d2dbeb719,0x250000cc1b1bcb25,0x2f25cf25ce25cd,0x19d0ac2819250000,0x2d30c1bfbcb8b5b4,0xac28d2d12d30c5c2,0x282f28c928c8d328,0xd82fd7d6d5d42fca,0x21dc2fdbda2f2fd9,0xcedf1ade1acddd21,0x1acfe12222e01d22,0xda1be4e32121e221,0xc01a00e7e61ae51a,0xe8381b1c371919db,0x1b39391b3937e939,0x4280237ea1b371b,0x28e82828eb2819,0x2ec280200020002,0x23c0202ed19,0x28ee283b00032802,0x2def282d]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_3 : List (List Nat) := [[w88,w163,w170,w210,w270,w296],[w163,w170,w210,w247,w270,w290,w296],[w89,w163,w170,w210,w247,w270,w296],[w163,w170,w210,w247,w270,w296,w310],[w25,w163,w170,w210,w270,w296],[w10,w163,w170,w210,w270,w296],[w163,w170,w210,w247,w270,w296,w315],[w13,w163,w170,w210,w247,w270,w296],[w46,w163,w170,w186,w210,w270,w296],[w163,w170,w186,w210,w270,w296],[w32,w46,w163,w170,w210,w270,w296],[w41,w46,w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_3 : LevelN true n54_T 6 n54_d6_3 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 512 7 [0x8041b000100400,0x680003780080000,0x7444220e8684221,0x3b04a020d894041b,0x69da1b78ba40402,0x6c341b1086de421,0x883af40d0dde61b,0x6438070d88836f5,0x85ec00028dc3219,0xfc360d0e0701e00,0x6c36370e884441d,0x7038f410871dc1b,0x12190c82dee21,0x4480400980044f8,0x6c821b0d084421a,0x100803a11101de3a,0x3e8321b7cba8443a,0x6836210dbec421a,0x75ee1a1bbf0361b,0x6dfa3e002b80622,0x20001aa40603,0x3f83e035700c3e3e,0x7007f80c0603,0x6800000180c043e,0x7444220e8684221,0xd5d0280aa06200,0x3504818703828]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_4 : List (List Nat) := [[w46,w163,w170,w210,w270,w276,w296],[w163,w170,w210,w270,w276,w296],[w19,w46,w163,w170,w210,w270,w296],[w19,w163,w170,w210,w270,w296],[w46,w163,w170,w210,w230,w270,w296],[w46,w163,w170,w210,w270,w296,w301],[w163,w170,w210,w270,w296,w301],[w3,w46,w163,w170,w210,w270,w296],[w3,w163,w170,w210,w270,w296],[w46,w141,w163,w170,w210,w270,w296],[w46,w141,w170,w210,w270,w296],[w22,w46,w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_4 : LevelN true n54_T 6 n54_d6_4 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 512 7 [0x4187019828e04304,0x18323f0c9104244,0x9c4e3f839101019,0x347e3f840004200,0x42442210e0fc1e3f,0x42872390e888421d,0x7221860861603,0x2110c3a1a21,0x84441d1f8843821,0x687e1c87910881d,0x11c4446220e0330c,0x4401819050644446,0x1048311000880041,0x68421a2084c8211,0x8a2449248888021,0x4513001244446,0x883421108688022,0x6438191c9022841,0x6c361b0cc0c3506,0xe43619220647219,0xe48819221108905,0xe472448a8e03619,0xe472190c8708916,0xd084330b]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_5 : List (List Nat) := [[w46,w112,w170,w210,w270,w296],[w8,w46,w163,w170,w210,w270,w296],[w46,w163,w170,w257,w270,w296],[w46,w163,w170,w210,w270,w290,w296],[w46,w89,w163,w170,w210,w270,w296],[w46,w163,w170,w210,w270,w296,w310],[w46,w163,w170,w210,w270,w296,w315],[w13,w46,w163,w170,w210,w270,w296],[w163,w170,w200,w210,w270,w296],[w163,w170,w210,w239,w270,w296],[w163,w170,w210,w270,w296,w308],[w8,w141,w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_5 : LevelN true n54_T 6 n54_d6_5 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 512 7 [0x6488441c06c363f,0x1243219200e43619,0x2190e8883312,0x301bf806fd,0xec00000180c041b,0xb62910168ee1f07,0xe301b0dc5d8e03,0x86344c0180e3219,0x6a321b8e4563621,0x40088007f86a3d1d,0x6843201108a3e00,0x6e4716910844321,0x42433269286a481a,0x1c000559014881a,0x165127028680a00,0x4a83205948680a05,0x74100000014332b,0x40c721a960744422,0x732d020700439,0x68721a1ccb8012a,0x74700f070e4732f,0x28a022280744422,0x88353298cc0181e,0x1404533000880050,0x14034509a0644419,0x74a01a28060a616,0x1503a220d4d43a1e]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_6 : List (List Nat) := [[w141,w163,w170,w210,w257,w270,w296],[w141,w163,w170,w257,w270,w296],[w80,w141,w163,w170,w270,w296],[w141,w163,w170,w210,w290,w296],[w141,w163,w170,w210,w270,w296,w310],[w141,w163,w170,w210,w294,w296],[w141,w163,w170,w210,w270,w296,w311],[w141,w163,w170,w210,w296,w315],[w163,w170,w210,w257,w270,w286,w296],[w163,w170,w257,w270,w286,w296],[w80,w163,w170,w270,w286,w296],[w93,w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_6 : LevelN true n54_T 6 n54_d6_6 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 512 7 [0x68323b968640127,0x4e26e39744d8352a,0xec00071d86a723b,0xec0000028165005,0x4c05a08144ec773a,0xec7628640145a3b,0x16783b028e40a28,0xee7c3b9e9580a05,0xe472391c8647219,0x1cae391c8e47205,0x160103e000140a00,0xf8ae571f160af31,0xe1a2bcfc0a05,0x455d21a990203400,0x140b3c9b814361b,0x4a68541a04e43405,0x50c34220d0744400,0x64321c0d06a8344,0x84421b1c8e4701a,0x6873459c8e6701b,0x683a220ccbe8f46,0x683546a4d203422,0x743a4a2506a581e,0x4f8361b8b3a8a61a,0x142934aa0942893f,0xfc374c0d1429746,0x6a9c19140669a00,0x5445b500d86e9e21,0xa07628145485006,0x18523f030a01028,0xa00c00030000c00,0xa2ad55aa1740d53,0xb45a281401eae28,0x187e2dacd605028,0xf87e3f1f8647e19,0x18003e040f87c57,0x160b03e1f01c0c00,0x180058add687c3e,0x542b8190306c0008,0x883a00038180019,0x18361b0306c3a22,0xc210301aa74d]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_7 : List (List Nat) := [[w163,w170,w210,w270,w286,w296,w310],[w58,w163,w170,w210,w270,w296],[w163,w170,w210,w270,w286,w296,w311],[w14,w163,w170,w210,w270,w296],[w14,w163,w170,w210,w270],[w22,w163,w170,w179,w210,w270,w296],[w163,w170,w179,w210,w270,w296],[w22,w163,w170,w210,w219,w270,w296],[w163,w170,w210,w219,w270,w296],[w22,w163,w170,w210,w270,w296,w297],[w163,w170,w210,w270,w296,w297],[w0,w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_7 : LevelN true n54_T 6 n54_d6_7 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 512 7 [0xc36220dd74441d,0x2a15e00004703f,0x741a1c1f8407e1b,0x110363f0d8744422,0x747e211fd38361b,0x168161b1106ebe22,0x640022b00001253,0x543c5a0b8644561,0x6c365a0d86cb41b,0x168bc222f56ab05a,0x150425a2d170445c,0x588bc5a0d86c365a,0x150b822b1970bc22,0x178361b2f1684221,0x6c361b2e06c365c,0x17ab3512f06c361b,0x170a85e1097ab65c,0x590002103950b821,0xeba0381c3621,0x1c0e071081c0005,0x64480703886ca23,0xe0600066cf66,0xded3680e888441d,0x70381b10864421c,0xdc6e041c808390b,0x72d600b3000396a,0xfc1a420e0704221,0x783a2211074201c,0x883c1e0d8843a21,0x5badb6c06140141e,0x88337000088016f,0x5cb4150f086e219,0x840050108843c1e,0x64000010886e772,0x64322110dd6e821,0x86ef760f084b421,0x1503c1e110784578]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_8 : List (List Nat) := [[w8,w22,w163,w170,w210,w270,w296],[w22,w163,w170,w210,w257,w270,w296],[w22,w163,w170,w257,w270,w296],[w22,w80,w163,w170,w270,w296],[w22,w163,w170,w210,w290,w296],[w22,w89,w163,w170,w210,w296],[w22,w163,w170,w210,w270,w296,w310],[w22,w163,w170,w210,w294,w296],[w22,w54,w163,w170,w210,w296],[w22,w163,w170,w210,w270,w296,w311],[w22,w163,w170,w210,w296,w315],[w13,w22,w163,w170,w210,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_8 : LevelN true n54_T 6 n54_d6_8 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 512 7 [0x8834210e9403a1e,0x43ed4195f002f21d,0x6ef77a10d984219,0xec3421bf5f6f81c,0x1c5207000000e05,0xa30581c05fc00bf,0x3240e2dbb5b05a06,0x1c7628140ef0983,0x1c0e07c28a40e1c,0x703389c461f0c63,0x1ec8000295c321c,0x187c000001c0f65,0x700e1c2c5deda58,0x15c7c3e2b870381c,0xa1ac5e280e07,0xe1b000000e21,0x84361b10886dc00,0x680e0703e16f807,0x680d8ec68871821,0x6c3778b78000005,0x1c35900d63c0e1a,0x6444222108883a07,0x8432390d0684392,0x64321c0d864321c,0x84397d1086c3621,0xff2b94108683993,0x658361b0c864721a,0x72fc1acb870341a,0x667302111084441d,0x1284368280683421,0x6c3a1d0f0843a4a,0x84361b108743a1e,0x66734210f64b1588,0x670b41a0f66c421e,0x68359e0d674361b,0x1148ac0b4940341e,0x626f21e0e8843a1e,0x18b]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_9 : List (List Nat) := [[w163,w170,w194,w210,w270,w296],[w163,w170,w210,w233,w270,w296],[w163,w170,w210,w270,w296,w306],[w112,w163,w170,w210,w257,w270,w296],[w112,w163,w170,w257,w270,w296],[w80,w112,w163,w170,w270,w296],[w112,w163,w170,w210,w270,w296,w310],[w112,w163,w170,w210,w270,w296,w311],[w163,w170,w210,w257,w270,w296,w309],[w163,w170,w257,w270,w296,w309],[w80,w163,w170,w270,w296,w309],[w163,w170,w210,w270,w290,w296,w309]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_9 : LevelN true n54_T 6 n54_d6_9 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 512 7 [0x6c100003000101b,0x23419f0406c101b,0x6843236040681008,0x740a000002033a2,0xfc02380d8744422,0x71a30d86c7003,0x68701b1c69001a1,0x74720f070e09e38,0x14c361b0d8744422,0x8b4da52982cb409,0x14c45a7000880053,0x14c3453d40644419,0x33e1b29860a016,0x6f421b0c8a34619,0x1851aa0d0e051a9,0x1008d00205000,0x1451ac146ac5000,0xa05008168a34a2d,0x207638040ec5028,0x647019d68ecd408,0xe070081c0e07038,0xf80008040000c3e,0xf87c581f698b005,0x6c441b0e888ae3e,0x6bc36220d87445ae,0xa033b10010437b0,0x2b681b0decf6419,0xb4502d168a36a28,0x2815b6208285a0c,0x28000a00028002d,0xef7228146e36e28,0x28822805ee85028,0x1608219208648241,0x280058061607c58,0x2f763e1f15c1400,0x6b7a00db06f783e,0x210d86f7c21]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_10 : List (List Nat) := [[w89,w163,w170,w210,w270,w296,w309],[w102,w163,w170,w210,w270,w296],[w163,w170,w210,w270,w294,w296,w309],[w54,w163,w170,w210,w270,w296,w309],[w65,w163,w170,w210,w270,w296],[w28,w163,w170,w210,w270,w296],[w8,w163,w170,w173,w210,w270,w296],[w163,w170,w173,w210,w270,w296],[w8,w163,w170,w210,w213,w270,w296],[w163,w170,w210,w213,w270,w296],[w8,w163,w170,w210,w270,w272,w296],[w163,w170,w210,w270,w272,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_10 : LevelN true n54_T 6 n54_d6_10 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 512 7 [0x3801adf86c361a,0x704320a0d800180a,0x34211086833b4,0x6c5c0a0d800160a,0x2b7a0a056df620a,0x70c421ae1064142e,0x710361b0d084361b,0x2472080f8a1a,0x8434410d80369c6,0x6c2240208503421,0x1078441d906c8c41,0xa1d0e81c8246,0x6443c80c80043c7,0x6c2a1e0f060b41b,0x71443c010eef741b,0x8b92001102c3c1e,0x24000b6202c161b,0x2f97ca058881600,0x734320b10730160b,0x34211086833ce,0x88322220000160a,0x124044089100801b,0x74001cd001039e04,0x68803ae89004440,0x508041088684221,0x4d4361d1114c4222,0x74fa4080e8183a21,0x64b5d5ea0004200,0x843c5aebf583221,0x1682a5a2d150b45a,0xc06cb421]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_11 : List (List Nat) := [[w8,w163,w170,w210,w267,w270,w296],[w8,w163,w170,w210,w257,w270,w296],[w8,w163,w170,w257,w270,w296],[w8,w80,w163,w170,w270,w296],[w8,w163,w170,w210,w270,w290,w296],[w8,w89,w163,w170,w210,w270,w296],[w8,w163,w170,w210,w270,w310],[w8,w163,w170,w210,w270,w294,w296],[w8,w54,w163,w170,w210,w270,w296],[w8,w163,w170,w210,w270,w311],[w8,w13,w163,w170,w210,w270],[w137,w163,w170,w210,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_11 : LevelN true n54_T 6 n54_d6_11 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 512 7 [0x728a81b0e888345a,0x73444198a73c3200,0x7685a400df67b022,0x724000916874442d,0x76c00000582f960b,0xeeedd21df7bbbdc,0xb7c1df6502c1428,0x2fc240058b45a28,0xb7c42d1682c160b,0x160324020067c62d,0x74cae000582c0009,0x1001640050f8af77,0x2c16582c0f8b040,0x8442221086bc858,0x883be7f086fcde5,0x6801cc0d08bd01a,0x121d2a1503b78,0x6c0022ea8001622,0x88361b11000000b,0x153d2220e82c160b,0x883bea108844454,0x7433d10d08bd61a,0x883212091243a54,0x10036191175c3240,0x768441b0d8883219,0x150a81d207b04440,0x743a1b2a06ca81b,0x6c36542a150a822,0x743a54f7153da54,0x1c4a9e7f278ef254,0x100000008640071,0xc55bef8bbad9604]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_12 : List (List Nat) := [[w137,w163,w170,w210,w270,w296],[w163,w170,w210,w257,w266,w270,w296],[w32,w163,w170,w210,w257,w270,w296],[w109,w163,w170,w210,w257,w270,w296],[w163,w210,w257,w270,w290,w296],[w163,w170,w257,w270,w294,w296],[w54,w163,w170,w257,w270,w296],[w163,w170,w257,w270,w296,w311],[w163,w170,w210,w248,w257,w270,w296],[w163,w170,w210,w257,w270,w295,w296],[w163,w170,w210,w270,w295,w296],[w26,w163,w170,w210,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_12 : LevelN true n54_T 6 n54_d6_12 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 1024 6 [0x10040000cad,0xc4000000000401,0x741a0842106804,0xa0010041d08822,0x6c17b530310c431,0x7c1b7bc01005d9,0x80207c0300c25,0x64257c8ad7c5f0,0x4010000001000,0xa0cc0b5f57d1f3,0x3b4771d9f206d18,0x2f9f65f1371dd19,0xec770a47700000,0x6477064291dc19,0x7e4781ddf81ddf7,0x64770641a7e81a,0x7f1fb0000006819,0x5f5383340e0b42d,0x640e0a10f0a1fd,0xe0380003829,0x80079039ff7f80e,0xe0001a8041a,0x640f068100000e,0xa03b0b6038082d,0x814100ec0081028,0xec000000004010,0x6400000100400e,0x402d0ee060b40d,0xec190417e0ecce,0x81c3b0ec7d04010,0x821da0b4cf0483b,0x7e0190482845028,0xb4120481204812,0x48000480004800,0x760b0742d82a09,0x50000480004800,0xee020ec2d8301d,0x190ac1904e0d,0x8000003c00035f9,0x6a0f0b60e03c3b,0x402183c1020477,0x6c2106e1008539,0xec770840e0380e,0x841d0840f08410,0xf0640007422,0x805fa0b00d03400,0x21108607]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_13 : List (List Nat) := [[w26,w163,w170,w210,w270,w296],[w34,w163,w170,w210,w257,w270,w296],[w163,w170,w210,w257,w270,w296,w314],[w163,w170,w210,w270,w296,w314],[w11,w163,w170,w210,w257,w270,w296],[w11,w163,w170,w210,w270,w296],[w163,w170,w210,w257,w270,w296,w315],[w13,w163,w170,w210,w257,w270,w296],[w137,w163,w170,w257,w270,w296],[w163,w170,w257,w266,w270,w296],[w32,w163,w170,w257,w270,w296],[w109,w163,w170,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_13 : LevelN true n54_T 6 n54_d6_13 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 1024 6 [0x3c008481b06c21,0x3c0f0000f,0x740e0840d0b000,0x3daa0841d08422,0xb02c0b00f03c0f,0x1de15852130843b,0x21211068810380e,0x50220b41421412,0x6c2206e160882d,0xb4120481204812,0x88140b48408812,0x841a0841a0b422,0x130001908813,0x82c2d2181104400,0x6c1b0882d0882d,0x4c1904c8600217,0x4c1300013,0x84210681121800,0x4c1304c120881a,0x218862182d04c13,0x860000b5fb1282d,0x808190b60c1284a,0x74220841a86419,0x21c86c210861a,0x8781a0643b87419,0x114457f04587c1a,0x100e2084c1a,0x190043100400,0xed7f8843b01028,0x4010b5db8882d,0x882230a0d2004d1,0x5df6d58354828,0x86e0040189031,0x10280a2230a028,0x3b0280081f00828,0xa0030c80200a25,0xa02d0a2260a03b,0xe28006200b627,0x8aa290ec020a0fe,0xb62d0ee2c6062b,0x880ac00c2d7762e,0x8c02500e2f0a028,0x20a04800c03,0x40101901028,0x8c4280a0010a000,0xb6330ec280a232,0xb4280a2358d028,0x34c040a0040102d,0x610288bc280a028,0x12361d80478028,0x1bc04]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_14 : List (List Nat) := [[w163,w257,w270,w290,w296],[w163,w170,w248,w257,w270,w296],[w163,w170,w257,w270,w295,w296],[w26,w163,w170,w257,w270,w296],[w34,w163,w170,w257,w270,w296],[w163,w170,w257,w270,w296,w314],[w11,w163,w170,w257,w270,w296],[w163,w170,w257,w270,w296,w315],[w13,w163,w170,w257,w270,w296],[w80,w163,w170,w270,w296,w315],[w13,w80,w163,w170,w270,w296],[w147,w163,w170,w210,w270,w290,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_14 : LevelN true n54_T 6 n54_d6_14 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 1024 6 [0x4f03b8da3089624,0x8e2370ed850a429,0x6d8788e4bf0a429,0xa4298e83b1e1e1,0x1dc290663c0ee3b,0x21e3e8f4870ec19,0x8fc291e00000000,0xa42d1e0789003b,0xecd40342d1e241,0x3b5502890828,0xd000190ec0d,0x8e83b0342b0340d,0x3c3b2240d0340d,0x912430ec2d0403b,0xee450b42d0ec3b,0x3540e0ee460ec3b,0xa1810a2476193d,0x9200e038291dc0e,0x9243b9147a039ff,0xb64903c3b0403b,0xa0285fc2d92e4a,0xb00f0000003e4c,0x9240d0ec000640f,0x3c2d93a4d0b40e,0x3c2c03dad554d6,0x22c0f03c0f8ec29,0x946500ee4f9243b,0xec28948280ec3b,0xee050403b95253,0xee550b40d0ec0e,0x41870ecd70402d,0xec7c040100ec81,0xb4d80483b93c3b,0x482877428959e2,0x4812048128f484,0xb60a95c120b412,0x9642d0502d9602d,0x4e5a0ee4a0ec2d,0x25b0a02876e58,0x1304c1904c2d,0x93a5c0ec110b400,0x4cd904c129603b,0x4c1304c138f886,0xb42d9602d0b42d,0xa25d6213e36816,0xa416128160a176,0x58160581605a3f,0x5800058000b42d,0x9424697e5e05800,0x9864e92a600b659,0xb4180b43b0b42d,0x988280a03b0ec17,0x5c1798c170ec00,0x9943b9903b00000,0x36c170583b0542d,0x1141778c2d6243b,0x5c1705e400ec17,0xb43b0b6510ec2d,0x1284a128161282d,0x4fc4a0644a0644a,0x583e5dc3e9998a,0x160001605816,0x605815c5816016,0x114450645705c58,0x2670f83e15c19,0x15c151600005c17,0x114451141711416,0x5de41618b15c45,0x14581605716017,0x8dc210842102000]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_15 : List (List Nat) := [[w147,w163,w170,w210,w270,w296],[w113,w163,w170,w210,w270,w290,w296],[w59,w163,w170,w210,w270,w290,w296],[w59,w163,w170,w210,w270,w296],[w163,w170,w210,w270,w290,w296,w311],[w163,w170,w210,w290,w296,w315],[w13,w163,w170,w210,w290,w296],[w163,w170,w210,w270,w296,w316],[w15,w163,w170,w210,w270,w290,w296],[w15,w163,w170,w210,w270,w296],[w128,w163,w170,w210,w270,w296],[w163,w170,w210,w226,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_15 : LevelN true n54_T 6 n54_d6_15 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 1024 6 [0x50140001c21,0x50651a9a019,0x74220881d02000,0x8421470f101405,0x16387d805799bc,0x14050026a9a405,0x68008e42106c21,0x6d1a1dc217dc0d,0x10040009ac1b,0x34000001003821,0x63140074220881d,0x9b1f81dc2104010,0x84220866d0881d,0x7ec160866e08669,0x581a0581605a3f,0x128210001600016,0x841d2308c9b04a,0x7400000160001d,0x9bc1a06817,0x3026a0581a0548d,0x5e407f01779c8c,0x74451141a05c17,0x841b9c0215041d,0x6421058160581b,0x5c210627106421,0x86410540005c21,0x9c81b06c2223021,0x9cc190001705c00,0x54000001706422,0x888c6354205821,0x2302205c1705c17,0x1c000141a23021,0x651e9d01900007,0x881d0000701800,0x20c8301c0707422,0x6a7501c070681a,0x63c1a06d1e06e76,0x3800038000380e,0x6881068100381a,0x881d0000f03800,0x7422]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_16 : List (List Nat) := [[w163,w170,w210,w270,w296,w304],[w89,w163,w170,w210,w270,w296,w311],[w89,w163,w170,w210,w296,w315],[w156,w163,w170,w210,w270,w296,w310],[w156,w163,w170,w210,w270,w296],[w115,w163,w170,w210,w270,w296,w310],[w163,w170,w210,w270,w294,w296,w310],[w54,w163,w170,w210,w270,w296,w310],[w66,w163,w170,w210,w270,w296,w310],[w66,w163,w170,w210,w270,w296],[w163,w170,w210,w270,w310,w315],[w163,w170,w210,w268,w270,w296,w310]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_16 : LevelN true n54_T 6 n54_d6_16 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 1024 6 [0x6c2206e776401a,0x58000581605816,0x88192382205800,0x58000688e9e019,0x74220681706000,0x6a7a9e41a0881a,0x2384a1281606a75,0x9ec8f0601d0681d,0x160581605978,0x241a05c8e9e800,0x88220882203000,0x6400024090000b,0x84210681947e7c,0x240c000000241a,0x9f4090249024009,0x6c22024090027e,0x8821088219fc22,0x4680068220681d,0x6d1f0508408891,0x1405000a041b,0x68210841a04822,0x7a4910440000014,0x244140501405014,0x649442468221091,0x58160581608a83,0x88000580007416,0x881aa082224892,0x5800074180881a,0x60180001a00000,0x1a08822]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_17 : List (List Nat) := [[w29,w163,w170,w210,w270,w296,w310],[w29,w163,w170,w210,w270,w296],[w148,w163,w170,w210,w270,w294,w296],[w148,w163,w170,w210,w270,w296],[w114,w163,w170,w210,w270,w294,w296],[w94,w163,w170,w210,w270,w294,w296],[w94,w163,w170,w210,w270,w296],[w163,w170,w210,w270,w296,w317],[w16,w163,w170,w210,w270,w294,w296],[w16,w163,w170,w210,w270,w296],[w135,w163,w170,w210,w270,w296],[w163,w170,w187,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_17 : LevelN true n54_T 6 n54_d6_17 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 1024 6 [0x88210881500018,0x6000a101b06c21,0x6421a141900018,0x54000001805821,0x2348d0601806018,0x84210843806439,0xdca180007021,0x6405010390e401,0x74220881d02019,0xe5fd084210e439,0x841b084390e419,0x38217f8000680e,0x868706c1b37057,0x15c0e000000380e,0xf0380000010,0x389e074220881d,0x39ff2040e64d45,0x518572040e0840e,0x8081b0841ba2021,0x12a89000210004a,0x11421250211284a,0x88930844525421,0x8a8b0028a06c1b,0x5c111144504c00,0x51c4a0841506419,0x1144580c2224d94,0x68930844511445,0x40037e8c00039,0x1c06064040701c,0x1881d0882207419,0x8101a0681c07062,0x681b37c1ba341c,0x814770401a04196,0xa38000681004010,0x4000000100400e,0x88220740d00000,0x770681d]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_18 : List (List Nat) := [[w163,w170,w210,w270,w296,w302],[w157,w163,w170,w210,w270,w296,w311],[w157,w163,w170,w210,w270,w296],[w116,w163,w170,w210,w270,w296,w311],[w104,w163,w170,w210,w270,w296,w311],[w104,w163,w170,w210,w270,w296],[w163,w170,w210,w270,w311,w315],[w163,w170,w210,w269,w270,w296,w311],[w30,w163,w170,w210,w270,w296,w311],[w30,w163,w170,w210,w270,w296],[w159,w163,w170,w210,w270,w296,w315],[w159,w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_18 : LevelN true n54_T 6 n54_d6_18 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 1024 6 [0x6c2206e8f65c1a,0x88002582212a06,0x1284a1284aa4000,0x68961281312811,0x68450601905819,0x88220884706449,0xe0a440010022,0x841a0104912401,0x30190640906821,0x1260825c9712449,0x884912419a4e92,0x4812074120881b,0x160120881282400,0x4822a501b06ce0,0x50580480000012,0x1a0842106800,0x1204c1204812,0x4a0a214127b058,0x214120485804812,0xa599952458a5458,0x8a7a9b04a83022,0x1284a1281204a95,0x68220644a0641d,0x641d2502206822,0x25019068190644a,0x64940682208894,0x6c210882108895,0x21a6000a5c1b,0x12821034942500f,0x2520d0541906418,0x74502609825094,0x84990842108453,0x640038a990001e,0x741d014194869a,0x2880c1405002408,0x14021085233e4e4,0xa0e7b9ba6697450,0x9914050a5850]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_19 : List (List Nat) := [[w117,w163,w170,w210,w270,w296,w315],[w105,w163,w170,w210,w270,w296,w315],[w105,w163,w170,w210,w270,w296],[w67,w163,w170,w210,w270,w296,w315],[w67,w163,w170,w210,w270,w296],[w152,w163,w170,w210,w270,w296],[w163,w170,w175,w210,w270,w296],[w163,w170,w210,w215,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_19 : LevelN true n54_T 6 n54_d6_19 :=
  levelStep_fast (nl := 523) (nx := n54_x5) (hintWords 1024 6 [0x841b084501401d,0x978000681607416,0x6ce20582108821,0xa701905821a6c1b,0x18058000661b,0x58a30001705800,0x5a5f860166694a,0x128162381608416,0x884a0641a1284a,0xa741b06d2112821,0x128210021ba7800,0x128941284a12810,0x3e8111144a0500d,0x1284a8659b52c4a,0x684a2584a12821,0x640039a9f00050,0x1c0607419496a0,0x680c0781e0241d,0x9be679881e0781a,0x3981ba84e705c1a,0x5ded2319d0681b,0x5c1798e1c05c1a,0x8781905c8c06817,0x540000017066a2,0x2301a0001705800,0x6d2506ea349845,0x1161d7b8936781a,0x6845a900087800,0x114930684511445,0x3c450384511445,0x68141144a04495,0x93]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6 : List (List Nat) := ((((n54_d6_0 ++ n54_d6_1) ++ (n54_d6_2 ++ (n54_d6_3 ++ n54_d6_4))) ++ ((n54_d6_5 ++ n54_d6_6) ++ (n54_d6_7 ++ (n54_d6_8 ++ n54_d6_9)))) ++ (((n54_d6_10 ++ n54_d6_11) ++ (n54_d6_12 ++ (n54_d6_13 ++ n54_d6_14))) ++ ((n54_d6_15 ++ n54_d6_16) ++ (n54_d6_17 ++ (n54_d6_18 ++ n54_d6_19)))))
theorem n54_l6 : LevelN true n54_T 6 n54_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n54_l6_0 n54_l6_1) (LevelN_append n54_l6_2 (LevelN_append n54_l6_3 n54_l6_4))) (LevelN_append (LevelN_append n54_l6_5 n54_l6_6) (LevelN_append n54_l6_7 (LevelN_append n54_l6_8 n54_l6_9)))) (LevelN_append (LevelN_append (LevelN_append n54_l6_10 n54_l6_11) (LevelN_append n54_l6_12 (LevelN_append n54_l6_13 n54_l6_14))) (LevelN_append (LevelN_append n54_l6_15 n54_l6_16) (LevelN_append n54_l6_17 (LevelN_append n54_l6_18 n54_l6_19)))))
def n54_x6 := toC16 n54_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len6 : 236 = n54_d6.length := by decide +kernel
def n54_d7_0 : List (List Nat) := [[w163,w170,w209,w210,w270,w296],[w76,w163,w170,w210,w270,w296],[w163,w170,w210,w247,w270,w296],[w46,w163,w170,w210,w270,w296],[w141,w163,w170,w210,w270,w296],[w163,w170,w210,w270,w286,w296],[w22,w163,w170,w210,w270,w296],[w112,w163,w170,w210,w270,w296],[w163,w170,w210,w270,w296,w309],[w8,w163,w170,w210,w270,w296],[w163,w170,w210,w257,w270,w296],[w163,w170,w257,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l7_0 : LevelN true n54_T 7 n54_d7_0 :=
  levelStep_fast (nl := 236) (nx := n54_x6) (hintWords 512 7 [0x1b000000000,0x7c361b0f8000000,0x6c36200d86c361b,0xd8000020,0,0x6c321f000000000,0x6836190fa6c361b,0x80361b4e06c361b,0x74409d0d86c361d,0x7d401f4f87d3c1f,0x20512844020,0x28c32250006c0000,0x694e1912a994aa4,0xb834ac55aa952a8,0x745cb057ab95a1d,0xd8000000,0x2cc36b212ac43625,0x2e5a06c5c1b,0x2d96a00,0,0x2e44ab812adc4a00,0x85cbb5d0b85c25,0x6432190c808361b,0x6c32190c864321b,0x6c741b0d86c36bc,0x6404bd0c808741b,0x41b0d8000419,0x980025f8097c1b,0x6436190c8e804c1,0x6432190c8643219,0x6d841b0d86c341b,0x30c361b0d874741b,0x6474c5620e83a3a,0x3218ec60000c3219,0x324321b0c80006a6,0x699ccd6632d941a,0x119a4d16833c3a46,0x6432035886c061d,0x351a6190c8643619,0x35c36466b06daa1b,0x6432036c0640646,0xdb6036d00db203,0x6432190c8643246,0x688cdd6e1183219,0x69bc1a00015341a,0x37c34191c8000a1a,0x6c361b0c8e4341a,0x140341a700683a50,0x6c72055906c0a1d,0x68361b1cb51a6bc,0x38436500d86c341a,0x390720571b880a50,0x14341a02b943405,0xe5ce1a1c9400ae6,0x140a039740e4341a,0x6c0c500d069d21a,0x6c7e1b0d8fc0c1b,0x6c361b0d86c341b,0x18b41b0d968361b,0x840cec1f819d6ea,0x18361b000183406,0x1680cee033b43600,0x6c323f0d0fc423f,0x3c07eef0d8647e1b,0x84b41b4d06cb43f,0x6c3a1d0d968b41a,0x74b4f27886c361b,0x3d1e60003868341a,0x3d4321c0001d5621,0x6c36190e33442f6,0x3e442f87b8743c1b,0x700eb30d81c3a1e,0x6c361a0d071aa1b,0x79f41b0f068361b,0x1dfa1c03bf1f607,0x4000eff0d01dfc21,0x683901108703c07,0x843c1e0e40c3902,0x6c361b0f4143504,0x20361b8306c0008,0x6c37070d8647000,0x74a61a0d86c3238,0x203a530d86e101b,0x6c361b1c020361b,0x6c361b0d86c70d6,0x20a61b0d94c341b,0x68110b1c0221509,0xe0a608860203408,0x14c710d1c068701a,0x6c360a298683453,0x6c36410d86c820a,0x6c3a1d0e874361b,0x438141d0e8743a1d,0x2a220a88104150f,0x141d050741512,0x106261b00028361b,0x74821d20c548314,0x6c32410d86c3241,0x68361d0e8743b16,0x762e1b0d86c361b,0x161d0e874361d,0x100000b5808a3318,0x6480d21146e3419,0x479f2228ec703422,0x2d0360b0e86c3a1a,0x6dc2406b86c800b,0x74361d0e87436fa,0x10017208f82c3a1d,0x74172305c881721,0x1024a400e8741724,0x743a40938748126,0x3b280e8743a1d,0x6432005a8000000,0x4a432196c0657a19,0x6e5aa69606e572a,0x47e1c2d84bedd4e2,45,0x3200000643200,0x25c00,0x168000000,0x643219978643219,0x6433310c8643330,0x4d669330d4c85a19,0x4e6701d1686a6f36,0x4f6782d0e8b6773a,0x16c0000000002d,0x3f1d6e3a0d027f3e,0x2d9043c5b0a,0xa10000019,0x50c5a00000000000,0xb6914716d1a8b44,0x16d2a922d]) n54_cfg n54_l6 n54_len6 rfl (by decide +kernel)
def n54_d7_1 : List (List Nat) := [[w80,w163,w170,w270,w296],[w163,w170,w210,w270,w290,w296],[w89,w163,w170,w210,w270,w296],[w163,w170,w210,w270,w296,w310],[w163,w170,w210,w270,w294,w296],[w54,w163,w170,w210,w270,w296],[w163,w170,w210,w270,w296,w311],[w163,w170,w210,w270,w296,w315],[w13,w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l7_1 : LevelN true n54_T 7 n54_d7_1 :=
  levelStep_fast (nl := 236) (nx := n54_x6) (hintWords 512 7 [0x32000c8643219,0x6432190c8643219,0x643219,0x486205885bf5d8e4,88,0xb14ca59600000,0x1ddb2bf3b8000000,0x53434fe10885ca1a,0x6e9eab1086c434e,0x4648a228c,0x2852e,0x3400000000000,0x1dc0000000003400,0x4d042193b868ee21,0x1dea477a8d403277,0x54c428c00000008c,0x554421d46232a81a,0x68341a0ea32af56,0x6801580d06c341b,0x6835590d0650200,0x751c00000003281,0x3a8e0d06ab41a,0x205b4c0408000000,0x23834ff0d068341a,0x23a4712,0x3400000000000,0x2040000000000000,0x239035b40869021a,0x11c1a0d570348e,0x211b6c1420000000,0x743a1d86401dce6,0x6c455eae876481d,0xdd7d6022,0,0x740000000000000,0x5850960420740000,0x8832840ea103a84,0x743b63b10650939,0x8835650e8743b64,0x167b30684555,0x64320e5ba781c00,0x4044221738683219,0x334421b10da6d01a,0x3927258a24c376a,0x841c190c83a5e19,0x3a682100038340e,0x24c1d60075b2d600,0x6832190c8643219,0x6432190c8683219,0x24c3421498643219,0x24edf6eb68843a93,0x6c341b0d068341d,0x6ae21a00042e01a,0x64321a0c800201a,0x6ae41a0ea583219,0x41709f080752c1a,0x68341a0c8643219,0x25a4d154b06a041a,0x403219084c03210,0x258216108068201a,0x6432190d0643219,0x6834960c8643219,0x6432125ca802496,0x761b03783a03219,0x5d2e61d938743a1d,0x483775690883622,0x54824190c84a6219,0x48241d0904ab612,0x253911000241d,0x6432190c866ef76,0x643a190c8643219,0x743b780e8743a19,0x68456d1106af21d,0x2842c190c866f77a,0x6894dc621282cba,0x743a1a8208442e9,0x843621bedf03a1d,0x5a933c0b06efcf9,0x682d531085a964a,0x743a16b20742d5c,0x5fc0016aa8840016,0x68944a109289580,0x1283a1d255e03a4a,0x60b0219255b44219,0x743a1a0e8743a1d,0x68341d0e8743a1d,0x60c341b0d06c341a,0x5c341ac20680017,0x6835850d0648a00,0x683a1d0e8743245,0x3148a175da882e1d,0x414341a0d0688add,0x76501d0e8743a1a,0x5e98450bd2a7a17,0x742e1a0d05ea81a,0x1148a1a229143a17,0x743a1d228748a1a,0x1d0e874341d]) n54_cfg n54_l6 n54_len6 rfl (by decide +kernel)
def n54_d7 : List (List Nat) := (n54_d7_0 ++ n54_d7_1)
theorem n54_l7 : LevelN true n54_T 7 n54_d7 := (LevelN_append n54_l7_0 n54_l7_1)
def n54_x7 := toC16 n54_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len7 : 21 = n54_d7.length := by decide +kernel
def n54_d8_0 : List (List Nat) := [[w163,w170,w210,w270,w296]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l8_0 : LevelN true n54_T 8 n54_d8_0 :=
  levelStep_fast (nl := 21) (nx := n54_x7) (hintWords 256 8 [0x199d9c19009b9a00,0x1da3a21da1a09f9e,0xa700a61900a5a400,0xaa191d00a900a800,0xad1d1d19ac19ab19,0x1dae]) n54_cfg n54_l7 n54_len7 rfl (by decide +kernel)
def n54_d8 : List (List Nat) := n54_d8_0
theorem n54_l8 : LevelN true n54_T 8 n54_d8 := n54_l8_0
def n54_x8 := toC16 n54_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len8 : 1 = n54_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 9 :=
  lowSearch n54_B n54_l8 (by decide +kernel)

def n78_T : Nat := 0x44404c40555feeea
def n78_R : List Nat := [0,1,2,3,4,5]
def n78_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,0,16),(5,1,33)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_B : baseOK n78_T n78_R n78_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_s0 : SliceProp true n78_R n78_T (0xcccccccccccccccc,9,[0,2,3,4,5],false) :=
  mkSlice (w := 2) n78_B n54_B n54_L (by decide +kernel)
def n78_Z : List SliceD := [(0xcccccccccccccccc,9,[0,2,3,4,5],false)]
theorem n78_Z_ok : ∀ s ∈ n78_Z, SliceProp true n78_R n78_T s := by
  simp only [n78_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n78_s0
def n78_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,4)]),(0,[]),(0,[(0,0,4)]),(0,[(1,0,4)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(1,1,4)]),(0,[(3,1,4)]),(0,[(1,2,4)]),(0,[(3,2,4)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(3,0,4)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,1,4)]),(0,[(2,1,4)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,4)]),(0,[(2,2,4)]),(0,[(0,3,4)])]
def n78_t : Tabs := (n78_C.map (mkCut true n78_Z),[],[],[1,5,6,9,10,13,16,17,19,20,24,28,38,43,54,58],[0,2,4,8,12,21,23,25,27,29,31,33,34,35,47,50])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_tp : TabsP true n78_R n78_T n78_t :=
  mkTabsP (cutsGood n78_Z_ok (by decide +kernel)) (by decide +kernel)
def n78_PM : List Nat := [2,32,64,0x200,0x400,0x2000,0x10000,0x20000,0x80000,0x100000,0x1000000,0x10000000,0x4000000000,0x80000000000,0x40000000000000,0x400000000000000]
def n78_QM : List Nat := [1,4,16,0x100,0x1000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000,0x200000000,0x400000000,0x800000000,0x800000000000,0x4000000000000]
def n78_C16 := toC16 n78_t.cuts
def n78_K16 := toC16 (n78_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_cfg : DagCfg true n78_R n78_T n78_E n78_t 41 41 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n78_PM n78_QM n78_C16 n78_K16 := mkDagCfg n78_B n78_tp (by decide +kernel)
def n78_d9_0 : List (List Nat) := [[w163,w170,w210,w270,w296,w319]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l9_0 : LevelN true n78_T 9 n78_d9_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0x38d041041041041,0x61759551349140f,0x590000000c3082,0x41041041041041,0x41041041041041,0x1456c411a041041,0x1c78461a07de75c,0x2499c82269648e2,0x30c2cb28a2a8]) n78_cfg (LevelN_nil true n78_T 8) rfl rfl (by decide +kernel)
def n78_d9 : List (List Nat) := n78_d9_0
theorem n78_l9 : LevelN true n78_T 9 n78_d9 := n78_l9_0
def n78_x9 := toC16 n78_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_len9 : 1 = n78_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_L : LowN true n78_R n78_T 10 :=
  lowSearch n78_B n78_l9 (by decide +kernel)


def raw : Nat := 13528729441427001621
def wit : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 11]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n78_T) (V := 12) (p0 := 0) (p1 := 1) (p2 := 33) (p3 := 43)
    (by decide +kernel) (by decide +kernel) n78_B n78_L h hlt

end PEqualNP.Outside.V_meta_128012__k12

theorem PEqualNP.Outside.V_meta_128012__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13528729441427001621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13528729441427001621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128012__k12.upper, PEqualNP.Outside.V_meta_128012__k12.lower⟩
